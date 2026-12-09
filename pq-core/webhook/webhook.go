// Package webhook signs and verifies HTTP webhook bodies with LatticeCore
// composite signatures.
//
// Header format:
//
//	LC-Signature: t=<unix seconds>,suite=LC-H1,sig=<base64url, no padding>
//
// The signed message is "<t>." || body under the composite-signature
// context "webhook". Receivers check the timestamp is within a tolerance
// window and consult a ReplayGuard so the same (t, body) cannot be
// delivered twice.
package webhook

import (
	"bytes"
	"crypto/sha3"
	"encoding/base64"
	"encoding/hex"
	"errors"
	"fmt"
	"io"
	"net/http"
	"strconv"
	"strings"
	"sync"
	"time"

	"github.com/NitaiB1/latticecore-research/pq-core/compositesig"
	"github.com/NitaiB1/latticecore-research/pq-core/suite"
)

// HeaderName is the HTTP header carrying the signature.
const HeaderName = "LC-Signature"

const sigContext = "webhook"

// DefaultTolerance is the accepted clock skew / delivery delay.
const DefaultTolerance = 5 * time.Minute

// MaxBodyBytes caps the body size VerifyRequest will read.
const MaxBodyBytes = 1 << 20

var (
	ErrMissingHeader   = errors.New("webhook: missing " + HeaderName + " header")
	ErrMalformedHeader = errors.New("webhook: malformed " + HeaderName + " header")
	ErrTimestamp       = errors.New("webhook: timestamp outside tolerance")
	ErrReplay          = errors.New("webhook: replayed delivery")
	ErrBadSignature    = errors.New("webhook: signature verification failed")
	ErrBodyTooLarge    = errors.New("webhook: body too large")
)

func signedPayload(t int64, body []byte) []byte {
	p := strconv.AppendInt(nil, t, 10)
	p = append(p, '.')
	return append(p, body...)
}

// Signer produces LC-Signature headers.
type Signer struct {
	Key *compositesig.PrivateKey
	Now func() time.Time // defaults to time.Now
}

func (s *Signer) now() time.Time {
	if s.Now != nil {
		return s.Now()
	}
	return time.Now()
}

// Sign returns the header value for body.
func (s *Signer) Sign(body []byte) (string, error) {
	t := s.now().Unix()
	sig, err := compositesig.Sign(s.Key, sigContext, signedPayload(t, body))
	if err != nil {
		return "", err
	}
	return fmt.Sprintf("t=%d,suite=%s,sig=%s", t, s.Key.Suite, base64.RawURLEncoding.EncodeToString(sig)), nil
}

// SignRequest sets the LC-Signature header on req for body. The caller is
// responsible for also setting req.Body to body.
func (s *Signer) SignRequest(req *http.Request, body []byte) error {
	h, err := s.Sign(body)
	if err != nil {
		return err
	}
	req.Header.Set(HeaderName, h)
	return nil
}

// ReplayGuard remembers deliveries. Seen must atomically check-and-record:
// it returns true if id was already recorded (a replay). Production
// deployments back this with Redis SETNX or a database unique index.
type ReplayGuard interface {
	Seen(id string, expires time.Time) bool
}

// MemoryReplayGuard is an in-process ReplayGuard.
type MemoryReplayGuard struct {
	mu   sync.Mutex
	seen map[string]time.Time
	Now  func() time.Time
}

func NewMemoryReplayGuard() *MemoryReplayGuard {
	return &MemoryReplayGuard{seen: map[string]time.Time{}}
}

func (g *MemoryReplayGuard) Seen(id string, expires time.Time) bool {
	now := time.Now()
	if g.Now != nil {
		now = g.Now()
	}
	g.mu.Lock()
	defer g.mu.Unlock()
	for k, exp := range g.seen { // opportunistic purge
		if now.After(exp) {
			delete(g.seen, k)
		}
	}
	if _, ok := g.seen[id]; ok {
		return true
	}
	g.seen[id] = expires
	return false
}

// Verifier checks LC-Signature headers.
type Verifier struct {
	Key       *compositesig.PublicKey
	Policy    suite.Policy  // zero value means suite.DefaultPolicy()
	Tolerance time.Duration // zero means DefaultTolerance
	Replay    ReplayGuard   // nil disables replay protection (not recommended)
	Now       func() time.Time
}

// Header is a parsed LC-Signature value.
type Header struct {
	Timestamp int64
	Suite     suite.ID
	Signature []byte
}

// ParseHeader parses an LC-Signature header value.
func ParseHeader(v string) (Header, error) {
	if v == "" {
		return Header{}, ErrMissingHeader
	}
	var h Header
	var haveT, haveS, haveSig bool
	for _, part := range strings.Split(v, ",") {
		k, val, ok := strings.Cut(strings.TrimSpace(part), "=")
		if !ok {
			return Header{}, ErrMalformedHeader
		}
		switch k {
		case "t":
			t, err := strconv.ParseInt(val, 10, 64)
			if err != nil || haveT {
				return Header{}, ErrMalformedHeader
			}
			h.Timestamp, haveT = t, true
		case "suite":
			if haveS {
				return Header{}, ErrMalformedHeader
			}
			h.Suite, haveS = suite.ID(val), true
		case "sig":
			sig, err := base64.RawURLEncoding.DecodeString(val)
			if err != nil || haveSig {
				return Header{}, ErrMalformedHeader
			}
			h.Signature, haveSig = sig, true
		default:
			// Unknown keys are ignored for forward compatibility.
		}
	}
	if !haveT || !haveS || !haveSig {
		return Header{}, ErrMalformedHeader
	}
	return h, nil
}

// Verify checks a header value against body.
func (v *Verifier) Verify(headerValue string, body []byte) error {
	h, err := ParseHeader(headerValue)
	if err != nil {
		return err
	}
	policy := v.Policy
	if policy.Allowed == nil {
		policy = suite.DefaultPolicy()
	}
	if err := policy.Check(h.Suite); err != nil {
		return err
	}
	if h.Suite != v.Key.Suite {
		return ErrBadSignature
	}
	tol := v.Tolerance
	if tol == 0 {
		tol = DefaultTolerance
	}
	now := time.Now()
	if v.Now != nil {
		now = v.Now()
	}
	ts := time.Unix(h.Timestamp, 0)
	if ts.Before(now.Add(-tol)) || ts.After(now.Add(tol)) {
		return ErrTimestamp
	}
	if sigSuite, err := compositesig.SignatureSuite(h.Signature); err != nil || sigSuite != h.Suite {
		return ErrBadSignature
	}
	payload := signedPayload(h.Timestamp, body)
	if err := compositesig.Verify(v.Key, sigContext, payload, h.Signature); err != nil {
		return ErrBadSignature
	}
	// Record only after the signature is valid, so attackers cannot fill
	// the replay store with junk.
	if v.Replay != nil {
		id := sha3.Sum256(payload)
		if v.Replay.Seen(hex.EncodeToString(id[:]), ts.Add(tol)) {
			return ErrReplay
		}
	}
	return nil
}

// VerifyRequest reads and verifies an incoming request, returning the body.
// r.Body is replaced so downstream handlers can read it again.
func (v *Verifier) VerifyRequest(r *http.Request) ([]byte, error) {
	body, err := io.ReadAll(io.LimitReader(r.Body, MaxBodyBytes+1))
	if err != nil {
		return nil, err
	}
	if len(body) > MaxBodyBytes {
		return nil, ErrBodyTooLarge
	}
	r.Body = io.NopCloser(bytes.NewReader(body))
	if err := v.Verify(r.Header.Get(HeaderName), body); err != nil {
		return nil, err
	}
	return body, nil
}

// Middleware rejects requests whose signature does not verify with 401.
func (v *Verifier) Middleware(next http.Handler) http.Handler {
	return http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		if _, err := v.VerifyRequest(r); err != nil {
			http.Error(w, "invalid webhook signature", http.StatusUnauthorized)
			return
		}
		next.ServeHTTP(w, r)
	})
}
