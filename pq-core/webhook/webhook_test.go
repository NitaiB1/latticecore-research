package webhook

import (
	"bytes"
	"errors"
	"net/http"
	"net/http/httptest"
	"strings"
	"testing"
	"time"

	"github.com/NitaiB1/latticecore-research/pq-core/compositesig"
	"github.com/NitaiB1/latticecore-research/pq-core/suite"
)

var fixed = time.Unix(1_800_000_000, 0)

func setup(t testing.TB, id suite.ID) (*Signer, *Verifier) {
	pk, sk, err := compositesig.KeyGen(id)
	if err != nil {
		t.Fatal(err)
	}
	s := &Signer{Key: sk, Now: func() time.Time { return fixed }}
	v := &Verifier{Key: pk, Replay: NewMemoryReplayGuard(), Now: func() time.Time { return fixed }}
	return s, v
}

func TestSignVerify(t *testing.T) {
	s, v := setup(t, suite.H1)
	body := []byte(`{"event":"payment.succeeded","id":"pay_123"}`)
	h, err := s.Sign(body)
	if err != nil {
		t.Fatal(err)
	}
	if !strings.HasPrefix(h, "t=1800000000,suite=LC-H1,sig=") {
		t.Fatalf("header format: %s", h)
	}
	if err := v.Verify(h, body); err != nil {
		t.Fatalf("valid webhook rejected: %v", err)
	}
}

func TestNegative(t *testing.T) {
	s, v := setup(t, suite.H1)
	body := []byte(`{"amount":100}`)
	h, _ := s.Sign(body)

	if err := v.Verify(h, []byte(`{"amount":900}`)); !errors.Is(err, ErrBadSignature) {
		t.Fatalf("tampered body: %v", err)
	}
	if err := v.Verify("", body); !errors.Is(err, ErrMissingHeader) {
		t.Fatalf("missing header: %v", err)
	}
	for _, bad := range []string{"garbage", "t=1,suite=LC-H1", "t=x,suite=LC-H1,sig=AA", "t=1,t=2,suite=LC-H1,sig=AA"} {
		if err := v.Verify(bad, body); !errors.Is(err, ErrMalformedHeader) {
			t.Fatalf("%q: %v", bad, err)
		}
	}
	// Changing the timestamp in the header invalidates the signature.
	forged := strings.Replace(h, "t=1800000000", "t=1800000001", 1)
	if err := v.Verify(forged, body); !errors.Is(err, ErrBadSignature) {
		t.Fatalf("timestamp edit: %v", err)
	}
	// Claiming a different suite is rejected.
	relabeled := strings.Replace(h, "suite=LC-H1", "suite=LC-P1", 1)
	if err := v.Verify(relabeled, body); !errors.Is(err, ErrBadSignature) {
		t.Fatalf("suite relabel: %v", err)
	}
}

func TestTimestampTolerance(t *testing.T) {
	s, v := setup(t, suite.H1)
	body := []byte("x")
	h, _ := s.Sign(body)
	v.Now = func() time.Time { return fixed.Add(6 * time.Minute) }
	if err := v.Verify(h, body); !errors.Is(err, ErrTimestamp) {
		t.Fatalf("stale webhook accepted: %v", err)
	}
	v.Now = func() time.Time { return fixed.Add(-6 * time.Minute) }
	if err := v.Verify(h, body); !errors.Is(err, ErrTimestamp) {
		t.Fatalf("future webhook accepted: %v", err)
	}
	v.Now = func() time.Time { return fixed.Add(4 * time.Minute) }
	if err := v.Verify(h, body); err != nil {
		t.Fatalf("within tolerance rejected: %v", err)
	}
}

func TestReplay(t *testing.T) {
	s, v := setup(t, suite.H1)
	body := []byte("deliver once")
	h, _ := s.Sign(body)
	if err := v.Verify(h, body); err != nil {
		t.Fatal(err)
	}
	if err := v.Verify(h, body); !errors.Is(err, ErrReplay) {
		t.Fatalf("replay accepted: %v", err)
	}
	// A re-signed copy of the same (t, body) is still a replay.
	h2, _ := s.Sign(body)
	if err := v.Verify(h2, body); !errors.Is(err, ErrReplay) {
		t.Fatalf("re-signed replay accepted: %v", err)
	}
}

func TestPolicyRejectsLegacy(t *testing.T) {
	s, v := setup(t, suite.C0)
	body := []byte("x")
	h, _ := s.Sign(body)
	if err := v.Verify(h, body); !errors.Is(err, suite.ErrSuiteNotAllowed) {
		t.Fatalf("C0 webhook accepted under default policy: %v", err)
	}
	v.Policy = suite.LegacyInteropPolicy()
	if err := v.Verify(h, body); err != nil {
		t.Fatalf("C0 under legacy policy: %v", err)
	}
}

func TestHTTPMiddleware(t *testing.T) {
	s, v := setup(t, suite.H1)
	handler := v.Middleware(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		w.WriteHeader(http.StatusNoContent)
	}))
	body := []byte(`{"ok":true}`)

	req := httptest.NewRequest(http.MethodPost, "/hook", bytes.NewReader(body))
	if err := s.SignRequest(req, body); err != nil {
		t.Fatal(err)
	}
	rec := httptest.NewRecorder()
	handler.ServeHTTP(rec, req)
	if rec.Code != http.StatusNoContent {
		t.Fatalf("signed request: status %d", rec.Code)
	}

	req = httptest.NewRequest(http.MethodPost, "/hook", bytes.NewReader(body))
	rec = httptest.NewRecorder()
	handler.ServeHTTP(rec, req)
	if rec.Code != http.StatusUnauthorized {
		t.Fatalf("unsigned request: status %d", rec.Code)
	}
}

func BenchmarkWebhook(b *testing.B) {
	s, v := setup(b, suite.H1)
	v.Replay = nil
	body := bytes.Repeat([]byte("a"), 512)
	h, _ := s.Sign(body)
	b.Run("LC-H1/Sign", func(b *testing.B) {
		b.ReportAllocs()
		for i := 0; i < b.N; i++ {
			if _, err := s.Sign(body); err != nil {
				b.Fatal(err)
			}
		}
	})
	b.Run("LC-H1/Verify", func(b *testing.B) {
		b.ReportAllocs()
		for i := 0; i < b.N; i++ {
			if err := v.Verify(h, body); err != nil {
				b.Fatal(err)
			}
		}
	})
}
