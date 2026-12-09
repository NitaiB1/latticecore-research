# LatticeCore pq-core (prototype)

LatticeCore is the shared post-quantum security core for a family of payments
and crypto companies. Each product (gateway, wallet, exchange, remittances)
gets its key establishment, signatures, data-at-rest encryption, webhook
signing and audit trail from this one library, instead of building its own.

**Status: research prototype.** It is not audited and not production-ready.
See [Security caveats](#security-caveats).

## Suites

Applications name a **suite**, never an algorithm. Changing algorithms is a
policy change, not a code change.

| Suite | KEM | Signature | AEAD / Hash / KDF | PQ level | Default policy |
|---|---|---|---|---|---|
| `LC-H1` | **X-Wing** (X25519 + ML-KEM-768) | Ed25519 + ML-DSA-65 (composite) | AES-256-GCM / SHA3-256 / HKDF-SHA-256 | NIST 3 | allowed (default) |
| `LC-D1` | as `LC-H1` | as `LC-H1` per message, **plus an SLH-DSA-SHAKE-128s anchor on batch roots** | as `LC-H1` | NIST 3 (lattice) + NIST 1 (hash-based anchor) | allowed |
| `LC-P1` | ML-KEM-1024 | ML-DSA-87 | AES-256-GCM / SHA-512 (signing pre-hash), SHA-384 (trees, audit log) / HKDF-SHA-384 | NIST 5, **CNSA 2.0 profile** | allowed; the only suite in `CNSA2Policy()` |
| `LC-C0` | X25519 | Ed25519 | AES-256-GCM / SHA3-256 / HKDF-SHA-256 | none (legacy) | **rejected** |

`LC-C0` only passes a policy that both lists it *and* sets `AllowLegacy`, so
enabling classical-only crypto is a deliberate two-step decision.

`LC-D1` reuses `LC-H1` keys for every per-message operation
(`suite.KeySuite(LC-D1) == LC-H1`; `hybridkem` and `compositesig` refuse to
make "LC-D1 keys"). Its extra component lives in `anchor` and is applied by
`batchsig` and `auditlog` checkpoints.

`LC-P1` uses only CNSA 2.0 algorithms (NSA CNSA 2.0; reiterated in NSA
advisory PP-26-4956, 2 Dec 2026): ML-KEM-1024, ML-DSA-87, AES-256 and
SHA-384/SHA-512. It contains no SHA-3 or SHA-256 internally. Its KEM output is
`HKDF-SHA-384(ss_mlkem, info="LatticeCore-P1-KEM-v2")`, its composite-signature
pre-hash is SHA-512, its batch trees and audit-log chain use SHA-384, and
`hybridkem.DeriveKeyFor(LC-P1, ...)` uses HKDF-SHA-384. CNSA 2.0 itself names
LMS/XMSS (SP 800-208) for firmware signing; see *Algorithm diversity*.

## Algorithm diversity (December 2026)

On 30 Nov 2026 Anthropic published four lattice papers with Lean 4
formalisations ([github.com/anthropics/formal-math/tree/main/lattices](https://github.com/anthropics/formal-math/tree/main/lattices)).
The headline result is an asymptotic ("galactic") **quantum** algorithm for
Module-LWE/Module-SIS with small fixed module rank, and NTRU key recovery, over
power-of-two cyclotomic rings. The speed-up grows with the ring degree at fixed
rank. Anthropic and the Cryptography Incident Review Group (CIRG, initial
assessment 30 Nov 2026) both say it is **not practical** against ML-KEM or
ML-DSA parameters (well over 2^1000 quantum operations), and that the
standards remain safe. The three companion papers prove reductions that
strengthen unstructured LWE/SIS. On 2 Dec 2026, NSA advisory PP-26-4956 and an
NSA/CISA/ONCD joint statement told national-security-system owners and
vendors to accelerate the move to PQC (CNSA 2.0; new NSS acquisitions must
support it from 1 Jan 2027).

What this prototype does in response:

1. **Hybrid by default stays.** `LC-H1` still pairs every lattice component
   with a classical one. Note that against a *quantum* adversary a classical
   component adds nothing, so hybrids alone are not diversity.
2. **A non-lattice post-quantum component.** `anchor` adds SLH-DSA (FIPS 205;
   security rests on hash functions only) as an independent signature on
   Merkle batch roots (`batchsig`, suite `LC-D1`) and on audit-log
   checkpoints. A record anchored this way stays verifiable even if module
   lattices are later broken.
3. **Higher rank for long-lived data.** `LC-P1` (ML-KEM-1024 / ML-DSA-87, the
   CNSA 2.0 profile) is the suite for CAs, roots and long-retention archives.
   The new attack's advantage comes from ring degree at fixed rank, and
   ML-KEM/ML-DSA scale security by rank.
4. **Batching makes diversity cheap.** Under the padded-tree cost model the
   per-record cost is about `h(log2(S/h) + 1)`, which grows only with the
   logarithm of the signature size `S`. Adding an SLH-DSA-128s anchor (7,888 B)
   to the `LC-H1` composite (5,357 B with public key) raises per-record cost
   from 265.9 B (n = 128) to 307.7 B (n = 256), about **+16%**. Without
   batching it would be 13,245 B per record. `batches` in
   `results-xeon2-20261208/sizes.json` has measured values.
5. **Not done here:** LMS/XMSS (stateful hash-based, CNSA 2.0 for firmware)
   belongs in the HSM, which keeps the signing state. No vetted Go
   implementation is included. FrodoKEM/HQC (KEM diversity) is a research
   track. Falcon/FN-DSA (NTRU over power-of-two cyclotomics, in scope of
   Anthropic's paper 01) is not used.

### LC-H1 KEM = X-Wing

`LC-H1` key establishment is exactly X-Wing
(draft-connolly-cfrg-xwing-kem-11; checked against its test vectors):

```
ss = SHA3-256(ss_mlkem || ss_x25519 || ct_x25519 || pk_x25519 || "\.//^\")
public key  = pk_mlkem (1184 B) || pk_x25519 (32 B)    = 1216 B
private key = 32-byte seed -> SHAKE256 -> ML-KEM d||z (64 B) || X25519 scalar (32 B)
ciphertext  = ct_mlkem (1088 B) || ct_x25519 (32 B)    = 1120 B
```

It is built on Go's standard-library `crypto/mlkem`, `crypto/ecdh` and
`crypto/sha3`. `hybridkem` tests check byte-level interoperability with
CIRCL's `kem/xwing` (same seed gives the same keys; each side decapsulates the
other's ciphertexts; low-order X25519 points are handled identically). CIRCL's
implementation is itself checked against the draft's test vectors
(`go test github.com/cloudflare/circl/kem/xwing`).

`LC-P1` and `LC-C0` use LatticeCore-specific labelled combiners
(`HKDF-SHA-384(ss_mlkem, info="LatticeCore-P1-KEM-v2", L=32)`, CNSA 2.0, and
`SHA3-256("LatticeCore-C0-KEM" || ss_x || ct_x || pk_x)`).

### Composite signatures

For `LC-H1`, a signature is an Ed25519 signature **and** an ML-DSA-65
signature over the same domain-separated message, and verification requires
both:

```
M' = "LatticeCore-Composite-v1" || 0x00 || len8(suite) || suite ||
     len16(context) || context || D(msg)        D = SHA3-512 (SHA-512 for LC-P1)
```

ML-DSA also gets the FIPS 204 context `"LatticeCore/<suite>"` and signs in
hedged (randomized) mode. Binding the suite ID into `M'` defeats stripping and
downgrade attacks: a hybrid signature cannot be cut down to one component, or
relabelled as `LC-C0`, and still verify. The tests cover these cases.

### Batch signing and dual anchoring (`batchsig`)

```
leaf_i  = H(0x00 || "LatticeCore-Batch-v1" || u64 i || u32 len || record_i)
pad_i   = H(0x02 || "LatticeCore-Batch-v1" || u64 i)       n <= i < 2^d, d = ceil(log2 n)
node    = H(0x01 || left || right)                           H = SHA-256 (SHA-384 for LC-P1)
rootMsg = "LatticeCore-BatchRoot-v1" || len8 suite || len8 anchorAlg || u64 batchID || u64 n || len8 root
```

The root message is signed with the composite key (context `batchroot`) and,
for `LC-D1`, also with SLH-DSA (FIPS 205 context
`LatticeCore/anchor/batchroot`). Verifiers require both. The tree is padded,
so every proof has exactly `d` hashes. Because the suite ID and anchor
algorithm are in `rootMsg`, removing the anchor and relabelling the root as
`LC-H1` breaks the composite signature. The leaf index is hashed into the
leaf, and the batch ID and size are in `rootMsg`, so proofs cannot be moved
between positions or batches. `BuildProof` regenerates a record's proof from a
retained batch without re-signing. `auditlog.Log.Checkpoint` dual-anchors
batches of entry hashes, and `auditlog.VerifyCheckpoints` checks that they
cover the log contiguously.

## Layout

```
suite/          suite registry + policy (allowed suites, legacy gate)
hybridkem/      KEM: X-Wing for LC-H1; ML-KEM-1024; X25519; HKDF key derivation
compositesig/   Ed25519 + ML-DSA composite signatures, key/signature encodings
anchor/         SLH-DSA (FIPS 205) anchor signatures: SHAKE-128s (default), 192s, 256s
batchsig/       padded Merkle batch signing, inclusion proofs, dual anchoring (LC-D1)
envelope/       AES-256-GCM per-object DEKs wrapped by a versioned KEK;
                SoftwareKEK, PKCS#11/HSM stub, rotation + Rewrap without re-encrypting
webhook/        "LC-Signature: t=<unix>,suite=LC-H1,sig=<base64url>" signing,
                timestamp tolerance, replay guard, net/http middleware
auditlog/       append-only, hash-chained, composite-signed log; JSONL persistence;
                dual-anchored batch checkpoints
internal/wire/  length-prefixed big-endian encoding helpers
internal/simdfix/ VZEROUPPER workaround for CIRCL's AVX2 ML-DSA code (see below)
cmd/lcdemo/     end-to-end payments walkthrough of every package
cmd/lcbench/    benchmarks -> results/bench.json, sizes.json, env.json
scripts/        run.sh (macOS/Linux), run.ps1 (Windows)
```

## Running it

The module path is `github.com/NitaiB1/latticecore-research/pq-core`.

You need **Go 1.26 or newer** (https://go.dev/dl/). Every command uses
relative paths, so it works the same on Linux, macOS and Windows. Run from
the repository root.

| Task | macOS / Linux | Windows (PowerShell) |
|---|---|---|
| Vet + unit tests | `make test` or `./scripts/run.sh test` | `.\scripts\run.ps1 test` |
| End-to-end demo | `make demo` or `./scripts/run.sh demo` | `.\scripts\run.ps1 demo` |
| Benchmarks to JSON | `make results` or `./scripts/run.sh results` | `.\scripts\run.ps1 results` |
| Quick benchmark smoke run | `make results-quick` | `.\scripts\run.ps1 results-quick` |
| Go-native benchmarks | `make bench` | `.\scripts\run.ps1 bench` |
| Everything | `./scripts/run.sh all` | `.\scripts\run.ps1 all` |

Plain Go works everywhere too:

```
go test ./...
go run ./cmd/lcdemo
go run ./cmd/lcbench                  # 10 runs x 500ms per benchmark; median + IQR
go run ./cmd/lcbench -count 20 -benchtime 1s   # more, longer runs
```

### Benchmark output

`cmd/lcbench` writes to `./results/` (override with `-out`):

- `bench.json`: per operation the median over `-count` runs (`ns_per_op`, `us_per_op`, `ops_per_sec`), the first/third quartiles and IQR across runs (`us_per_op_q1`, `us_per_op_q3`, `us_per_op_iqr`), min/max, the per-run values (`us_per_op_runs`), allocations and iterations, grouped as `primitive` (raw library calls, including SLH-DSA), `suite` (LatticeCore KEM/signature), `component` (envelope, webhook, audit log) and `batch` (batchsig SignBatch / VerifyRoot / VerifyProof / VerifyBatch)
- `sizes.json`: key, ciphertext and signature sizes per primitive (including SLH-DSA) and per suite, measured from real objects, plus webhook header and envelope overhead. `batches` lists, for LC-H1, LC-D1 and LC-P1 at n = 128/256/1024, the encoded root-signature and proof sizes, measured per-record bytes, and the paper's raw model `S/n + h*d`
- `env.json`: Go version, OS/arch, CPU model, core count, dependency versions

Benchmark numbers depend on the machine. For a paper, run on a dedicated,
idle machine, keep the default 10 runs (or raise `-count`), report the median
and IQR, and report the environment from `env.json`.

### Reference numbers (sanity check only)

These come from a shared 2-vCPU cloud VM (Intel Xeon @ 2.30 GHz, Go 1.25,
linux/amd64, earlier single-run `-benchtime 1s` measurements). Expect ±15% run-to-run noise there; see `results-xeon2-20261208/bench.json` (the committed run below) for medians and IQRs.

| Operation | LC-H1 | LC-P1 | LC-C0 |
|---|---|---|---|
| KEM encaps | ~113 µs | ~78 µs | ~68 µs |
| KEM decaps | ~106 µs | ~108 µs | ~34 µs |
| Sign | ~232 µs | ~266 µs | ~18 µs |
| Verify | ~81 µs | ~57 µs | ~40 µs |
| KEM public key / ciphertext | 1216 / 1120 B | 1568 / 1568 B | 32 / 32 B |
| Signature (encoded) | 3384 B | 4638 B | 75 B |
| Webhook header | 4555 B | 6227 B | 143 B |

Committed run `results-xeon2-20261208/` (`bench.json`, `sizes.json`, `env.json`;
generated 2026-12-08T20:30:20Z; 10 runs x 500 ms, medians; Go 1.25.0, CIRCL
v1.6.5, linux/amd64 on a 2-vCPU Intel Xeon @ 2.30 GHz VM). Paper 1 reads this
run by default:

| Operation | Median |
|---|---|
| LC-P1 (CNSA 2.0) KEM encaps / decaps | 80.7 / 101.4 µs |
| LC-P1 sign / verify (SHA-512 pre-hash) | 251.1 / 47.3 µs |
| SLH-DSA-SHAKE-128s keygen / sign / verify | 101 ms / 765 ms / 740 µs |
| SLH-DSA-SHAKE-192s sign / verify | 1.33 s / 1.14 ms |
| SLH-DSA-SHAKE-256s sign / verify | 1.14 s / 1.52 ms |
| batchsig LC-H1 n=128: SignBatch / VerifyRoot / VerifyProof | 335 µs / 74.7 µs / 1.6 µs |
| batchsig LC-D1 n=256: SignBatch / VerifyRoot / VerifyProof | 766 ms / 912 µs / 1.8 µs |
| batchsig LC-P1 n=128 (SHA-384 tree): SignBatch / VerifyRoot | 386 µs / 49.6 µs |

Per-record authentication bytes (measured encodings, public keys distributed
separately): LC-H1 at n=128 is 266.9 B; LC-D1 at n=256 is 317.2 B (raw model
265.9 → 307.7 B, +16%); LC-P1 at n=128 (h = 48) is 388.9 B. Unbatched, these
would be 5,357 B, 13,245 B and 7,219 B.

### Performance note: CIRCL ML-DSA and VZEROUPPER

CIRCL v1.6.5's AVX2 ML-DSA assembly (`sign/internal/dilithium/amd64.s`, 10
functions) returns without `VZEROUPPER`. On the benchmark Xeon, the dirty
upper-YMM state made SSE code that ran next on the same thread (notably
SHA-NI SHA-256) far slower. In `bench.json`, ML-DSA-65 verify followed by
2,047 SHA-256 calls takes 16.1 ms without `VZEROUPPER` and 0.27 ms with it
(about 60x). An LC-H1 batch verify of 1,024 records took 13.7 ms before the
fix (an earlier measurement, not in the committed run) and 0.61 ms after
(the committed run). `internal/simdfix.Clear()` runs `VZEROUPPER`
(only on amd64 CPUs with AVX) after every ML-DSA call in `compositesig`. It
does not change any result. `bench.json` includes the comparison row
`ML-DSA-65 Verify + 2047xSHA-256` (no VZEROUPPER vs with VZEROUPPER). This
has been reported upstream as https://github.com/cloudflare/circl/issues/740 (8 Dec 2026); remove the workaround once CIRCL is fixed.
Apple Silicon (arm64) is not affected.

## Security caveats

- **Prototype, not audited.** No third-party review has been done. Do not
  protect real funds or card data with it.
- **Side channels.** Constant-time behaviour comes only from the underlying
  libraries (Go standard library, Cloudflare CIRCL). LatticeCore's own code
  has not been tested for timing or power side channels.
- **Software keys.** `SoftwareKEK` keeps KEKs in process memory for
  development. Production KEKs belong in an HSM or cloud KMS; `PKCS11KEK` is
  a stub showing the interface.
- **Draft standards.** X-Wing and the composite-signature construction follow
  IETF drafts that may still change. The suite registry exists so they can be
  replaced without touching applications.
- **SLH-DSA signing is slow** (roughly 0.8-1.3 s per signature for the "s"
  sets on the benchmark VM). That is fine for one anchor per batch or
  checkpoint, but don't use it per message. Use the "f" sets if signing
  latency matters more than size.
- **Large headers.** `LC-H1` webhook headers are about 4.5 KB and `LC-P1`
  about 6.2 KB. That is within common 8 KB per-header limits (e.g. nginx
  defaults), but check your proxies and load balancers.
- **Replay store.** `MemoryReplayGuard` is per process. Multi-instance
  deployments need a shared store (for example Redis `SETNX`).
- **Private-key encodings** (`Bytes()`) are raw secret material. Never log
  or commit them; `.gitignore` excludes common key file extensions.

## Next steps (not in this prototype)

- Real PKCS#11 provider (Thales Luna / Entrust nShield / AWS CloudHSM) and cloud KMS providers
- Hybrid TLS (X25519MLKEM768) configuration helpers for services and mobile SDKs
- Key directory and rotation service, with signed key manifests
- Hardware-wallet and threshold signing for the exchange and custody product
- Independent cryptographic review and side-channel testing before any production use

## License

Apache License, Version 2.0, like the rest of the repository's code (see
`../LICENSE`).
