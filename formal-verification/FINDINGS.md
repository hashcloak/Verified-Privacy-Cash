# Findings

| ID | Title | Severity |
|---|---|---|
| L1 | Documented internal transfers are rejected | Low |
| A0 | `proof_a` and `proof_c` are decoded with different encodings (no practical impact) | Informational |

## L1. Documented internal transfers are rejected

The documentation lists internal transfers, with an external amount of zero, as a supported
transaction type, used to move, split or merge notes inside the pool. `check_public_amount`
(`utils.rs`) rejects every transaction with an external amount of zero, so these are
impossible. Every transaction must therefore deposit or withdraw, which links it to a public
account and weakens privacy.

Recommendation: accept an external amount of zero in `check_public_amount`, with the fee paid
from the pool, or remove internal transfers from the documentation.

## A0. `proof_a` and `proof_c` are decoded with different encodings

**Impact: none in practice.** No transaction that a user, honest or not, can actually produce is
affected. We report it because reading points of one type with different encodings does no harm
now, but can easily cause bugs when the code changes.

**What differs.** `proof_a` and `proof_c` are both 64-byte G1 points, but the program reads them
with different encodings. `proof_c` (and the verifying key) are read only by the `alt_bn128`
syscalls, which follow EIP-196: 64 zero bytes are the identity point. `proof_a` is also decoded
by `negate_g1` with arkworks, whose format marks the identity with a flag bit and rejects 64 zero
bytes. So the program rejects every proof whose A is the identity, before the pairing check
runs, but reads a C of 64 zero bytes as the identity.

**Why it has no impact.** A proof with A = identity passes the pairing check only if
`e(α, β) · e(vk_x, γ) · e(C, δ) = 1`. Such a `C` exists mathematically, so the specification
(which follows the syscalls) allows these proofs, and the formal proof of completeness must
exclude them. But computing such a `C` is as hard as forging a proof, and an honest prover's A is
randomised, so it is the identity only with negligible probability. If someone could forge such
a proof, rejecting it would be the safer behaviour.

**Why we report it.** Here the mismatch only makes the program stricter on A, which is harmless.
But a future change that decodes a point with one encoding and checks it with the other could
accept or reject the wrong proofs.

Recommendation: decode A in `negate_g1` with the same convention as the syscalls (map the
all-zero input to itself), or use a single decoder for both.
