# Findings

| ID | Title | Severity |
|---|---|---|
| L1 | Documented internal transfers are rejected | Low |
| A0 | The verifier mixes two encodings of a curve point | Informational |

## L1. Documented internal transfers are rejected

The documentation lists internal transfers, with an external amount of zero, as a supported
transaction type, used to move, split or merge notes inside the pool. `check_public_amount`
(`utils.rs`) rejects every transaction with an external amount of zero, so these are
impossible. Every transaction must therefore deposit or withdraw, which links it to a public
account and weakens privacy.

Recommendation: accept an external amount of zero in `check_public_amount`, with the fee paid
from the pool, or remove internal transfers from the documentation.

## A0. The verifier mixes two encodings of a curve point

The verifier reads the proof's 64-byte point A in two ways. The `alt_bn128` syscalls, used
for the pairing check, follow EIP-196: 64 zero bytes are the identity point. `negate_g1`
decodes A with arkworks, whose format marks the identity with a flag bit and rejects 64 zero
bytes. So a proof whose A is the identity is rejected. No valid proof is affected: an honest
prover never produces that A, and forging a valid proof with it is infeasible. Two decoders
for one format are a common source of bugs; here the stricter one runs first, so the effect
is harmless.

Recommendation: decode A in `negate_g1` with the same convention as the syscalls (map the
all-zero input to itself), or use a single decoder for both.
