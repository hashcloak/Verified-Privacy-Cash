import Connection.Proofs.Examples
open Aeneas Aeneas.Std Result

/-! # Findings

REVIEW SURFACE. Two findings, L1 and A0: the spec allows a `transact` instruction that the code
rejects. The completeness theorems exclude both (hypotheses `notL1`, `notA0`); there are no
others. Each finding has two theorems:
- **Evidence of the issue:** in a situation where every other hypothesis of
  `transact_complete_except_L1_A0` holds, the spec allows the transaction and the code rejects
  it.
- **Its scope,** in every deployment and chain state. L1: the code rejects every internal
  transfer. A0: `proof_a` and `proof_c` are decoded differently on 64 zero bytes.

Details and recommendations: `FINDINGS.md`. The evidence uses the example deployment
(`Proofs/ExampleDeployment.lean`), whose cryptography is fake; the `attribute` line sets the
spec's hashes to the example's. -/

namespace Connection

variable {d : CodeModel.Deployment} {s : CodeModel.State} {tx : TransactTx}
  {sysvarRent : Option (Nat → U64)}

attribute [local instance] Example.poseidon Example.specSha

/-! ## L1: internal transfers are rejected

The docs and the spec allow an external amount of zero; `check_public_amount` rejects it
(`checkPublicAmount_L1`, `Proofs/Checks.lean`). -/

/-- **L1, evidence of the issue: the spec allows an internal transfer that the code rejects.** -/
theorem L1_spec_allows_code_rejects
    (usize64 : Usize.max = 2 ^ 64 - 1) :                   -- [assumption] `usize` is 64 bits, as on Solana
    -- Inside the ∃: all of these hold together in some situation, so the issue occurs.
    -- in the order of `transact_complete_except_L1_A0`:
    ∃ (d : CodeModel.Deployment) (rent : Nat → U64)
      (C : CodeModel.AltBn128Contracts d.crypto.altBn128 Unit Unit Unit)
      (tx : TransactTx)
      (sysvarRent : Option (Nat → U64))
      (oldState : CodeModel.State),
      ProgramNotSystem d                                   -- notSystem
      ∧ PairingLaws C.e                                    -- laws
      ∧ HashesAgree d                                      -- hashes
      ∧ TransactCompleteHypotheses d rent C tx sysvarRent oldState -- hyps
      ∧ tx.args.extAmount.val = 0                          -- L1: an internal transfer
      ∧ tx.args.proof.proof_a.val ≠ List.replicate 64 0#u8 -- notA0 (the next issue)
      ∧ SpecAllows C rent oldState tx                      -- the spec allows it,
      ∧ ¬ Accepts d oldState (tx.env sysvarRent) tx.instruction := -- but the code rejects it
  Example.examples_L1_spec_allows_code_rejects usize64

/-- **L1, its scope: the code rejects every internal transfer**, in every deployment and chain
    state. -/
theorem code_rejects_internal_transfer
    (internalTransfer : tx.args.extAmount.val = 0) :       -- [premise] the external amount is 0
    ¬ Accepts d s (tx.env sysvarRent) tx.instruction :=
  fun hacc => accepts_ext_ne_zero hacc internalTransfer

/-! ## A0: `proof_a` and `proof_c` are decoded with different encodings (no practical impact)

The code decodes `proof_a` and `proof_c` differently: on 64 zero bytes, the syscalls (`proof_c`)
return the identity point, arkworks (`negate_g1`, `proof_a`) fails (`A0_decoders_differ`).
The spec decodes like the syscalls, so there's a discrepancy between the code model and spec
there.

**No practical impact:** producing a valid proof whose `proof_a` is 64 zero bytes is as hard as
forging one, so the evidence needs the example's trivial pairing. Reported (Informational)
because reading points of one type with different encodings does no harm now, but can easily
cause bugs when the code changes. -/

/-- **A0, evidence of the issue: the spec allows a `proof_a` of 64 zero bytes that the code
    rejects.** -/
theorem A0_spec_allows_code_rejects
    (usize64 : Usize.max = 2 ^ 64 - 1) :                   -- [assumption] `usize` is 64 bits, as on Solana
    -- Inside the ∃: all of these hold together in some situation, so the issue occurs.
    -- in the order of `transact_complete_except_L1_A0`:
    ∃ (d : CodeModel.Deployment) (rent : Nat → U64)
      (C : CodeModel.AltBn128Contracts d.crypto.altBn128 Unit Unit Unit)
      (tx : TransactTx)
      (sysvarRent : Option (Nat → U64))
      (oldState : CodeModel.State),
      ProgramNotSystem d                                   -- notSystem
      ∧ PairingLaws C.e                                    -- laws
      ∧ HashesAgree d                                      -- hashes
      ∧ TransactCompleteHypotheses d rent C tx sysvarRent oldState -- hyps
      ∧ tx.args.extAmount.val ≠ 0                          -- notL1 (previous issue)
      ∧ tx.args.proof.proof_a.val = List.replicate 64 0#u8 -- A0: `proof_a` is 64 zero bytes
      ∧ SpecAllows C rent oldState tx                      -- the spec allows it,
      ∧ ¬ Accepts d oldState (tx.env sysvarRent) tx.instruction := -- but the code rejects it
  Example.examples_A0_spec_allows_code_rejects usize64

/-- **A0, its scope: `proof_a` and `proof_c` are decoded differently.** On 64 zero bytes,
    `negate_g1` (used for `proof_a`) fails, while the syscalls (used for `proof_c`, and by the
    spec) return the identity point. -/
theorem A0_decoders_differ {a : Std.Array U8 64#usize}
    (zeros : a.val = List.replicate 64 0#u8) :              -- [premise] 64 zero bytes
    CodeModel.negateG1 a = ok none                          -- `negate_g1` fails,
    ∧ CodeModel.syscallDecodeG1 a = some ⟨0, 0, true⟩ :=  -- the syscalls return the identity
  negateG1_A0 zeros

end Connection
