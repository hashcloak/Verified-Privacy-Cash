import Connection.Proofs.Examples
open Aeneas Aeneas.Std Result

/-! # Non-vacuity of the connection theorems

REVIEW SURFACE. The hypotheses of the connection theorems can all hold together, shown on
example code runs. Kept apart, as in the spec: the theorems do not depend on the examples,
whose proofs (not for review) are in `Proofs/Toy*.lean`. "Every hypothesis of a theorem holds"
is one named claim per theorem (`TransactConnectionHypotheses`, …, in `Hypotheses.lean`).

## Non-vacuity

All in one example deployment:
- **`connection_nonvacuous`:** `initialize`, a deposit of 2 lamports, then a withdrawal of 1
  lamport with fee 1 spending the deposit's note. Meets every hypothesis of `run_connection`
  and of the goals about histories (`CodeModelStatements.lean`), with a real spend.
- **`donation_nonvacuous`:** `initialize`, an outside action sending 1 lamport to the pool,
  then the deposit. Meets every hypothesis of `run_connection`; the spec run counts the
  lamport as donated.
- **`transact_connection_nonvacuous`:** the deposit and the withdrawal each meet every
  hypothesis of `transact_connection` (so also of G2a, G4a, G4b for the code).
- **`transact_complete_nonvacuous`:** after `initialize`, the deposit meets every hypothesis of
  `transact_complete_except_L1_A0`, and the spec allows it.
- **`run_complete_nonvacuous`:** the spec run of `initialize` and the deposit meets every
  hypothesis of `run_complete_except_L1_A0`.
G3a and G3b for the code: `CodeModelStatements.lean`.

The example deployment is deliberately insecure (`Proofs/Toy.lean`): `G1 = G2 = GT = Unit`,
every pairing 1, Poseidon always 1, SHA-256 always zero, a simplified PDA derivation; only the
G1 decoding is real. It shows the hypotheses can hold together, not that real cryptography
reaches the outcome. The code never computes `H1`, `H3`, `H4`; the example takes `H1` the
identity and `H3`, `H4` the sums of their arguments, so that its spec transactions have circuit
witnesses. -/

namespace Connection

section
attribute [local instance] Toy.toyPoseidon Toy.toySpecSha

/-- **The connection theorems are not vacuous, with a real spend**: a code run with a deposit
    and then a withdrawal.
    - **`run_connection`'s hypotheses** all hold (`RunConnectionHypotheses`);
    - **the goals' hypotheses** hold: the program is initialized, and `wit` are circuit
      witnesses for both spec transactions. These are the spec transactions of the code run's
      mapped spec run (`toSpecRunData`), so `wit` are witnesses for that spec run;
    - **a real spend:** the withdrawal spends a non-zero note, the deposit's, at leaf 0.
    So G1a–G1d are not vacuous on a spend. -/
theorem connection_nonvacuous :
    ∃ (d : CodeModel.Deployment)
      (C : CodeModel.AltBn128Contracts d.crypto.altBn128 Unit Unit Unit)
      (s₀ sₙ : CodeModel.State) (steps : List RunStep),
      -- every hypothesis of `run_connection`, and no address collision
      RunConnectionHypotheses d Toy.toyRent C s₀ steps sₙ
      -- the program is initialized, and the code run has two `transact` instructions
      ∧ Initialized d sₙ ∧ (toTxInputs steps).length = 2
      -- with circuit witnesses for both spec transactions
      ∧ ∃ wit : ℕ → Spec.Witness,
        (∀ j (h : j < (toTxInputs steps).length),
          Spec.RelationS (toTxInputs steps)[j].pubInputs (wit j))
        -- in which spec transaction 1 spends a real note, the one the deposit put at leaf 0
        ∧ (wit 1).inAmt 0 ≠ 0 ∧ Spec.openedPos wit 1 0 = 0
        ∧ (wit 1).inNote 0 = Spec.leafNote wit 0 :=
  Toy.examples_connection_nonvacuous

section
-- The spec's groups, pairing and key are the example deployment's, as `run_connection` fixes
-- them (`syscallGroups`, `syscallPairing`, `programKey`).
attribute [local instance] Toy.toySpecGroups Toy.toySpecG1Group
  Toy.toySpecG1Module Toy.toySpecGTGroup Toy.toySpecPairing Toy.toySpecDeployment

/-- **`run_connection` is not vacuous on an outside action**: the code run `initialize`, an
    outside action (`EnvStep`) sending 1 lamport to the pool, then a deposit of 2 lamports.
    - **`run_connection`'s hypotheses** all hold (`RunConnectionHypotheses`);
    - **the outside action reaches the spec:** its mapped spec run (`toSpecRunData`) counts the
      lamport as donated (`specRun.donated = 1`). -/
theorem donation_nonvacuous :
    ∃ (s₀ sₙ : CodeModel.State) (steps : List RunStep),
      -- every hypothesis of `run_connection`, for the example deployment, and no address
      -- collision
      RunConnectionHypotheses Toy.toyD Toy.toyRent Toy.toyC s₀ steps sₙ
      -- the code run contains an outside action
      ∧ (∃ step ∈ steps, step.event = .env)
      -- and its mapped spec run counts 1 lamport as donated
      ∧ ∀ (params : Spec.InitParams) (specRun : Spec.Run (Spec.initWorld params)), toSpecRunData Toy.toyD Toy.toyRent steps sₙ = some specRun.data →
          specRun.donated = 1 :=
  Toy.examples_donation_nonvacuous

end

/-- **`transact_connection` is not vacuous, for a deposit and for a withdrawal**: in one
    deployment, the code accepts a deposit (`extAmount > 0`) and a withdrawal (`extAmount < 0`),
    each meeting every hypothesis of `transact_connection` (`TransactConnectionHypotheses`).
    Together they cover both payment paths: the signer pays the pool, and the pool pays the
    recipient. -/
theorem transact_connection_nonvacuous :
    ∃ (d : CodeModel.Deployment) (rent : Nat → U64)
      (C : CodeModel.AltBn128Contracts d.crypto.altBn128 Unit Unit Unit),
      -- a deposit the code accepts, meeting every hypothesis
      (∃ (tx : TransactTx) (sysvarRent : Option (Nat → U64)) (s : CodeModel.State),
        TransactConnectionHypotheses d rent C tx sysvarRent s
        ∧ Accepts d s (tx.env sysvarRent) tx.instruction ∧ tx.args.extAmount.val > 0)
      -- and a withdrawal the code accepts, meeting every hypothesis
      ∧ (∃ (tx : TransactTx) (sysvarRent : Option (Nat → U64)) (s : CodeModel.State),
        TransactConnectionHypotheses d rent C tx sysvarRent s
        ∧ Accepts d s (tx.env sysvarRent) tx.instruction ∧ tx.args.extAmount.val < 0) :=
  Toy.examples_transact_connection_nonvacuous

/-- **`transact_complete_except_L1_A0` is not vacuous**: after `initialize`, a deposit of 2
    lamports (not L1) whose `proof_a` is the key's `alpha` (not A0) meets every hypothesis
    (`TransactCompleteHypotheses`), and the spec allows it. -/
theorem transact_complete_nonvacuous
    (h64 : Usize.max = 2 ^ 64 - 1) :                      -- `usize` is 64 bits, as on Solana
    ∃ s : CodeModel.State,
      TransactCompleteHypotheses Toy.toyD Toy.toyRent Toy.toyC Toy.depTx
        Toy.toyTx.minimumBalance s
      ∧ Toy.depTx.args.extAmount.val ≠ 0                   -- not L1
      ∧ Toy.depTx.args.proof.proof_a.val ≠ List.replicate 64 0#u8 -- not A0
      ∧ SpecAllows (d := Toy.toyD) Toy.toyC Toy.toyRent s Toy.depTx :=
  Toy.examples_transact_complete_nonvacuous h64

/-- **`run_complete_except_L1_A0` is not vacuous**: the spec run of `initialize` and that
    deposit meets every hypothesis (`RunCompleteHypotheses`). -/
theorem run_complete_nonvacuous
    (h64 : Usize.max = 2 ^ 64 - 1) :                      -- `usize` is 64 bits, as on Solana
    ∃ (params : Spec.InitParams) (specRun : SpecRun Toy.toyC params),
      RunCompleteHypotheses Toy.toyD Toy.toyRent Toy.toyC params specRun
      ∧ (∀ tx ∈ specRun.txs, tx.extAmt ≠ 0)                -- not L1
      ∧ (∀ tx ∈ specRun.txs, tx.π.A ≠ List.replicate 64 0)  -- not A0
      ∧ specRun.txs = [Toy.depInputs] :=                   -- one spec transaction: the deposit
  Toy.examples_run_complete_nonvacuous h64

end

end Connection
