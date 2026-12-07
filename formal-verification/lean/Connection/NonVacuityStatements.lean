import Connection.Proofs.Examples
open Aeneas Aeneas.Std Result

/-! # Non-vacuity of the connection theorems

REVIEW SURFACE. The hypotheses of the connection theorems can all hold together, shown on
example code runs. Kept apart, as in the spec: the theorems do not depend on the examples,
whose proofs (not for review) are in `Proofs/Toy*.lean`. "Every hypothesis of a theorem holds"
is one named claim per theorem (`TransactSoundHypotheses`, …, in `Hypotheses.lean`).

## Non-vacuity

All in one example deployment:
- **`connection_nonvacuous`:** `initialize`, a deposit of 2 lamports, then a withdrawal of 1
  lamport with fee 1 spending the deposit's note. Meets every hypothesis of `run_sound`
  and of the goals about histories (`CodeModelStatements.lean`), with a real spend.
- **`donation_nonvacuous`:** `initialize`, an outside action sending 1 lamport to the pool,
  then the deposit. Meets every hypothesis of `run_sound`; the spec run counts the
  lamport as donated.
- **`transact_sound_nonvacuous`:** the deposit and the withdrawal each meet every
  hypothesis of `transact_sound` (so also of G2a, G4a, G4b for the code).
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
attribute [local instance] Example.poseidon Example.specSha

-- The spec's groups, pairing and key are the example deployment's, as `run_sound` fixes them.
attribute [local instance] Example.specGroups Example.specG1Group Example.specG1Module
  Example.specGTGroup Example.specPairing Example.specDeployment in
/-- **The connection theorems are not vacuous, with a real spend**: a code run with a deposit
    and then a withdrawal.
    - **`run_sound`'s hypotheses** all hold (`RunSoundHypotheses`);
    - **the goals' hypotheses** hold: the program is initialized, and the code run's spec run
      (`IsSpecRunOf`) has two spec transactions, with circuit witnesses `wit` for both;
    - **a real spend:** the withdrawal spends a non-zero note, the deposit's, at leaf 0.
    So G1a–G1d are not vacuous on a spend. -/
theorem connection_nonvacuous :
    ∃ (s₀ sₙ : CodeModel.State) (steps : List RunStep),
      -- every hypothesis of `run_sound`, for the example deployment, and no address collision
      ProgramNotSystem Example.deployment ∧ PairingLaws Example.contracts.e
      ∧ HashesAgree Example.deployment
      ∧ RunSoundHypotheses Example.deployment Example.rent Example.contracts s₀ steps sₙ
      ∧ ¬ AddressCollision Example.deployment (proofsIn steps)
      -- the program is initialized
      ∧ Initialized Example.deployment sₙ
      -- the code run's spec run has two spec transactions
      ∧ ∀ (params : Spec.InitParams) (specRun : Spec.Run (Spec.initWorld params)),
          specRun.IsSpecRunOf Example.deployment Example.rent steps → specRun.txs.length = 2
          -- with circuit witnesses for both
          ∧ ∃ wit : ℕ → Spec.Witness,
            (∀ j (h : j < specRun.txs.length), Spec.RelationS specRun.txs[j].pubInputs (wit j))
            -- in which spec transaction 1 spends a real note, the one the deposit put at leaf 0
            ∧ (wit 1).inAmt 0 ≠ 0 ∧ Spec.openedPos wit 1 0 = 0
            ∧ (wit 1).inNote 0 = Spec.leafNote wit 0 :=
  Example.examples_connection_nonvacuous

section
-- The spec's groups, pairing and key are the example deployment's, as `run_sound` fixes
-- them (`syscallGroups`, `syscallPairing`, `programKey`).
attribute [local instance] Example.specGroups Example.specG1Group
  Example.specG1Module Example.specGTGroup Example.specPairing Example.specDeployment

/-- **`run_sound` is not vacuous on an outside action**: the code run `initialize`, an
    outside action (`EnvStep`) sending 1 lamport to the pool, then a deposit of 2 lamports.
    - **`run_sound`'s hypotheses** all hold (`RunSoundHypotheses`);
    - **the outside action reaches the spec:** its spec run (`IsSpecRunOf`) counts the lamport as
      donated (`specRun.donated = 1`). -/
theorem donation_nonvacuous :
    ∃ (s₀ sₙ : CodeModel.State) (steps : List RunStep),
      -- every hypothesis of `run_sound`, for the example deployment, and no address
      -- collision
      ProgramNotSystem Example.deployment ∧ PairingLaws Example.contracts.e
      ∧ HashesAgree Example.deployment
      ∧ RunSoundHypotheses Example.deployment Example.rent Example.contracts s₀ steps sₙ
      ∧ ¬ AddressCollision Example.deployment (proofsIn steps)
      -- the code run contains an outside action
      ∧ (∃ step ∈ steps, step.event = .env)
      -- and its mapped spec run counts 1 lamport as donated
      ∧ ∀ (params : Spec.InitParams) (specRun : Spec.Run (Spec.initWorld params)),
          specRun.IsSpecRunOf Example.deployment Example.rent steps →
          specRun.donated = 1 :=
  Example.examples_donation_nonvacuous

end

/-- **`transact_sound` is not vacuous, for a deposit and for a withdrawal**: in one
    deployment, the code accepts a deposit (`extAmount > 0`) and a withdrawal (`extAmount < 0`),
    each meeting every hypothesis of `transact_sound` (`TransactSoundHypotheses`).
    Together they cover both payment paths: the signer pays the pool, and the pool pays the
    recipient. -/
theorem transact_sound_nonvacuous :
    ∃ (d : CodeModel.Deployment) (rent : Nat → U64)
      (C : CodeModel.AltBn128Contracts d.crypto.altBn128 Unit Unit Unit),
      -- a deposit the code accepts, meeting every hypothesis
      (∃ (tx : TransactTx) (sysvarRent : Option (Nat → U64)) (s : CodeModel.State),
        ProgramNotSystem d ∧ PairingLaws C.e ∧ HashesAgree d
        ∧ TransactSoundHypotheses d rent C tx sysvarRent s
        ∧ ¬ AddressCollision d {tx.args.proof}
        ∧ Accepts d s (tx.env sysvarRent) tx.instruction ∧ tx.args.extAmount.val > 0)
      -- and a withdrawal the code accepts, meeting every hypothesis
      ∧ (∃ (tx : TransactTx) (sysvarRent : Option (Nat → U64)) (s : CodeModel.State),
        ProgramNotSystem d ∧ PairingLaws C.e ∧ HashesAgree d
        ∧ TransactSoundHypotheses d rent C tx sysvarRent s
        ∧ ¬ AddressCollision d {tx.args.proof}
        ∧ Accepts d s (tx.env sysvarRent) tx.instruction ∧ tx.args.extAmount.val < 0) :=
  Example.examples_transact_sound_nonvacuous


/-- **`transact_complete_except_L1_A0` is not vacuous**: after `initialize`, a deposit of 2
    lamports (not L1) whose `proof_a` is the key's `alpha` (not A0) meets every hypothesis
    (`TransactCompleteHypotheses`), and the spec allows it. -/
theorem transact_complete_nonvacuous
    (h64 : Usize.max = 2 ^ 64 - 1) :                      -- `usize` is 64 bits, as on Solana
    ∃ s : CodeModel.State,
      ProgramNotSystem Example.deployment ∧ PairingLaws Example.contracts.e
      ∧ HashesAgree Example.deployment
      ∧ TransactCompleteHypotheses Example.deployment Example.rent Example.contracts Example.depTx
        Example.txEnv.minimumBalance s
      ∧ ¬ AddressCollision Example.deployment {Example.depTx.args.proof}
      ∧ Example.depTx.args.extAmount.val ≠ 0                   -- not L1
      ∧ Example.depTx.args.proof.proof_a.val ≠ List.replicate 64 0#u8 -- not A0
      ∧ SpecAllows (d := Example.deployment) Example.contracts Example.rent s Example.depTx :=
  Example.examples_transact_complete_nonvacuous h64

/-- **`run_complete_except_L1_A0` is not vacuous**: the spec run of `initialize` and that
    deposit meets every hypothesis (`RunCompleteHypotheses`). -/
theorem run_complete_nonvacuous
    (h64 : Usize.max = 2 ^ 64 - 1) :                      -- `usize` is 64 bits, as on Solana
    ∃ (params : Spec.InitParams) (specRun : SpecRun Example.contracts params),
      ProgramNotSystem Example.deployment ∧ PairingLaws Example.contracts.e
      ∧ HashesAgree Example.deployment
      ∧ RunCompleteHypotheses Example.deployment Example.rent Example.contracts params
      ∧ ¬ AddressCollision Example.deployment
          {proof | ∃ tx ∈ specRun.txs, fromSpecProof? tx = some proof}
      ∧ (∀ tx ∈ specRun.txs, tx.extAmt ≠ 0)                -- not L1
      ∧ (∀ tx ∈ specRun.txs, tx.π.A ≠ List.replicate 64 0)  -- not A0
      ∧ specRun.txs = [Example.depInputs] :=                   -- one spec transaction: the deposit
  Example.examples_run_complete_nonvacuous h64

end

end Connection
