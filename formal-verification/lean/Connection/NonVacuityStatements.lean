import Connection.Proofs.Examples
open Aeneas Aeneas.Std Result

/-! # Non-vacuity

REVIEW SURFACE. A theorem "if H then C" is true but says nothing if its hypotheses H can never
hold together, or hold only in a trivial case, such as a run in which nothing happens. Lean
warns about neither. This file shows, on example code runs, that the hypotheses of every
theorem on the review surface can hold together, on runs in which things happen. The proofs
(not for review) are in `Proofs/Examples.lean` and `Proofs/Toy*.lean`.

## Why this set is enough

The review surface has three kinds of theorems. Two need non-vacuity statements here, and the
statements for those two cover the third:
1. **The connection theorems** (`ConnectionTheorems.lean`). Each statement here claims a
   theorem's hypothesis bundle (`TransactSoundHypotheses`, …, in `Hypotheses.lean`) and the
   shared hypotheses, exactly as the theorem takes them.
2. **The spec's goals for the code** (`CodeModelStatements.lean`). A goal's hypotheses are a
   connection theorem's, plus the spec goal's own hypotheses about the code run, mapped: for G1,
   witnesses of the spec run's proofs; for G2a, an honest spec transaction with the same public
   inputs; for G3, an honest spend after the spec run. That each part can hold on its own does
   not show that both hold on the same run, so each statement here claims both parts on one
   example code run.
3. **The spec's goals** (`Spec/Statements.lean`) need no statement of their own. The
   statements for 2 contain a spec run, or a spec transaction, that meets the spec goal's
   hypotheses, with the spec's hashes, groups and pairing set to the example's: the spec's
   classes carry no laws, so any instance is a legitimate one. G2b has no code version: its
   hypotheses (two witnesses that satisfy the circuit and reveal the same nullifier) hold for
   a witness of `connection_nonvacuous` taken twice.

The counterexamples of `Findings.lean` are examples themselves and need no non-vacuity.

| Theorem | Non-vacuity |
|---|---|
| `transact_sound` | `transact_sound_nonvacuous` |
| `run_sound` | `connection_nonvacuous`, `donation_nonvacuous`, `admin_change_nonvacuous` |
| `transact_complete_except_L1_A0` | `transact_complete_nonvacuous` |
| `run_complete_except_L1_A0` | `run_complete_nonvacuous` |
| G1a–G1d, and the spec's G1a–G1d, G2b | `connection_nonvacuous` |
| G5a, G5b, and the spec's | `connection_nonvacuous`; `admin_change_nonvacuous`, with both kinds of admin change |
| G2a, G4a, G4b, and the spec's | `transact_sound_nonvacuous` |
| G3a, G3b, and the spec's | `liveness_code_nonvacuous` |

Together, the examples contain every kind of step a code run has: `initialize`, a deposit, a
withdrawal that spends the deposit's note, an outside payment into the pool, and both kinds of
admin change.

## The example deployment

All examples run in one deliberately insecure deployment (`Proofs/Toy.lean`):
`G1 = G2 = GT = Unit`, every pairing is 1, Poseidon is always 1, SHA-256 is always zero, and
the PDA derivation is simplified; only the G1 decoding is real. The code never computes `H1`,
`H3`, `H4`; the example takes `H1` to be the identity and `H3`, `H4` the sums of their
arguments, so that its spec transactions have circuit witnesses. So the examples show that the
hypotheses can hold together, not that real cryptography reaches the same outcome. Where the
examples rely on fake cryptography, and why the hypotheses hold for the real system too:
`REPORT_NOTES.md`, "Where the examples rely on fake cryptography"; for the constant Poseidon,
`merkle_paths_exist` at the end of this file. -/

namespace Connection

section
attribute [local instance] Example.poseidon Example.specSha

/-! ## Runs: `run_sound`, G1, G5 -/

section
-- The spec's groups, pairing and key are the example deployment's, as `run_sound` fixes them
-- (`syscallGroups`, `syscallPairing`, `programDeployment`).
attribute [local instance] Example.specGroups Example.specG1Group Example.specG1Module
  Example.specGTGroup Example.specPairing Example.specDeployment

/-- **`run_sound`, G1 and G5 are not vacuous, on a real spend**: the code run `initialize`, a
    deposit of 2 lamports, then a withdrawal of 1 lamport with fee 1 that spends the deposit's
    note.
    - **`run_sound`'s hypotheses** all hold (`RunSoundHypotheses`);
    - **the goals' hypotheses** hold: the program is initialized, and the code run's spec run
      (`IsSpecRunOf`) has two spec transactions, with circuit witnesses `wit` for both;
    - **a real spend:** the withdrawal spends a non-zero note, the deposit's, at leaf 0. -/
theorem connection_nonvacuous :
    ∃ (s₀ sₙ : CodeModel.State) (steps : List RunStep),
      -- every hypothesis of `run_sound`, for the example deployment, and no address collision
      ProgramNotSystem Example.deployment ∧ PairingLaws Example.contracts.e
      ∧ HashesAgree Example.deployment
      ∧ RunSoundHypotheses Example.deployment Example.rent Example.contracts s₀ steps sₙ
      ∧ ¬ AddressCollision Example.deployment (proofsIn steps)
      -- the program is initialized
      ∧ Initialized Example.deployment sₙ
      -- the code run has a spec run, with two spec transactions
      ∧ ∃ (params : Spec.InitParams) (specRun : Spec.Run (Spec.initWorld params)),
          specRun.IsSpecRunOf Example.deployment Example.rent steps ∧ specRun.txs.length = 2
          -- with circuit witnesses for both
          ∧ ∃ wit : ℕ → Spec.Witness,
            (∀ j (h : j < specRun.txs.length), Spec.RelationS specRun.txs[j].pubInputs (wit j))
            -- in which spec transaction 1 spends a real note, the one the deposit put at leaf 0
            ∧ (wit 1).inAmt 0 ≠ 0 ∧ Spec.openedPos wit 1 0 = 0
            ∧ (wit 1).inNote 0 = Spec.leafNote wit 0 :=
  Example.examples_connection_nonvacuous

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
      -- and it has a spec run, which counts 1 lamport as donated
      ∧ ∃ (params : Spec.InitParams) (specRun : Spec.Run (Spec.initWorld params)),
          specRun.IsSpecRunOf Example.deployment Example.rent steps ∧ specRun.donated = 1 :=
  Example.examples_donation_nonvacuous

/-- **`run_sound`, G5a and G5b are not vacuous on either kind of admin change**: the code run
    `initialize`, `update_deposit_limit` and `update_global_config` signed by the authorities,
    then a deposit of 2 lamports.
    - **`run_sound`'s hypotheses** all hold (`RunSoundHypotheses`), and the program is
      initialized;
    - **both admin changes reach the spec:** its spec run (`IsSpecRunOf`) records a
      deposit-limit change and a fee-settings change. -/
theorem admin_change_nonvacuous :
    ∃ (s₀ sₙ : CodeModel.State) (steps : List RunStep),
      -- every hypothesis of `run_sound`, for the example deployment, and no address
      -- collision
      ProgramNotSystem Example.deployment ∧ PairingLaws Example.contracts.e
      ∧ HashesAgree Example.deployment
      ∧ RunSoundHypotheses Example.deployment Example.rent Example.contracts s₀ steps sₙ
      ∧ ¬ AddressCollision Example.deployment (proofsIn steps)
      -- the program is initialized
      ∧ Initialized Example.deployment sₙ
      -- it has a spec run, which records both kinds of admin change
      ∧ ∃ (params : Spec.InitParams) (specRun : Spec.Run (Spec.initWorld params)),
          specRun.IsSpecRunOf Example.deployment Example.rent steps
          ∧ (∃ ch ∈ specRun.adminChangesUpTo specRun.txs.length, ∃ l,
              ch.action = .depositLimit l)
          ∧ ∃ ch ∈ specRun.adminChangesUpTo specRun.txs.length, ∃ d w m,
              ch.action = .feeSettings d w m :=
  Example.examples_admin_change_nonvacuous

end

/-! ## One `transact` instruction: `transact_sound`, G2a, G4 -/

/-- **`transact_sound`, G2a, G4a and G4b are not vacuous, for a deposit and for a
    withdrawal**: in one deployment, the code accepts a deposit (`extAmount > 0`) and a
    withdrawal (`extAmount < 0`).
    - **`transact_sound`'s hypotheses** hold for each (`TransactSoundHypotheses`); they are
      also the hypotheses of G4a and G4b for the code. Together the two cover both payment
      paths: the signer pays the pool, and the pool pays the recipient.
    - **G2a's honest transaction:** the withdrawal maps to a spec transaction whose external
      data is well formed (`ExtDataWellFormed`), so it serves as both the honest transaction
      and the accepted one with its public inputs. -/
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
        ∧ Accepts d s (tx.env sysvarRent) tx.instruction ∧ tx.args.extAmount.val < 0
        -- whose spec transaction has well-formed external data (G2a)
        ∧ ∃ inputs, toInputs? tx = some inputs ∧ Spec.Goals.ExtDataWellFormed inputs) :=
  Example.examples_transact_sound_nonvacuous

/-! ## Completeness -/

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

/-! ## Liveness: G3a and G3b -/

section
-- The spec's groups, pairing and key are the example deployment's, as the goals fix them.
attribute [local instance] Example.specGroups Example.specG1Group Example.specG1Module
  Example.specGTGroup Example.specPairing Example.specDeployment

/-- **G3a and G3b are not vacuous, with a real spend the code accepts**: after `initialize`
    and a deposit of 2 lamports, for every way to withdraw 2 lamports (`WithdrawalWay`), the
    withdrawal spending the deposit's note that way meets the hypotheses of
    `honest_spend_is_accepted_code` and `config_changes_cannot_lock_withdrawals_code` about the
    instruction and the spec run, and `step` accepts it. It does not show that this spec run is the
    spec run of an example code run meeting `run_sound`'s hypotheses (`IsSpecRunOf`). -/
theorem liveness_code_nonvacuous
    (h64 : Usize.max = 2 ^ 64 - 1) :                      -- `usize` is 64 bits, as on Solana
    ∃ (s : CodeModel.State)
      (params : Spec.InitParams) (specRun : Spec.Run (Spec.initWorld params))
      (wit : ℕ → Spec.Witness),
      -- the hypotheses shared by all goals, for the example deployment
      ProgramNotSystem Example.deployment ∧ PairingLaws Example.contracts.e
      ∧ HashesAgree Example.deployment
      -- the hypotheses of G3a and G3b for the code about the run
      ∧ toWorld? Example.deployment Example.rent s = some specRun.final
      ∧ specRun.WitnessesFor wit
      -- for every way to withdraw 2 lamports
      ∧ ∀ payout feeAmount : ℕ,
        Spec.Goals.WithdrawalWay specRun.final.state.config 2 payout feeAmount →
        ∃ (tx : TransactTx) (sysvarRent : Option (Nat → U64)) (witness : Spec.Witness) (k : ℕ)
          (inputs : Spec.TxInputs),
          toInputs? tx = some inputs
          -- the hypotheses of G3a for the code about the `transact` instruction
          ∧ TransactCompleteHypotheses Example.deployment Example.rent Example.contracts tx
              sysvarRent s
          ∧ tx.args.extAmount.val ≠ 0 ∧ tx.args.proof.proof_a.val ≠ List.replicate 64 0#u8
          ∧ Spec.HonestSpend specRun wit inputs witness k
          ∧ Spec.LimitsNotHit specRun.final inputs
          -- a real spend
          ∧ witness.inAmt 0 ≠ 0
          -- the further hypotheses of G3b for the code: it spends 2 lamports, using that way
          ∧ witness.inAmt 0 + witness.inAmt 1 = ((2 : ℕ) : Spec.F)
          ∧ inputs.extAmt = -(payout : ℤ) ∧ inputs.f = feeAmount
          -- the code accepts it
          ∧ Accepts Example.deployment s (tx.env sysvarRent) tx.instruction :=
  Example.examples_liveness_code_nonvacuous h64

end

end

/-! ## The constant Poseidon of the examples

The examples' Poseidon is constant, so every Merkle opening is valid there. This shows that the
Merkle conditions the examples meet (the circuit's openings, `RootIsPast`, a known root) hold
for every hash function, the real Poseidon included. -/

section
variable [Spec.PoseidonHashes]

/-- **Merkle paths exist for every hash function.** For any `H2`, the leaf at any position `k`
    of the tree built by appending the leaves `cs` (fewer than `2^26`) has an opening valid
    against that tree's root, and the root is in the tree's root history. -/
theorem merkle_paths_exist (cs : List Spec.F) (hcap : cs.length < 2^26) (k : Fin (2^26)) :
    ∃ O : Spec.Opening, O.index = k
      ∧ O.Valid (Spec.leafAt cs k.val) (Spec.foldAppend cs Spec.initTree).root
      ∧ (Spec.foldAppend cs Spec.initTree).root
          ∈ Set.range (Spec.foldAppend cs Spec.initTree).history :=
  Example.merkle_path_exists cs hcap k

end

end Connection
