import Connection.Proofs.Goals
import Connection.Proofs.Examples
open Aeneas Aeneas.Std Result

/-! # The spec's security goals, stated of the code model

REVIEW SURFACE, read after `ConnectionTheorems.lean`. Every proof here is one line pointing into
`Proofs/`, which is not for review.

A sanity check, not a new result: each goal is a property of the spec (`Spec/Statements.lean`,
`Spec.Goals`), stated here of the code and proved from the connection theorems
(`run_sound`, `transact_sound`, and for G3 `transact_complete_except_L1_A0`).

## Contents

1. **The security goals hold for the code**, grouped by hypotheses (G1, G5 | G2, G4 | G3):
   - goals about histories (G1a–G1d, G5a, G5b) hold of the code run's spec run;
   - goals about one spec transaction (G2a, G4a, G4b) hold of every `transact` instruction the
     code accepts;
   - G3a and G3b use completeness;
   - G2b has no code version: it is about circuit witnesses only.
2. **Non-vacuity** of what `NonVacuityStatements.lean` does not cover.

Each statement opens with `withSyscallSpec C in`; it only fixes the spec's groups, pairing and
key to the program's (`syscallGroups`, `syscallPairing`, `programDeployment`). -/

namespace Connection

/-! ## 1. The security goals hold for the code

### G1 and G5: goals about histories

For a code run from genesis to `sₙ` that initialized the program, under the hypotheses of
`run_sound`: the code run's spec run (`IsSpecRunOf`) satisfies the goal, for any witnesses of its
proofs where the goal needs them. A spec run ends at its last spec transaction
(`Spec.Run.final`): steps after it are checked by `run_sound`, not by these goals. -/

section
variable {G1 G2 GT : Type} [AddCommGroup G1] [Module Spec.F G1] [Inhabited G2]
  [CommGroup GT] [Spec.PoseidonHashes] [Spec.Sha]
variable {d : CodeModel.Deployment} {rent : Nat → U64} {s₀ sₙ : CodeModel.State}
  {steps : List RunStep}
  (notSystem : ProgramNotSystem d)                         -- [assumption] see the definition
  (C : CodeModel.AltBn128Contracts d.crypto.altBn128 G1 G2 GT)
                                                           -- [assumption] the syscall contracts
  (laws : PairingLaws C.e)                                 -- [assumption] the pairing laws
  (hashes : HashesAgree d)                                 -- [assumption] the hashes are the spec's
  (everyTxAssumptions : TransactAssumptionsInRun d steps)  -- [assumption] as in `run_sound`
  (sameRent : SameRentInRun rent steps)                    -- [assumption] same rent as the spec
  (genesis : CodeModel.Genesis d.programId s₀)             -- [premise] a code run from genesis
  (codeRun : CodeRun d s₀ steps sₙ)                        --   ...through `steps` to `sₙ`
  (hi : Initialized d sₙ)                                  -- [premise] the program is initialized
include notSystem C laws hashes everyTxAssumptions sameRent genesis codeRun hi

/-! #### G1. Balance -/

/-- **G1a for the code**: every spend in the code run is of a real note
    (`SpendsAreGenuine`). -/
theorem spendsAreGenuine_code :
    withSyscallSpec C in
    (∃ (params : Spec.InitParams) (specRun : SpecRun C params),
      specRun.IsSpecRunOf d rent steps ∧
      ∀ wit, specRun.WitnessesFor wit → Spec.Goals.SpendsAreGenuine specRun wit)
      ∨ AddressCollision d (proofsIn steps) :=
  or_collision fun hc => spends_are_genuine_pf genesis codeRun notSystem C laws hashes
    (RunFacts.of_assumptions everyTxAssumptions hc) sameRent.events hi

/-- **G1b for the code**: no note is spent twice in the code run (`NoDoubleSpend`). -/
theorem noDoubleSpend_code :
    withSyscallSpec C in
    (∃ (params : Spec.InitParams) (specRun : SpecRun C params),
      specRun.IsSpecRunOf d rent steps ∧
      ∀ wit, specRun.WitnessesFor wit → Spec.Goals.NoDoubleSpend specRun wit)
      ∨ AddressCollision d (proofsIn steps) :=
  or_collision fun hc => no_double_spend_pf genesis codeRun notSystem C laws hashes
    (RunFacts.of_assumptions everyTxAssumptions hc) sameRent.events hi

/-- **G1c for the code**: at the end of the code run, the pool's SOL exactly backs the
    unspent notes (`PoolBacksNotes`). -/
theorem poolBacksNotes_code :
    withSyscallSpec C in
    (∃ (params : Spec.InitParams) (specRun : SpecRun C params),
      specRun.IsSpecRunOf d rent steps ∧
      ∀ wit, specRun.WitnessesFor wit → Spec.Goals.PoolBacksNotes params specRun wit)
      ∨ AddressCollision d (proofsIn steps) :=
  or_collision fun hc => pool_backs_notes_pf genesis codeRun notSystem C laws hashes
    (RunFacts.of_assumptions everyTxAssumptions hc) sameRent.events hi

/-- **G1d for the code**: every spend in the code run uses the owner's secret key
    (`OnlyOwnerSpends`). -/
theorem onlyOwnerSpends_code :
    withSyscallSpec C in
    (∃ (params : Spec.InitParams) (specRun : SpecRun C params),
      specRun.IsSpecRunOf d rent steps ∧
      ∀ wit, specRun.WitnessesFor wit → Spec.Goals.OnlyOwnerSpends specRun wit)
      ∨ AddressCollision d (proofsIn steps) :=
  or_collision fun hc => only_owner_spends_pf genesis codeRun notSystem C laws hashes
    (RunFacts.of_assumptions everyTxAssumptions hc) sameRent.events hi

/-! #### G5. Admin control -/

/-- **G5a for the code**: only the code run's admin changes, each signed by the initializer,
    change the config (`OnlyAuthoritiesChangeConfig`). By `toDeploymentData`, the
    initializer is the deployment's admin key, when it has one. -/
theorem onlyAuthoritiesChangeConfig_code :
    withSyscallSpec C in
    (∃ (params : Spec.InitParams) (specRun : SpecRun C params),
      specRun.IsSpecRunOf d rent steps ∧
      Spec.Goals.OnlyAuthoritiesChangeConfig params specRun)
      ∨ AddressCollision d (proofsIn steps) :=
  or_collision fun hc => only_authorities_change_config_pf genesis codeRun notSystem C laws hashes
    (RunFacts.of_assumptions everyTxAssumptions hc) sameRent.events hi

/-- **G5b for the code**: the authorities never change, and the fee rates and fee error margin
    stay at most 100% (`AdminPowersLimited`). -/
theorem adminPowersLimited_code :
    withSyscallSpec C in
    (∃ (params : Spec.InitParams) (specRun : SpecRun C params),
      specRun.IsSpecRunOf d rent steps ∧
      Spec.Goals.AdminPowersLimited params specRun)
      ∨ AddressCollision d (proofsIn steps) :=
  or_collision fun hc => admin_powers_limited_pf genesis codeRun notSystem C laws hashes
    (RunFacts.of_assumptions everyTxAssumptions hc) sameRent.events hi

end

/-! ### G2 and G4: goals about one spec transaction

For a `transact` instruction that `step` accepts after a code run from genesis, under the hypotheses
of `transact_sound`, between the mapped worlds before and after. -/

section
variable {G1 G2 GT : Type} [AddCommGroup G1] [Module Spec.F G1] [Inhabited G2]
  [CommGroup GT] [Spec.PoseidonHashes] [Spec.Sha]
variable {d : CodeModel.Deployment} {rent : Nat → U64} {s s' : CodeModel.State}
  {tx : TransactTx} {sysvarRent : Option (Nat → U64)} {events : List CodeModel.CommitmentData}
  (notSystem : ProgramNotSystem d)                             -- [assumption] see the definition
  (C : CodeModel.AltBn128Contracts d.crypto.altBn128 G1 G2 GT)
                                                           -- [assumption] the syscall contracts
  (laws : PairingLaws C.e)                                 -- [assumption] the pairing laws
  (hashes : HashesAgree d)                                 -- [assumption] the hashes are the spec's
  (txAssumptions : TransactAssumptions d tx.ctx tx.args.proof)
                                                           -- [assumption] as in `transact_sound`
  (sameRent : SameRent rent sysvarRent)                    -- [assumption] same rent as the spec
  (reachable : CodeModel.Reachable d s)                    -- [premise] a code run from genesis reached `s`
  (hstep : CodeModel.Run d s [.program (tx.env sysvarRent) tx.instruction events] s')
                                                           -- [premise] ...then accepted a `transact` instruction
include notSystem C laws hashes txAssumptions sameRent reachable hstep

/-! #### G2. Non-malleability

G2b (`shared_nullifier_requires_owner_key`) has no code version: it is about circuit witnesses
only. -/

/-- **G2a for the code**: if the accepted `transact` instruction has the public inputs of a
    well-formed honest spec transaction `T`, the two pay out the same (`SamePayout`). -/
theorem samePayout_code :
    withSyscallSpec C in
    HoldsMapped d rent tx s s' (fun inputs _ _ =>        -- the accepted instruction, mapped:
      ∀ (T : Spec.TxInputs)                                -- [premise] an honest spec transaction, seen
                                                           --   but not yet accepted
        (_hT : Spec.Goals.ExtDataWellFormed T)             -- [premise] ...well formed
        (_hSame : T.pubInputs = inputs.pubInputs),         -- [attacker] the accepted instruction
                                                           --   has its public inputs
        Spec.Goals.SamePayout T inputs)
      ∨ AddressCollision d {tx.args.proof} :=
  or_collision fun hc => same_payout_code_pf reachable notSystem hstep C laws hashes
    txAssumptions (newDiffer_of_noCollision (Set.mem_singleton _) hc) sameRent

/-! #### G4. Correct public payouts -/

/-- **G4a for the code**: in the accepted `transact` instruction, only accounts that signed pay, and
    at most what they agreed to (`OnlySignersPay`). -/
theorem onlySignersPay_code :
    withSyscallSpec C in
    HoldsMapped d rent tx s s' Spec.Goals.OnlySignersPay
      ∨ AddressCollision d {tx.args.proof} :=
  or_collision fun hc => only_signers_pay_code_pf reachable notSystem hstep C laws hashes
    txAssumptions (newDiffer_of_noCollision (Set.mem_singleton _) hc) sameRent

/-- **G4b for the code**: in the accepted `transact` instruction, every account changes by exactly
    what it should receive minus what it should pay (`ExactPayouts`). -/
theorem exactPayouts_code :
    withSyscallSpec C in
    HoldsMapped d rent tx s s' Spec.Goals.ExactPayouts
      ∨ AddressCollision d {tx.args.proof} :=
  or_collision fun hc => exact_payouts_code_pf reachable notSystem hstep C laws hashes
    txAssumptions (newDiffer_of_noCollision (Set.mem_singleton _) hc) sameRent

end

/-! ### G3. Liveness: G3a and G3b

From the spec's G3a and G3b and completeness (`transact_complete_except_L1_A0`), so for the
whole `step`. `ReachesProgram`: what they take about the `transact` instruction as the owner
submits it.
- **No gap:** nothing changed since the spec run's last spec transaction
  (`toWorld? … = some specRun.final`); a transfer or admin change in that gap is not covered.
- **"Accepted"** means by core-model's `step`, which leaves out some of Solana's rejections
  (writable flags, rent exemption, compute and size limits; `core-model/README.md`).

`specRun`: any spec run ending at the code's world, the code run's mapped spec run
(`run_sound`) among them. -/

section
variable {G1 G2 GT : Type} [AddCommGroup G1] [Module Spec.F G1] [Inhabited G2]
  [CommGroup GT] [Spec.PoseidonHashes] [Spec.Sha]
variable {d : CodeModel.Deployment} {rent : Nat → U64} {s : CodeModel.State}
  (notSystem : ProgramNotSystem d)                             -- [assumption] see the definition
  (C : CodeModel.AltBn128Contracts d.crypto.altBn128 G1 G2 GT)
                                                           -- [assumption] the syscall contracts
  (laws : PairingLaws C.e)                                 -- [assumption] the pairing laws
  (hashes : HashesAgree d)                                 -- [assumption] the hashes are the spec's
  (crypto : CryptoSucceeds d.crypto C)                     -- [assumption] the hash and syscalls return values
  (runtime : RuntimeFacts rent)                            -- [assumption] 64-bit `usize`, positive rent
  (pdas : PdasOnlyByProgram d s)                           -- [assumption] only the program creates
                                                           --   accounts at its addresses
  (reachable : CodeModel.Reachable d s)                    -- [premise] a code run from genesis reached `s`
  (initialized : Initialized d s)                          -- [premise] the program is initialized
include notSystem C laws hashes crypto runtime pdas reachable initialized

/-- **G3a for the code.** An honest spend with no limit hit is accepted by `step`, or a hash break
    occurs. Excluded, as the code rejects them: L1 and A0 (`Findings.lean`). -/
theorem honestSpendIsAccepted_code
    {tx : TransactTx} {sysvarRent : Option (Nat → U64)}
    (reach : ReachesProgram d s tx.accounts tx.args.proof) -- [owner] the instruction as submitted
    (sameRent : SameRent rent sysvarRent)                  -- [assumption] same rent as the spec
    (notL1 : tx.args.extAmount.val ≠ 0)                    -- [finding L1] excluded
    (notA0 : tx.args.proof.proof_a.val ≠ List.replicate 64 0#u8) : -- [finding A0] excluded
    withSyscallSpec C in
    ∀ (inputs : Spec.TxInputs), toInputs? tx = some inputs → -- [premise] `tx`, mapped
    ∀ (params : Spec.InitParams) (specRun : Spec.Run (Spec.initWorld params))
      (wit : ℕ → Spec.Witness) (witness : Spec.Witness) (k : ℕ),
      toWorld? d rent s = some specRun.final →             -- [premise] nothing changed since the
                                                           --   spec run's last spec transaction
      specRun.WitnessesFor wit →                           -- [assumption T1]
      Spec.HonestSpend specRun wit inputs witness k →      -- [owner]
      Spec.LimitsNotHit specRun.final inputs →             -- [limit]
      Accepts d s (tx.env sysvarRent) tx.instruction
        ∨ Spec.SpendBlockedByBreak specRun wit inputs witness k
        ∨ AddressCollision d {tx.args.proof} :=
  honest_spend_is_accepted_pf reachable notSystem C laws hashes crypto runtime pdas initialized
    reach sameRent notL1 notA0

/-- **G3b for the code.** A way to withdraw notes worth `spentAmt` lamports exists, at least half
    reaches the recipient, and an honest `transact` instruction using that way is accepted by
    `step`, or a hash break occurs. A0 is excluded (`Findings.lean`); L1 cannot arise, as a
    withdrawal's amount is not zero. -/
theorem adminsCannotLockWithdrawals_code :
    withSyscallSpec C in
    ∀ (params : Spec.InitParams) (specRun : Spec.Run (Spec.initWorld params))
      (wit : ℕ → Spec.Witness) (spentAmt : ℕ),
      toWorld? d rent s = some specRun.final →             -- [premise] nothing changed since the
                                                           --   spec run's last spec transaction
      specRun.WitnessesFor wit →                           -- [assumption T1]
      2 ≤ spentAmt →                                       -- [premise] the total of the notes the owner spends
      ∃ payout feeAmount : ℕ,
        Spec.Goals.WithdrawalWay specRun.final.state.config spentAmt payout feeAmount
        ∧ spentAmt / 2 ≤ payout
        -- an honest `transact` instruction using that way:
        ∧ ∀ (tx : TransactTx) (sysvarRent : Option (Nat → U64)) (witness : Spec.Witness) (k : ℕ),
          ReachesProgram d s tx.accounts tx.args.proof →   -- [owner] the instruction as submitted
          SameRent rent sysvarRent →                       -- [assumption] same rent as the spec
          tx.args.proof.proof_a.val ≠ List.replicate 64 0#u8 → -- [finding A0] excluded
          ∀ inputs, toInputs? tx = some inputs →           -- [premise] `tx`, mapped
          Spec.HonestSpend specRun wit inputs witness k →  -- [owner] everything the owner controls
          witness.inAmt 0 + witness.inAmt 1 = (spentAmt : Spec.F) → -- [premise] it spends `spentAmt`
          inputs.extAmt = -(payout : ℤ) → inputs.f = feeAmount → -- [owner] it uses this split
          inputs.R ∈ Set.range specRun.final.state.tree.history →
                                                           -- [limit] the root is in the history
          Spec.treeHasRoom specRun.final.state.tree →      -- [limit] the tree is not full
          Spec.balancesFit inputs specRun.final →          -- [limit] no credited balance overflows
          Accepts d s (tx.env sysvarRent) tx.instruction
            ∨ Spec.SpendBlockedByBreak specRun wit inputs witness k
            ∨ AddressCollision d {tx.args.proof} :=
  admins_cannot_lock_withdrawals_pf reachable notSystem C laws hashes crypto runtime pdas
    initialized

end

/-! ## 2. Non-vacuity

The goals about histories and G2a, G4a, G4b are covered by `connection_nonvacuous` and
`transact_sound_nonvacuous` (`NonVacuityStatements.lean`). Here, in the same deliberately
insecure example deployment:
- **`admin_change_nonvacuous`:** `initialize`, `update_deposit_limit`, then a deposit; every run
  records the admin change, so G5a and G5b are not vacuous on one.
- **`liveness_code_nonvacuous`:** the withdrawal of `connection_nonvacuous`, with every split
  G3b allows, meets every hypothesis of G3a and G3b for the code, and `step` accepts it. -/

section
-- The spec's hashes, groups, pairing, key and SOL mint are the example deployment's, as the
-- theorems fix them (`syscallGroups`, `syscallPairing`, `programDeployment`).
attribute [local instance] Example.poseidon Example.specSha Example.specGroups Example.specG1Group
  Example.specG1Module Example.specGTGroup Example.specPairing
  Example.specDeployment

/-- **G5a and G5b for the code are not vacuous on an admin change**: the code run `initialize`,
    `update_deposit_limit` signed by the authority, then a deposit of 2 lamports, meets every
    hypothesis of `run_sound`, and its spec run (`IsSpecRunOf`) records an admin change. -/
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
      -- its mapped spec run records an admin change
      ∧ ∀ (params : Spec.InitParams) (specRun : Spec.Run (Spec.initWorld params)),
          specRun.IsSpecRunOf Example.deployment Example.rent steps →
          specRun.adminChangesUpTo specRun.txs.length ≠ [] :=
  Example.examples_admin_change_nonvacuous

/-- **G3a and G3b for the code are not vacuous, with a real spend the code accepts**: after
    `initialize` and a deposit of 2 lamports, for every way to withdraw 2 lamports
    (`WithdrawalWay`), the withdrawal spending the deposit's note that way meets every
    hypothesis of `honestSpendIsAccepted_code` and `adminsCannotLockWithdrawals_code`, and
    `step` accepts it. -/
theorem liveness_code_nonvacuous
    (h64 : Usize.max = 2 ^ 64 - 1) :                      -- `usize` is 64 bits, as on Solana
    ∃ (s : CodeModel.State)
      (params : Spec.InitParams) (specRun : Spec.Run (Spec.initWorld params))
      (wit : ℕ → Spec.Witness),
      -- the hypotheses of the section, for the example deployment
      LivenessCodeHypotheses Example.deployment Example.rent Example.contracts s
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
          ∧ ReachesProgram Example.deployment s tx.accounts tx.args.proof ∧ SameRent Example.rent sysvarRent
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

end Connection
