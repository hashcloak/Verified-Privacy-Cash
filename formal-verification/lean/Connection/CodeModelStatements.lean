import Connection.Proofs.Goals
open Aeneas Aeneas.Std Result

/-! # The spec's security goals, stated of the code model

REVIEW SURFACE (the statements), read after `ConnectionTheorems.lean`.

A sanity check: the connection theorems should give the spec's security goals for the code. Here
each goal of the spec (`Spec/Statements.lean`, `Spec.Goals`) is stated of the code and proved
from a connection theorem and the spec's theorem for the goal. If a goal could not be proved this
way, either the connection theorem's conclusion would be too weak, or the goal would be stated
wrongly for the code.

Each goal takes the hypotheses of the connection theorem it is proved from, and adds only the
premises of the spec's own goal.

**The proofs show that each goal is a corollary.** Each proof applies the connection theorem it
names (`run_sound`, `transact_sound`, `transact_complete_except_L1_A0`) and the spec's theorem for
the goal; lemmas in `Proofs/Goals.lean` (not for review) only change the shape of a connection
theorem's conclusion. The proofs need no review.

## Contents

| Goal | Spec theorem | Code theorem | Proved from |
|---|---|---|---|
| G1a | `spends_are_genuine` | `spends_are_genuine_code` | `run_sound` |
| G1b | `no_double_spend` | `no_double_spend_code` | `run_sound` |
| G1c | `balance` | `balance_code` | `run_sound` |
| G1d | `honest_note_spent_only_with_owner_key` | `honest_note_spent_only_with_owner_key_code` | `run_sound` |
| G2a | `same_public_inputs_same_external_data` | `same_public_inputs_same_external_data_code` | `transact_sound` |
| G2b | `shared_nullifier_requires_owner_key` | none: about circuit witnesses only | — |
| G3a | `honest_spend_is_accepted` | `honest_spend_is_accepted_code` | `run_sound`, `transact_complete_except_L1_A0` |
| G3b | `config_changes_cannot_lock_withdrawals` | `config_changes_cannot_lock_withdrawals_code` | `run_sound`, `transact_complete_except_L1_A0` |
| G4a | `only_signers_pay` | `only_signers_pay_code` | `transact_sound` |
| G4b | `exact_payouts` | `exact_payouts_code` | `transact_sound` |
| G5a | `only_authorities_change_config` | `only_authorities_change_config_code` | `run_sound` |
| G5b | `admin_powers_limited` | `admin_powers_limited_code` | `run_sound` |

## Limits of the check

Three limits apply:
- **The goals see the code through the maps.** Each goal holds of the code's values as the maps
  (`Mapping.lean`) read them; if a map read the wrong value, the goal would be about that value.
- **The goals about histories and liveness stop at the last `transact` instruction.** A spec run
  ends right after its last transaction (`Spec.Run.final`). If the code run continues with an
  outside action or an admin change, `run_sound` checks that step, but no goal is claimed of the
  chain state after it. The goals about one transaction have no such limit.
- **Liveness means accepted by the Code Model.** The Code Model's `step` accepts more than Solana:
  it leaves out writable flags, rent exemption, and compute and size limits
  (`core-model/README.md`). So G3a and G3b say `step` accepts, not that Solana does.

Each goal's claim is under `withSyscallSpec C`, which only fixes the spec's groups, pairing and
key to the program's (`syscallGroups`, `syscallPairing`, `programDeployment`). -/

namespace Connection

/-- `MapsToSpec d rent tx oldState newState inputs oldWorld newWorld`: the `transact` instruction
    `tx` and the chain states before and after it map into the spec (`toInputs?`, `toWorld?`) as
    `inputs`, `oldWorld` and `newWorld`. The maps are functions, so these are unique. -/
def MapsToSpec (d : CodeModel.Deployment) (rent : Nat → U64) (tx : TransactTx)
    (oldState newState : CodeModel.State)
    (inputs : Spec.TxInputs) (oldWorld newWorld : Spec.World) : Prop :=
  toInputs? tx = some inputs                               -- `tx` maps to `inputs`,
  ∧ toWorld? d rent oldState = some oldWorld               -- the state before it to `oldWorld`,
  ∧ toWorld? d rent newState = some newWorld               -- and the state after it to `newWorld`

section
variable {G1 G2 GT : Type} [AddCommGroup G1] [Module Spec.F G1] [Inhabited G2]
  [CommGroup GT] [Spec.PoseidonHashes] [Spec.Sha]

/-! ## The security goals hold for the code

Every theorem below assumes the following about the deployment `d`, as the connection theorems
do (they are its first arguments). Its own inputs and hypotheses follow, in the order of the
connection theorem it is proved from. -/

variable {d : CodeModel.Deployment}                        -- [input] the deployed program
  {rent : Nat → U64}                                       -- [input] the spec's rent
  (notSystem : ProgramNotSystem d)                         -- [assumption] the program is not the System Program
  (C : CodeModel.AltBn128Contracts d.crypto.altBn128 G1 G2 GT)
                                                           -- [assumption] the syscall contracts
  (laws : PairingLaws C.e)                                 -- [assumption] the pairing laws
  (hashes : HashesAgree d)                                 -- [assumption] the hashes are the spec's

/-! ### G1 and G5: goals about histories

Each theorem below says: the code run maps to a spec run (`IsSpecRunOf`), and the spec's goal
holds of that spec run, or an address collision occurs. Like the spec's goals, those about spends
hold for any witnesses of the run's proofs.

The hypotheses are those of `run_sound`, plus one premise: the program is initialized at the end
of the code run (`hi`). The spec's goals have the same premise: they are about runs from an
initialized pool. -/

section
variable {s₀ sₙ : CodeModel.State}                         -- [input] genesis and the chain state reached
  {steps : List RunStep}                                   -- [input] the steps to `sₙ`
  (hyps : RunSoundHypotheses d rent C s₀ steps sₙ)         -- the hypotheses of `run_sound`
include notSystem C laws hashes hyps

/-! #### G1. Balance -/

/-- **G1a for the code**: every spend in the code run is of a real note
    (`SpendsAreGenuine`). -/
theorem spends_are_genuine_code
    (hi : Initialized d sₙ) :                              -- [premise] the program is initialized
    withSyscallSpec C in
    (∃ (params : Spec.InitParams) (specRun : SpecRun C params),
      specRun.IsSpecRunOf d rent steps ∧
      ∀ wit, specRun.WitnessesFor wit → Spec.Goals.SpendsAreGenuine specRun wit)
      ∨ AddressCollision d (proofsIn steps) :=
  withSyscallSpec C in
  (specRun_of_run_sound C (run_sound notSystem C laws hashes hyps) hi).imp_left
    fun ⟨params, r, h⟩ => ⟨params, r, h, Spec.Goals.spends_are_genuine params r⟩

/-- **G1b for the code**: no note is spent twice in the code run (`NoDoubleSpend`). -/
theorem no_double_spend_code
    (hi : Initialized d sₙ) :                              -- [premise] the program is initialized
    withSyscallSpec C in
    (∃ (params : Spec.InitParams) (specRun : SpecRun C params),
      specRun.IsSpecRunOf d rent steps ∧
      ∀ wit, specRun.WitnessesFor wit → Spec.Goals.NoDoubleSpend specRun wit)
      ∨ AddressCollision d (proofsIn steps) :=
  withSyscallSpec C in
  (specRun_of_run_sound C (run_sound notSystem C laws hashes hyps) hi).imp_left
    fun ⟨params, r, h⟩ => ⟨params, r, h, Spec.Goals.no_double_spend params r⟩

/-- **G1c for the code**: right after the code run's last `transact` instruction, the pool's SOL
    exactly backs the unspent notes, counting donations (`PoolBacksNotes`). -/
theorem balance_code
    (hi : Initialized d sₙ) :                              -- [premise] the program is initialized
    withSyscallSpec C in
    (∃ (params : Spec.InitParams) (specRun : SpecRun C params),
      specRun.IsSpecRunOf d rent steps ∧
      ∀ wit, specRun.WitnessesFor wit → Spec.Goals.PoolBacksNotes params specRun wit)
      ∨ AddressCollision d (proofsIn steps) :=
  withSyscallSpec C in
  (specRun_of_run_sound C (run_sound notSystem C laws hashes hyps) hi).imp_left
    fun ⟨params, r, h⟩ => ⟨params, r, h, Spec.Goals.balance params r⟩

/-- **G1d for the code**: every spend in the code run uses the owner's secret key
    (`OnlyOwnerSpends`). -/
theorem honest_note_spent_only_with_owner_key_code
    (hi : Initialized d sₙ) :                              -- [premise] the program is initialized
    withSyscallSpec C in
    (∃ (params : Spec.InitParams) (specRun : SpecRun C params),
      specRun.IsSpecRunOf d rent steps ∧
      ∀ wit, specRun.WitnessesFor wit → Spec.Goals.OnlyOwnerSpends specRun wit)
      ∨ AddressCollision d (proofsIn steps) :=
  withSyscallSpec C in
  (specRun_of_run_sound C (run_sound notSystem C laws hashes hyps) hi).imp_left
    fun ⟨params, r, h⟩ =>
      ⟨params, r, h, Spec.Goals.honest_note_spent_only_with_owner_key params r⟩

/-! #### G5. Admin control -/

/-- **G5a for the code**: the config changes only by the code run's admin changes, each signed by
    the initializer (`OnlyAuthoritiesChangeConfig`). The initializer is the deployment's admin
    key, when it has one (`toDeploymentData`). -/
theorem only_authorities_change_config_code
    (hi : Initialized d sₙ) :                              -- [premise] the program is initialized
    withSyscallSpec C in
    (∃ (params : Spec.InitParams) (specRun : SpecRun C params),
      specRun.IsSpecRunOf d rent steps ∧
      Spec.Goals.OnlyAuthoritiesChangeConfig params specRun)
      ∨ AddressCollision d (proofsIn steps) :=
  withSyscallSpec C in
  (specRun_of_run_sound C (run_sound notSystem C laws hashes hyps) hi).imp_left
    fun ⟨params, r, h⟩ => ⟨params, r, h, Spec.Goals.only_authorities_change_config params r⟩

/-- **G5b for the code**: the authorities never change, and the fee rates and fee error margin
    stay at most 100% (`AdminPowersLimited`). -/
theorem admin_powers_limited_code
    (hi : Initialized d sₙ) :                              -- [premise] the program is initialized
    withSyscallSpec C in
    (∃ (params : Spec.InitParams) (specRun : SpecRun C params),
      specRun.IsSpecRunOf d rent steps ∧
      Spec.Goals.AdminPowersLimited params specRun)
      ∨ AddressCollision d (proofsIn steps) :=
  withSyscallSpec C in
  (specRun_of_run_sound C (run_sound notSystem C laws hashes hyps) hi).imp_left
    fun ⟨params, r, h⟩ => ⟨params, r, h, Spec.Goals.admin_powers_limited params r⟩

end

/-! ### G2 and G4: goals about one transaction

Each theorem below is about a `transact` instruction `tx` that `step` accepts in the chain state
`oldState`, ending in `newState`. It says: `tx`, `oldState` and `newState` map into the spec
(`MapsToSpec`), under the names the spec's goal gives them, and the spec's goal holds of them,
or an address collision occurs.

The hypotheses are those of `transact_sound`, plus one premise: `step` accepted the instruction
(`hstep`). The spec's goals have the same premise: they are about accepted transactions. -/

section
variable {tx : TransactTx}                                 -- [input] the `transact` instruction as sent
  {sysvarRent : Option (Nat → U64)}                        -- [input] the `Rent` sysvar the runtime gives it
  {oldState : CodeModel.State}                             -- [input] the chain state before the instruction
  (hyps : TransactSoundHypotheses d rent C tx sysvarRent oldState)
                                                           -- the hypotheses of `transact_sound`
include notSystem C laws hashes hyps

/-! #### G2. Non-malleability

G2b (`shared_nullifier_requires_owner_key`) has no code version: it is about circuit witnesses
only. -/

/-- **G2a for the code**: if the attacker's `transact` instruction `tx` is accepted and has the
    public inputs of a well-formed honest spec transaction `T`, the two pay out the same
    (`SamePayout`). -/
theorem same_public_inputs_same_external_data_code
    (T : Spec.TxInputs)                                    -- [premise] an honest spec transaction, seen
                                                           --   but not yet accepted
    (hT : Spec.Goals.ExtDataWellFormed T)                  -- [premise] ...well formed
    {newState : CodeModel.State}                           -- [attacker] the attacker's instruction is `tx`;
                                                           --   `newState` is the chain state after it
    {events : List CodeModel.CommitmentData}               -- [attacker] ...and the events it emits
    (hstep : CodeModel.Run d oldState [.program (tx.env sysvarRent) tx.instruction events]
      newState) :                                          -- [premise] if `step` accepted it in `oldState`
    withSyscallSpec C in
    -- Then `tx`, `oldState` and `newState` map into the spec, as the attacker's transaction `T'`
    -- and the pool before and after it,
    (∃ (T' : Spec.TxInputs) (oldWorld' newWorld' : Spec.World),
      MapsToSpec d rent tx oldState newState T' oldWorld' newWorld'
      -- and if `T'` has the honest one's public inputs, the same payout must happen (the only
      -- thing to change is the signer),
      ∧ (T.pubInputs = T'.pubInputs → Spec.Goals.SamePayout T T'))
    -- or an address collision occurred.
    ∨ AddressCollision d {tx.args.proof} :=
  withSyscallSpec C in
  ((transact_sound notSystem C laws hashes hyps).imp_left (TransactSound.mapped · hstep)).imp_left
    fun ⟨T', w, w', hm, htx⟩ => ⟨T', w, w', hm, fun hSame =>
      Spec.Goals.same_public_inputs_same_external_data T hT T' w w' hSame htx⟩

/-! #### G4. Correct public payouts -/

/-- **G4a for the code**: in every `transact` instruction `tx` that `step` accepts, only accounts
    that signed pay, and at most what they agreed to (`OnlySignersPay`). -/
theorem only_signers_pay_code
    {newState : CodeModel.State}                           -- [attacker] any instruction `tx`, and the chain
                                                           --   state after it
    {events : List CodeModel.CommitmentData}               -- [attacker] ...and the events it emits
    (hstep : CodeModel.Run d oldState [.program (tx.env sysvarRent) tx.instruction events]
      newState) :                                          -- [premise] if `step` accepted it in `oldState`
    withSyscallSpec C in
    -- Then `tx`, `oldState` and `newState` map into the spec, as the transaction `inputs` and the
    -- pool before and after it,
    (∃ (inputs : Spec.TxInputs) (oldWorld newWorld : Spec.World),
      MapsToSpec d rent tx oldState newState inputs oldWorld newWorld
      -- and only accounts that signed pay, and at most what they agreed to,
      ∧ Spec.Goals.OnlySignersPay inputs oldWorld newWorld)
    -- or an address collision occurred.
    ∨ AddressCollision d {tx.args.proof} :=
  withSyscallSpec C in
  ((transact_sound notSystem C laws hashes hyps).imp_left (TransactSound.mapped · hstep)).imp_left
    fun ⟨inputs, w, w', hm, htx⟩ =>
      ⟨inputs, w, w', hm, Spec.Goals.only_signers_pay w w' inputs htx⟩

/-- **G4b for the code**: in every `transact` instruction `tx` that `step` accepts, every account
    changes by exactly what it should receive minus what it should pay (`ExactPayouts`). -/
theorem exact_payouts_code
    {newState : CodeModel.State}                           -- [attacker] any instruction `tx`, and the chain
                                                           --   state after it
    {events : List CodeModel.CommitmentData}               -- [attacker] ...and the events it emits
    (hstep : CodeModel.Run d oldState [.program (tx.env sysvarRent) tx.instruction events]
      newState) :                                          -- [premise] if `step` accepted it in `oldState`
    withSyscallSpec C in
    -- Then `tx`, `oldState` and `newState` map into the spec, as the transaction `inputs` and the
    -- pool before and after it,
    (∃ (inputs : Spec.TxInputs) (oldWorld newWorld : Spec.World),
      MapsToSpec d rent tx oldState newState inputs oldWorld newWorld
      -- and every account changes by exactly what it should receive minus what it should pay,
      ∧ Spec.Goals.ExactPayouts inputs oldWorld newWorld)
    -- or an address collision occurred.
    ∨ AddressCollision d {tx.args.proof} :=
  withSyscallSpec C in
  ((transact_sound notSystem C laws hashes hyps).imp_left (TransactSound.mapped · hstep)).imp_left
    fun ⟨inputs, w, w', hm, htx⟩ =>
      ⟨inputs, w, w', hm, Spec.Goals.exact_payouts w w' inputs htx⟩

end

/-! ### G3. Liveness: G3a and G3b

Each theorem below is about a code run `steps` from genesis to the chain state `oldState`, and an
honest owner's `transact` instruction `tx` sent in `oldState`. It says: the code run maps to a
spec run (`IsSpecRunOf`), and if nothing happened after its last `transact` instruction, the
spec's goal holds with `step`'s acceptance of `tx` (`Accepts`) where the spec has its own
(`CanBeAccepted`); or an address collision occurs.

The hypotheses are those of `run_sound`, to map the code run to a spec run, and those of
`transact_complete_except_L1_A0` for `tx`, to turn the spec's acceptance into `step`'s, with its
exclusions of findings L1 and A0. -/

section
variable {s₀ oldState : CodeModel.State}                  -- [attacker] genesis and the chain state reached
  {steps : List RunStep}                                   -- [attacker] any code run to `oldState`
  (runHyps : RunSoundHypotheses d rent C s₀ steps oldState) -- the hypotheses of `run_sound`, to map
                                                           --   the code run to a spec run

section
include notSystem C laws hashes runHyps

/-- **G3a for the code**: after any code run, `step` accepts an honest owner's `transact`
    instruction that no limit blocks, or a hash break or an address collision occurs. -/
theorem honest_spend_is_accepted_code
    (tx : TransactTx)                                      -- [owner] the honest owner's `transact` instruction
    {sysvarRent : Option (Nat → U64)}                      -- [input] the `Rent` sysvar the runtime gives it
    (hyps : TransactCompleteHypotheses d rent C tx sysvarRent oldState)
                                                           -- the hypotheses of `transact_complete_except_L1_A0`
    (notL1 : tx.args.extAmount.val ≠ 0)                    -- [finding L1] excluded
    (notA0 : tx.args.proof.proof_a.val ≠ List.replicate 64 0#u8) : -- [finding A0] excluded
    withSyscallSpec C in
    -- The code run maps to a spec run,
    (∃ (params : Spec.InitParams) (specRun : SpecRun C params),
      specRun.IsSpecRunOf d rent steps
      -- and if nothing happened after its last `transact` instruction,
      ∧ (toWorld? d rent oldState = some specRun.final →
        -- then, for the witnesses of its proofs (T1) and the owner's spend, as in the spec's G3a,
        ∀ (wit : ℕ → Spec.Witness), specRun.WitnessesFor wit →
        ∀ (inputs : Spec.TxInputs), toInputs? tx = some inputs →
        ∀ (witness : Spec.Witness) (k : ℕ),
          Spec.HonestSpend specRun wit inputs witness k →
          Spec.LimitsNotHit specRun.final inputs →
          -- `step` accepts `tx`, or a hash break or an address collision occurs.
          Accepts d oldState (tx.env sysvarRent) tx.instruction
            ∨ Spec.SpendBlockedByBreak specRun wit inputs witness k
            ∨ AddressCollision d {tx.args.proof}))
    -- or an address collision occurred in the code run.
    ∨ AddressCollision d (proofsIn steps) :=
  withSyscallSpec C in
  (specRun_of_run_sound C (run_sound notSystem C laws hashes runHyps) hyps.initialized).imp_left
    fun ⟨params, r, h⟩ => ⟨params, r, h, fun hFinal wit hwit inputs hInputs witness k hH hL =>
      (Spec.Goals.honest_spend_is_accepted params r wit hwit inputs witness k hH hL).elim
        (fun hacc => (transact_complete_except_L1_A0 notSystem C laws hashes hyps notL1 notA0
          (specAllows_of_canBeAccepted C hInputs hFinal hacc)).imp TransactComplete.accepts Or.inr)
        (fun hb => Or.inr (Or.inl hb))⟩

end

/-- `WayIsAcceptedCode d C oldState specRun wit spentAmt payout fee tx sysvarRent inputs
    witness k`: the spec's `WayIsAccepted`, over the code, for the owner's `transact`
    instruction `tx`, its spec transaction `inputs`, its secrets `witness` and the tree state `k`
    it uses. In the chain state `oldState`, after the spec run `specRun`, if the spend is honest,
    spends `spentAmt` and uses this split, `step` accepts `tx`, unless an old root, a full tree,
    an overflow or a hash break blocks it. -/
def WayIsAcceptedCode (d : CodeModel.Deployment)
    (C : CodeModel.AltBn128Contracts d.crypto.altBn128 G1 G2 GT) (oldState : CodeModel.State)
    {params : Spec.InitParams} (specRun : SpecRun C params) (wit : ℕ → Spec.Witness)
    (spentAmt payout fee : ℕ) (tx : TransactTx) (sysvarRent : Option (Nat → U64))
    (inputs : Spec.TxInputs) (witness : Spec.Witness) (k : ℕ) : Prop :=
  withSyscallSpec C in
  ∀ (_hHonest : Spec.HonestSpend specRun wit inputs witness k) -- [owner] everything the owner controls
    (_hSpent : witness.inAmt 0 + witness.inAmt 1 = (spentAmt : Spec.F)) -- [premise] it spends `spentAmt`
    (_hPayout : inputs.extAmt = -(payout : ℤ))             -- [owner] it pays `payout` to the recipient
    (_hFee : inputs.f = fee)                               -- [owner] and `fee` to the fee recipient
    (_hRoot : inputs.R ∈ Set.range specRun.final.state.tree.history) -- [limit] the root is in the history
    (_hTree : Spec.treeHasRoom specRun.final.state.tree)   -- [limit] the tree is not full
    (_hFit : Spec.balancesFit inputs specRun.final),       -- [limit] no credited balance overflows
  -- `step` accepts `tx`, or a hash break blocks the spend.
  Accepts d oldState (tx.env sysvarRent) tx.instruction
    ∨ Spec.SpendBlockedByBreak specRun wit inputs witness k

section
include notSystem C laws hashes runHyps

/-- **G3b for the code**: after any code run, with any admin changes, a way to withdraw notes
    worth `spentAmt` lamports exists, at least half of `spentAmt` reaches the recipient, and
    `step` accepts an honest owner's `transact` instruction using that way, unless another limit
    or a hash break blocks it. Finding L1 cannot arise: a withdrawal's amount is not zero. Admins
    can still pause withdrawals by means other than the config, e.g. a program upgrade. -/
theorem config_changes_cannot_lock_withdrawals_code
    (hi : Initialized d oldState) :                        -- [premise] the program is initialized
    withSyscallSpec C in
    -- The code run maps to a spec run,
    (∃ (params : Spec.InitParams) (specRun : SpecRun C params),
      specRun.IsSpecRunOf d rent steps
      -- and if nothing happened after its last `transact` instruction,
      ∧ (toWorld? d rent oldState = some specRun.final →
        -- then, for the witnesses of its proofs (T1) and any total `spentAmt` of at least 2,
        ∀ (wit : ℕ → Spec.Witness), specRun.WitnessesFor wit →
        ∀ (spentAmt : ℕ), 2 ≤ spentAmt →
        -- a way to withdraw exists under the config the code run left,
        ∃ payout fee : ℕ,
          Spec.Goals.WithdrawalWay specRun.final.state.config spentAmt payout fee
          -- the recipient gets at least half of the total,
          ∧ spentAmt / 2 ≤ payout
          -- and `step` accepts every honest owner's instruction that uses this way.
          ∧ ∀ (tx : TransactTx)                            -- [owner] the honest owner's `transact` instruction
              (sysvarRent : Option (Nat → U64))            -- [input] the `Rent` sysvar the runtime gives it
              (inputs : Spec.TxInputs) (witness : Spec.Witness) (k : ℕ)
                                                           -- [owner] its spec transaction, its secrets,
                                                           --   the tree state it uses
              (_hInputs : toInputs? tx = some inputs)      -- [owner] `tx`'s spec transaction is `inputs`:
                                                           --   `tx`, mapped
              (_hyps : TransactCompleteHypotheses d rent C tx sysvarRent oldState)
                                                           -- the hypotheses of `transact_complete_except_L1_A0`
              (_notA0 : tx.args.proof.proof_a.val ≠ List.replicate 64 0#u8), -- [finding A0] excluded
                                                           --   (finding L1 cannot arise: `payout > 0`, so
                                                           --   the external amount is not zero)
            -- `step` accepts `tx` or a hash break blocks it (the spec's `WayIsAccepted`, over the
            -- code),
            WayIsAcceptedCode d C oldState specRun wit spentAmt payout fee tx sysvarRent inputs
              witness k
            -- or an address collision occurs.
            ∨ AddressCollision d {tx.args.proof}))
    -- or an address collision occurred in the code run.
    ∨ AddressCollision d (proofsIn steps) :=
  withSyscallSpec C in
  (specRun_of_run_sound C (run_sound notSystem C laws hashes runHyps) hi).imp_left
    fun ⟨params, r, h⟩ => ⟨params, r, h, fun hFinal wit hwit spentAmt hSpentAmt =>
      let ⟨payout, fee, hway, hhalf, hacc⟩ :=
        Spec.Goals.config_changes_cannot_lock_withdrawals params r wit hwit spentAmt hSpentAmt
      ⟨payout, fee, hway, hhalf,
        fun tx _ inputs witness k hInputs hyps notA0 =>
          (Classical.em (AddressCollision d {tx.args.proof})).elim Or.inr fun hnc =>
            Or.inl fun hH hV hA hF hW hR hB =>
              (hacc inputs witness k hH hV hA hF hW hR hB).imp
                (fun hc => ((transact_complete_except_L1_A0 notSystem C laws hashes hyps
                  (extAmount_ne_zero_of_payout hInputs hway.1 hA) notA0
                  (specAllows_of_canBeAccepted C hInputs hFinal hc)).resolve_right hnc).accepts)
                id⟩⟩

end

end

end

end Connection
