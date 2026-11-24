import Connection.Mapping
open Aeneas Aeneas.Std

/-! # Connection vocabulary: the definitions the connection's statements use

REVIEW SURFACE. Everything the statements use that is not a map (`Mapping.lean`): what a code
run is, facts about the chain, and the conclusions the connection theorems claim. -/

namespace Connection

/-! ## Code runs and the chain -/

/-- One event of a code run: `EventStep d before event after` holds when `event` can take the
    chain from state `before` to state `after`, as the Code Model's `Run` requires. -/
def EventStep (d : CodeModel.Deployment) (before : CodeModel.State) :
    CodeModel.Event → CodeModel.State → Prop
    -- A call to the Privacy Cash program (`Run.program`): holds when `step` would accept it in
    -- `before` with result `after` and logged events `emitted`, and when the rent is positive.
  | .program txEnv ix emitted, after =>
      CodeModel.step d before txEnv ix = .ok (after, emitted) ∧ txEnv.RentPositive
    -- Anything outside of the program that happens (`Run.env`): holds when `EnvStep`
    -- allows `after` to follow `before`.
  | .env, after => CodeModel.EnvStep d.programId before after

/-- `CodeRun d s₀ steps sₙ`: the steps `steps` form a code run from `s₀` to `sₙ`: the Code
    Model's `Run` over their events, with the chain states before and after each event recorded.

    The two constructors give the cases in which this holds:
    - `nil`: the empty list is a code run from any state to itself;
    - `cons`: `⟨s₀, event, s₁⟩ :: steps` is a code run from `s₀` to `sₙ` if `event` can take
      the chain from `s₀` to `s₁` (`EventStep`) and `steps` is a code run from `s₁` to `sₙ`.

    `codeRun_iff_run` proves that `CodeRun` and `Run` have the same code runs. -/
inductive CodeRun (d : CodeModel.Deployment) :
    CodeModel.State → List RunStep → CodeModel.State → Prop where
  | nil (s₀ : CodeModel.State) : CodeRun d s₀ [] s₀
  | cons {s₀ s₁ sₙ : CodeModel.State} {event : CodeModel.Event} {steps : List RunStep} :
      -- `s₁` is the state recorded after the first step; the code run over `steps` starts there.
      EventStep d s₀ event s₁ →
      CodeRun d s₁ steps sₙ →
        CodeRun d s₀ (⟨s₀, event, s₁⟩ :: steps) sₙ

/-- `proofsIn steps`: the proofs of the `transact` instructions the code run `steps` accepted. -/
def proofsIn (steps : List RunStep) : Set CodeModel.Proof :=
  {proof | ∃ step ∈ steps, ∃ t, step.asTransact? = some t ∧ t.tx.args.proof = proof}

/-- `Initialized d s`: `initialize` has run: the program holds its tree, pool and config at
    their canonical addresses. -/
def Initialized (d : CodeModel.Deployment) (s : CodeModel.State) : Prop :=
  (∃ t, CodeModel.HoldsTree d.programId s d.treeAddress t) ∧
    (∃ p, CodeModel.HoldsTreeToken d.programId s d.poolAddress p) ∧
    (∃ c, CodeModel.HoldsGlobalConfig d.programId s d.configAddress c)

/-- `NoProgramAccounts d s`: at no address does the program hold a tree, pool, config or
    nullifier account in `s`. -/
def NoProgramAccounts (d : CodeModel.Deployment) (s : CodeModel.State) : Prop :=
  (∀ k t, ¬ CodeModel.HoldsTree d.programId s k t) ∧
    (∀ k p, ¬ CodeModel.HoldsTreeToken d.programId s k p) ∧
    (∀ k c, ¬ CodeModel.HoldsGlobalConfig d.programId s k c) ∧
    ∀ k, ¬ d.IsNullifierAccount s k

/-- `Accepts d s txEnv ix`: `step` runs instruction `ix` in the Solana transaction's environment
    `txEnv` on the chain state `s` without error. -/
def Accepts (d : CodeModel.Deployment) (s : CodeModel.State) (txEnv : CodeModel.TxEnv)
    (ix : CodeModel.Instruction) : Prop :=
  ∃ s' emitted, CodeModel.step d s txEnv ix = .ok (s', emitted)

/-! ## The spec's rule for one step

What the spec allows of one step of a code run, mapped (`MappedStep`): `initialize` starts the
spec run (`Starts`), and every later step is allowed (`Allowed`). -/

section
variable [Spec.PoseidonHashes] [Spec.Sha] [Spec.Groups] [AddCommGroup Spec.G1]
  [Module Spec.F Spec.G1] [CommGroup Spec.GT] [Spec.Pairing] [Spec.Deployment]

/-- `AllowedChange w adminChanges w'`: world `w'` follows world `w` by a change the spec allows
    between spec transactions, with the admin changes `adminChanges`: `w'` is `w` with new
    balances and config (`withUpdatedValues`), and these are allowed (`Allowed`) according to the
    Spec. -/
def AllowedChange (w : Spec.World) (adminChanges : List Spec.AdminChange) (w' : Spec.World) :
    Prop :=
  let b : Spec.UpdatedValuesBetweenTransacts := ⟨w'.balances, w'.state.config, adminChanges⟩
  b.Allowed w ∧ w' = w.withUpdatedValues b

/-- `st.Allowed`: the spec allows the mapped step `st` within a spec run, after its start:
    - a spec transaction: the spec's `transact` between the worlds right before and right after
      it;
    - an admin change or an outside action: an allowed change (`AllowedChange`) with exactly
      that admin change, or none;
    - `initialize`: never (`initialize` only starts a spec run, `Starts`). -/
def MappedStep.Allowed : MappedStep → Prop
  | ⟨w, .tx inputs, w'⟩ => Spec.transact inputs w w'
  | ⟨w, .admin change, w'⟩ => AllowedChange w [change] w'
  | ⟨w, .outside, w'⟩ => AllowedChange w [] w'
  | ⟨_, .initialize .., _⟩ => False

/-- `st.Starts params`: the mapped step `st` starts a spec run from `initWorld params`, and fixes
    the fields of `params` that come from it:
    - `kind`: `st` is `initialize`, by `params.initializer`, signed by `params.signers`;
    - `balances`: `params.balances` are the balances right after `st`, except at the three
      accounts `initialize` creates, where `initWorld` sets the rent and never reads them;
    - `start`: the world right after `st` is `initWorld params` up to an allowed change with no
      admin changes (`[]`; balances may still change). So the tree is empty, there are no
      nullifier accounts, the config is `params.cfg`, and the three new accounts hold at least
      their rent.
    The other fields of `params` are the deployment's (`InitializeStarts.deployment`). -/
structure MappedStep.Starts (st : MappedStep) (params : Spec.InitParams) : Prop where
  /-- `initialize`, by `params.initializer`, signed by `params.signers`. -/
  kind : st.kind = .initialize params.initializer params.signers
  /-- Every balance right after it, except at the three accounts `initialize` creates. -/
  balances : ∀ x, x ≠ params.pool → x ≠ params.treeAccount → x ≠ params.configAccount →
    params.balances x = st.after.balances x
  /-- The world right after it follows `initWorld params` by an allowed change, with no admin
      changes. -/
  start : AllowedChange (Spec.initWorld params) [] st.after

/-! ## One `transact` instruction: the claims of 1a and 2a

`transact_sound` (1a) and `transact_complete_except_L1_A0` (2a) claim these of one `transact`
instruction. `run_sound` (1b) and `run_complete_except_L1_A0` (2b) claim them of every
`transact` instruction of a code run, written out with the chain state right after it, which the
code run records as `step`'s result. -/

/-- `TransactSound d rent tx sysvarRent oldState`: 1a's claim for the `transact` instruction `tx`
    in the chain state `oldState`, with the `Rent` sysvar `sysvarRent`. It runs `step`:
    - if `step` accepts, with new chain state `newState`, the spec's `transact` holds for
      `toInputs tx` from `toWorld oldState` to `toWorld newState`;
    - if `step` rejects, nothing is claimed: that is completeness (2a), which fails only for
      findings L1 and A0.
    `newState` is not an argument: it is what `step` returns. -/
def TransactSound (d : CodeModel.Deployment) (rent : Nat → U64) (tx : TransactTx)
    (sysvarRent : Option (Nat → U64)) (oldState : CodeModel.State) : Prop :=
  match CodeModel.step d oldState (tx.env sysvarRent) tx.instruction with
  | .ok (newState, _logs) =>                              -- `step` accepts, with new state `newState`:
      Spec.transact (toInputs tx)                         --   the spec's `transact` holds
        (toWorld d rent oldState) (toWorld d rent newState)
  | .error _ => True                                      -- `step` rejects: no claim

/-- `TransactComplete d rent tx sysvarRent oldState`: 2a's claim for the `transact` instruction
    `tx`, given the `Rent` sysvar `sysvarRent`, in the chain state `oldState`: `step` accepts it,
    and the world right after it, mapped, is the spec's world after it (`transactEffects`). -/
def TransactComplete (d : CodeModel.Deployment) (rent : Nat → U64) (tx : TransactTx)
    (sysvarRent : Option (Nat → U64)) (oldState : CodeModel.State) : Prop :=
  match CodeModel.step d oldState (tx.env sysvarRent) tx.instruction with
  | .ok (newState, _logs) =>                              -- `step` accepts, with new state `newState`,
      toWorld d rent newState                             --   which maps to the spec's world after `tx`
        = Spec.transactEffects (toInputs tx) (toWorld d rent oldState)
  | .error _ => False                                     -- `step` rejects: never

/-! ## A code run, step by step

What `run_sound` claims of a code run: either it never initialized the program
(`NotInitialized`), or its `initialize` instruction starts the spec run (`InitializeStarts`). -/

/-- `NotInitialized d steps sₙ`: the code run `steps`, ending in the chain state `sₙ`, never
    initialized the program: every step is an outside action, and the program holds no accounts
    in `sₙ`. -/
structure NotInitialized (d : CodeModel.Deployment) (steps : List RunStep)
    (sₙ : CodeModel.State) : Prop where
  /-- Every step is an outside action. -/
  onlyOutside : ∀ step ∈ steps, step.event = .env
  /-- The program holds no accounts in `sₙ`. -/
  noAccounts : NoProgramAccounts d sₙ

/-- `InitializeStarts d rent init params`: the `initialize` instruction `init` starts a spec run
    from `initWorld params`, with this deployment's parameters. -/
structure InitializeStarts (d : CodeModel.Deployment) (rent : Nat → U64) (init : RunStep)
    (params : Spec.InitParams) : Prop where
  /-- `params` are this deployment's. -/
  deployment : params.deploymentData = toDeploymentData d rent
  /-- `init` starts the spec run from `initWorld params`. -/
  starts : (toMappedStep d rent init).Starts params

/-- `specRun.IsSpecRunOf d rent steps`: `specRun` is the code run `steps`, mapped, as `run_sound`
    states it (the split at `initialize`, `InitializeStarts`, and the three map equations). Used by
    the `_code` goals and non-vacuity. -/
def _root_.Spec.Run.IsSpecRunOf {params : Spec.InitParams}
    (specRun : Spec.Run (Spec.initWorld params)) (d : CodeModel.Deployment) (rent : Nat → U64)
    (steps : List RunStep) : Prop :=
  ∃ (preInit : List RunStep) (init : RunStep) (run : List RunStep),
    steps = preInit ++ init :: run
    ∧ (∀ step ∈ preInit, step.event = .env)
    ∧ InitializeStarts d rent init params
    ∧ let split := splitAtTransacts run
      specRun.txs = split.specTxs
      ∧ specRun.ws = split.specWorlds d rent params
      ∧ specRun.updatedValues = split.specUpdatedValues d rent params

end

/-! ## What the spec allows of a `transact` instruction

The premise of completeness (`transact_complete_except_L1_A0`). -/

section
variable {G1 G2 GT : Type} [AddCommGroup G1] [Module Spec.F G1] [Inhabited G2] [CommGroup GT]

/-- `SpecAllows C rent s tx`: every precondition of the spec's `transact` holds for `tx`'s
    inputs (`toInputs tx`) in the world `toWorld d rent s`, with the spec instantiated by the
    syscalls and the program's key. -/
def SpecAllows {d : CodeModel.Deployment}
    (C : CodeModel.AltBn128Contracts d.crypto.altBn128 G1 G2 GT) [Spec.PoseidonHashes] [Spec.Sha]
    (rent : Nat → U64) (s : CodeModel.State)
    (tx : TransactTx) : Prop :=
  withSyscallSpec C in
  Spec.transactPreconditions (toInputs tx) (toWorld d rent s)

end

end Connection
