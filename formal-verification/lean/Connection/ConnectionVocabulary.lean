import Connection.Mapping
open Aeneas Aeneas.Std

/-! # Connection vocabulary: the definitions the connection's statements use

REVIEW SURFACE. This file defines code runs, facts about the chain, and the claims and premises
the connection theorems state in terms of the spec. -/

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
spec run (`InitializeStarts`), and every later step other than a spec transaction is allowed
between spec transactions (`AllowedBetweenTransacts`). -/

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

/-- `st.AllowedBetweenTransacts`: the spec allows the mapped step `st` between two spec
    transactions, or after the last one:
    - an admin change or an outside action: an allowed change (`AllowedChange`) with exactly
      that admin change, or none;
    - `initialize`: never, as the spec run has already started (`InitializeStarts`);
    - a spec transaction: never, as it is not a step between spec transactions. -/
def MappedStep.AllowedBetweenTransacts : MappedStep → Prop
  | ⟨w, .admin change, w'⟩ => AllowedChange w [change] w'
  | ⟨w, .outside, w'⟩ => AllowedChange w [] w'
  | ⟨_, .initialize .., _⟩ => False
  | ⟨_, .tx _, _⟩ => False

/-! ## One `transact` instruction: the code's result compared with the spec

Both definitions run the Code Model's `step` on a `transact` instruction and compare the result
with the spec. They differ in what they require:
- `TransactSound`: if codemodel's `step` accepts, the spec's `transact` holds (its preconditions and its
  effects); if `step` rejects, nothing is required.
- `TransactComplete`: codemodel's `step` accepts, with the spec's effects (`transactEffects`). The spec's
  preconditions are not part of it: completeness assumes them (`SpecAllows`).
`transact_sound` and `transact_complete_except_L1_A0` claim them. -/

/-- `TransactSound d rent tx sysvarRent oldState`: if the Code Model's `step` accepts `tx` in
    `oldState`, the spec's `transact` holds for it, mapped. -/
def TransactSound (d : CodeModel.Deployment) (rent : Nat → U64) (tx : TransactTx)
    (sysvarRent : Option (Nat → U64)) (oldState : CodeModel.State) : Prop :=
  -- Run the Code Model's `step` on `tx` in `oldState`.
  match CodeModel.step d oldState (tx.env sysvarRent) tx.instruction with
  -- If it accepts, with new chain state `newState`: the spec's `transact` holds for `tx`,
  -- mapped, from `oldState` to `newState`, mapped.
  | .ok (newState, _logs) =>
      Spec.transact (toInputs tx) (toWorld d rent oldState) (toWorld d rent newState)
  -- If it rejects: nothing is required.
  | .error _ => True

/-- `TransactComplete d rent tx sysvarRent oldState`: the Code Model's `step` accepts `tx` in
    `oldState`, and its new chain state, mapped, is the spec's world after it
    (`transactEffects`). -/
def TransactComplete (d : CodeModel.Deployment) (rent : Nat → U64) (tx : TransactTx)
    (sysvarRent : Option (Nat → U64)) (oldState : CodeModel.State) : Prop :=
  -- Run the Code Model's `step` on `tx` in `oldState`.
  match CodeModel.step d oldState (tx.env sysvarRent) tx.instruction with
  -- If it accepts, with new chain state `newState`: `newState`, mapped, is the spec's world after
  -- `tx`, mapped, from `oldState`, mapped.
  | .ok (newState, _logs) =>
      toWorld d rent newState = Spec.transactEffects (toInputs tx) (toWorld d rent oldState)
  -- If it rejects: this never holds, as `step` must accept.
  | .error _ => False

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
    from `initWorld params`, mapped (`toMappedStep`). -/
structure InitializeStarts (d : CodeModel.Deployment) (rent : Nat → U64) (init : RunStep)
    (params : Spec.InitParams) : Prop where
  /-- `params` are this deployment's. -/
  deployment : params.deploymentData = toDeploymentData d rent
  /-- `init` is `initialize`, by `params.initializer`, signed by `params.signers`. -/
  kind : (toMappedStep d rent init).kind = .initialize params.initializer params.signers
  /-- `params.balances` match the balances right after `init`, except at the three accounts
      `initialize` creates (the pool, the tree's account and the config's account).
      `initWorld` sets these three balances to their rents and ignores `params.balances` there;
      `start` checks them instead. -/
  balances : ∀ x, x ≠ params.pool → x ≠ params.treeAccount → x ≠ params.configAccount →
    params.balances x = (toMappedStep d rent init).after.balances x
  /-- The world right after `init` is `initWorld params`, up to a change of balances that an
      outside action could make (`AllowedChange`, with no admin changes). SOL may already sit
      at the three addresses `initialize` creates: `initWorld` gives each exactly its rent,
      while the code keeps what was already there. -/
  start : AllowedChange (Spec.initWorld params) [] (toMappedStep d rent init).after

/-- `specRun.IsSpecRunOf d rent steps`: `specRun` is the code run `steps`, mapped: parts (1),
    (2) and (3)(i) of `run_sound`'s spec-run case. It names the spec run that the `_code` goals
    and the non-vacuity statements talk about. -/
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
