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
  {proof | ∃ step ∈ steps, ∃ txEnv a ext fee out1 out2 em,
    step.event = .program txEnv (.transact a proof ext fee out1 out2) em}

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

/-! ## What the connection theorems claim

The conclusions of the connection theorems (`ConnectionTheorems.lean`), stated on the mapped code
run: the spec's rules, applied to `toWorld` of the chain states. -/

/-- `params.deploymentData`: the part of the spec's start parameters `params` that a deployment
    fixes (`DeploymentData`): the accounts' addresses, their rents and the admin key. -/
def _root_.Spec.InitParams.deploymentData (params : Spec.InitParams) : DeploymentData :=
  ⟨params.pool, params.nullifierAddr, params.treeAccount, params.configAccount,
    params.rentExemptMin, params.nullifierRent, params.treeRent, params.configRent, params.admin⟩

section
variable [Spec.PoseidonHashes] [Spec.Sha] [Spec.Groups] [AddCommGroup Spec.G1]
  [Module Spec.F Spec.G1]
  [CommGroup Spec.GT] [Spec.Pairing] [Spec.Deployment]

/-- `ChainChangesAllowed d rent steps sₙ data`: between the code run's `transact` instructions,
    and after the last one up to `sₙ`, the chain changed only as the spec allows between spec
    transactions. Here `data` is the code run `steps`, mapped into the spec (`toSpecRunData`).

    A spec run records only the balances, the config and the admin changes between its spec
    transactions (`updatedValues`), not the chain states, so `Spec.Run` cannot state this. It
    has two parts:
    - `worldsAgreeBeforeTransacts` compares the whole chain states: nothing but the balances and
      the config changed between spec transactions (not the tree, nor the nullifier accounts).
    - `trailingChangesAllowed` covers the changes after the last `transact` instruction;
      `Spec.Run` requires them to be allowed only before each spec transaction. -/
structure ChainChangesAllowed (d : CodeModel.Deployment) (rent : Nat → U64) (steps : List RunStep)
    (sₙ : CodeModel.State) (data : SpecRunData) : Prop where
  /-- The chain state right before `transact` instruction `j` (or `sₙ`, after the last one) is
      the spec run's world `j` updated by the changes before spec transaction `j`. -/
  worldsAgreeBeforeTransacts : ∀ j ≤ data.txs.length,
    worldBeforeTransact d rent steps sₙ j = (data.ws j).withUpdatedValues (data.updatedValues j)
  /-- The changes after the last spec transaction are allowed. -/
  trailingChangesAllowed :
    (data.updatedValues data.txs.length).Allowed (data.ws data.txs.length)

/-- `params.data`: the data of the spec's start parameters `params` (`InitParamsData`). -/
def _root_.Spec.InitParams.data (params : Spec.InitParams) : InitParamsData :=
  ⟨params.deploymentData, params.cfg, params.initializer, params.signers⟩

/-- `specRun.data`: the data of the spec run `specRun` from `initWorld params` (`SpecRunData`):
    its start parameters, spec transactions, worlds and changes between spec transactions. -/
def _root_.Spec.Run.data {params : Spec.InitParams} (specRun : Spec.Run (Spec.initWorld params)) :
    SpecRunData :=
  ⟨params.data, specRun.txs, specRun.ws, specRun.updatedValues⟩

/-- `p.AgreeUpTo q`: the spec run data `p` and `q` have the same start parameters and spec
    transactions, and agree on every world and change up to their end (`p.txs.length`); later
    entries may differ. -/
def SpecRunData.AgreeUpTo (p q : SpecRunData) : Prop :=
  p.params = q.params ∧ p.txs = q.txs ∧ (∀ j ≤ p.txs.length, p.ws j = q.ws j) ∧
    ∀ j < p.txs.length, p.updatedValues j = q.updatedValues j


end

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
