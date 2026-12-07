import Connection.ConnectionVocabulary
import Connection.Proofs.TotalMaps
open Aeneas Aeneas.Std

/-! # The code run's data, by index (not for review)

The walk over a code run (`Proofs/RunMapsToSpec.lean`) and the completeness proof
(`Proofs/RunComplete.lean`) build the spec run of a code run by index: its `j`-th spec
transaction, the worlds right before and after it, and the admin changes before it. These
definitions do that. The statements on the review surface do not use them: there, a code run is
cut at its `transact` instructions and mapped field by field (`splitAtTransacts`,
`SplitRun.specTxs`, `SplitRun.specWorlds`, `SplitRun.specUpdatedValues`, `Mapping.lean`);
`Proofs/Records.lean` shows that both give the same data. -/

namespace Connection

/-- `step.isInitialize`: the step's event is an `initialize` instruction. -/
def RunStep.isInitialize (step : RunStep) : Bool :=
  match step.event with
  | .program _ (.initialize _) _ => true
  | _ => false

/-- `toTxInputs steps` (Code Model → spec): maps the `transact` instructions among `steps` to
    spec transactions (`toInputs`), in order. Every other kind of step returns none -/
def toTxInputs (steps : List RunStep) : List Spec.TxInputs :=
  steps.filterMap fun step =>
    match step.event with
    -- `transact`: its spec transaction.
    | .program txEnv (.transact a proof ext fee out1 out2) _ =>
      some (toInputs ⟨txEnv.toTxContext, a, ⟨proof, ext, fee, out1, out2⟩⟩)
    -- other
    | _ => none

/-- `step.isTransact`: the step's event is a `transact` instruction. -/
def RunStep.isTransact (step : RunStep) : Bool :=
  match step.event with
  | .program _ (.transact ..) _ => true
  | _ => false

/-- `stepsBetweenTransacts steps`: splits `steps` at its `transact` instructions: lists the steps
    before the first `transact` instruction, those between each two, and those after the last.
    Entry `j` holds the steps right before `transact` instruction `j` (and the last entry those
    after the last one); the `transact` steps themselves are in none. -/
def stepsBetweenTransacts : List RunStep → List (List RunStep)
  | [] => [[]]
  | step :: rest =>
    if step.isTransact then [] :: stepsBetweenTransacts rest
    else match stepsBetweenTransacts rest with
      | first :: others => (step :: first) :: others
      | [] => [[step]]

/-- `adminChangesBefore d steps j` (Code Model → spec): lists the admin changes between
    `transact` instruction `j - 1` and `j` (or after the last one). -/
def adminChangesBefore (d : CodeModel.Deployment) (steps : List RunStep) (j : ℕ) :
    List Spec.AdminChange :=
  adminChangesOf d ((stepsBetweenTransacts steps)[j]?.getD [])

/-- `startWorldOf d rent after` (Code Model → spec): the spec run's start world, from the chain
    state `after` right after `initialize`: `toWorld after`, with the tree's, the config's and the
    pool's accounts at their rent, in the order of the spec's `initWorld`. SOL sent to these
    addresses before `initialize` is above their rent; the spec counts it as a change before the
    first spec transaction. -/
def startWorldOf (d : CodeModel.Deployment) (rent : Nat → U64) (after : CodeModel.State) :
    Spec.World :=
  let dep := toDeploymentData d rent
  let w := toWorld d rent after
  let atRent := Function.update (Function.update (Function.update w.balances
    dep.treeAccount dep.treeRent) dep.configAccount dep.configRent) dep.pool dep.rentExemptMin
  { w with balances := atRent }

/-- `worldAfterTransacts d rent w₀ steps j` (Code Model → spec): the spec run's world `j`, after
    `j` `transact` instructions. World 0 is the start world `w₀`; world `j + 1` is `toWorld` of
    the chain state right after the code run's `j`-th `transact` instruction. -/
def worldAfterTransacts (d : CodeModel.Deployment) (rent : Nat → U64) (w₀ : Spec.World)
    (steps : List RunStep) : ℕ → Spec.World
  | 0 => w₀
  | j + 1 =>
    match (steps.filter RunStep.isTransact)[j]? with
    | some step => toWorld d rent step.after
    | none => w₀

/-- `worldBeforeTransact d rent steps sₙ j` (Code Model → spec): the world right before the code
    run's `j`-th `transact` instruction: `toWorld` of the chain state just before it, or of the
    last chain state `sₙ` when `j` is past the last `transact` instruction. -/
def worldBeforeTransact (d : CodeModel.Deployment) (rent : Nat → U64) (steps : List RunStep)
    (sₙ : CodeModel.State) (j : ℕ) : Spec.World :=
  match (steps.filter RunStep.isTransact)[j]? with
  | some step => toWorld d rent step.before
  | none => toWorld d rent sₙ

end Connection
