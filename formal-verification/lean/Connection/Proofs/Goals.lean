import Connection.ConnectionTheorems
open Aeneas Aeneas.Std Result PrivacyCash.Model

/-! # Shape lemmas for the spec's goals of the code (not for review)

The goals stated of the code (`Connection/CodeModelStatements.lean`) are proved there, each from a
connection theorem, named in its proof, and the spec's theorem for the goal. The lemmas here only
change the shape of a connection theorem's conclusion, which they take as an argument: `run_sound`
read as "the code run has a spec run", `transact_sound` as "the instruction and its chain states
map, and the spec's `transact` holds of them", and the premise and conclusion of
`transact_complete_except_L1_A0` translated between `CanBeAccepted`/`SpecAllows` and
`TransactComplete`/`Accepts`. -/

namespace Connection

/-- A withdrawal's instruction is not finding L1: its external amount, `-payout`, is not zero. -/
theorem extAmount_ne_zero_of_payout {tx : TransactTx} {inputs : Spec.TxInputs} {payout : ℕ}
    (hin : toInputs? tx = some inputs) (hpos : 0 < payout)
    (hA : inputs.extAmt = -(payout : ℤ)) :
    tx.args.extAmount.val ≠ 0 := fun h0 => by
  have h2 : (tx.args.extAmount.val : ℤ) = -(payout : ℤ) := by
    obtain rfl := toInputs?_eq_some hin
    exact hA
  omega

section
variable [Spec.PoseidonHashes] [Spec.Sha] [Spec.Groups] [AddCommGroup Spec.G1]
  [Module Spec.F Spec.G1] [CommGroup Spec.GT] [Spec.Pairing] [Spec.Deployment]
  {d : Deployment} {rent : Nat → U64} {tx : TransactTx} {sysvarRent : Option (Nat → U64)}
  {s : State}

/-- `transact_sound`'s claim, for a `transact` instruction `step` accepts: the instruction and
    both chain states map into the spec, and the spec's `transact` holds of them. -/
theorem TransactSound.mapped {s' : State} {events : List CommitmentData}
    (h : TransactSound d rent tx sysvarRent s)
    (hstep : Run d s [.program (tx.env sysvarRent) tx.instruction events] s') :
    ∃ (inputs : Spec.TxInputs) (w w' : Spec.World),
      (toInputs? tx = some inputs ∧ toWorld? d rent s = some w ∧ toWorld? d rent s' = some w')
      ∧ Spec.transact inputs w w' := by
  have hs := (Run.single_inv hstep).1
  unfold TransactSound at h
  rw [hs] at h
  dsimp only at h
  unfold TransactHolds HoldsMapped at h
  split at h
  · next inputs w w' hin hw hw' => exact ⟨inputs, w, w', ⟨hin, hw, hw'⟩, h⟩
  · exact h.elim

omit [Spec.Sha] [Spec.Groups] [AddCommGroup Spec.G1] [Module Spec.F Spec.G1] [CommGroup Spec.GT] in
/-- Completeness's claim gives `step`'s acceptance. -/
theorem TransactComplete.accepts (h : TransactComplete d rent tx sysvarRent s) :
    Accepts d s (tx.env sysvarRent) tx.instruction := by
  unfold TransactComplete at h
  split at h
  · next newState logs hs => exact ⟨newState, logs, hs⟩
  · exact h.elim

end

section
variable {G1 G2 GT : Type} [AddCommGroup G1] [Module Spec.F G1] [Inhabited G2]
  [CommGroup GT] [Spec.PoseidonHashes] [Spec.Sha]
  {d : Deployment} {rent : Nat → U64}

/-- `run_sound`'s claim, when the program is initialized at the end: the code run has a spec
    run, or an address collision occurs. -/
theorem specRun_of_run_sound (C : AltBn128Contracts d.crypto.altBn128 G1 G2 GT)
    {sₙ : State} {steps : List RunStep}
    (h : withSyscallSpec C in
      NotInitialized d steps sₙ
      ∨ (∃ (preInit : List RunStep) (init : RunStep) (run : List RunStep)
           (params : Spec.InitParams) (specRun : SpecRun C params),
           steps = preInit ++ init :: run
           ∧ (∀ step ∈ preInit, step.event = .env)
           ∧ InitializeStarts d rent init params
           ∧ let split := splitAtTransacts run
             split.specTxs? = some specRun.txs
             ∧ (∀ j, split.specWorlds? d rent params j = some (specRun.ws j))
             ∧ (∀ j, split.specUpdatedValues? d rent params j = some (specRun.updatedValues j))
             ∧ (∀ t ∈ split.transacts, TransactHolds d rent t.tx t.before t.after)
             ∧ (∀ step ∈ split.others, step.AllowedBetweenTransacts d rent))
      ∨ AddressCollision d (proofsIn steps))
    (hi : Initialized d sₙ) :
    withSyscallSpec C in
    (∃ (params : Spec.InitParams) (specRun : SpecRun C params),
      specRun.IsSpecRunOf d rent steps)
      ∨ AddressCollision d (proofsIn steps) := by
  withSyscallSpec C
  rcases h with hn | hrun | hc
  · obtain ⟨t, ht⟩ := hi.1
    exact absurd ht (hn.noAccounts.1 _ _)
  · obtain ⟨preInit, init, run, params, specRun, hsteps, hpre, hinit, htxs, hws, hup, -⟩ :=
      hrun
    exact Or.inl ⟨params, specRun, preInit, init, run, hsteps, hpre, hinit, htxs, hws, hup⟩
  · exact Or.inr hc

/-- The spec accepting the mapped transaction in the mapped world (`CanBeAccepted`) is
    completeness's premise (`SpecAllows`). -/
theorem specAllows_of_canBeAccepted (C : AltBn128Contracts d.crypto.altBn128 G1 G2 GT)
    {s : State} {tx : TransactTx} {inputs : Spec.TxInputs} {w : Spec.World}
    (hin : toInputs? tx = some inputs) (hw : toWorld? d rent s = some w)
    (hacc : withSyscallSpec C in Spec.CanBeAccepted inputs w) :
    SpecAllows C rent s tx := by
  unfold SpecAllows
  rw [hin, hw]
  exact hacc.1

end

end Connection
