import Connection.ConnectionVocabulary
import Connection.AddressCollision
import Connection.Proofs.RunComplete
open Aeneas Aeneas.Std

/-! # A code run has one spec run

Two spec runs of the same code run (`IsSpecRunOf`) agree: same spec transactions, worlds and
changes between spec transactions. Their `params` may differ (only in the balances `initWorld`
overwrites), so the runs have different types; the lemmas below carry each fact the non-vacuity
blocks need from one to the other. Used by `NonVacuityStatements.lean`, to apply the premises
nested in the goals for the code to the theorem's own spec run. -/

namespace Connection

/-- The cut of a code run at its `initialize` instruction is unique: `initialize` is its first
    step that is not an outside action. -/
theorem cut_unique : ∀ {pre pre' rest rest' : List RunStep} {a a' : RunStep},
    pre ++ a :: rest = pre' ++ a' :: rest' →
    (∀ s ∈ pre, s.event = .env) → (∀ s ∈ pre', s.event = .env) →
    a.event ≠ .env → a'.event ≠ .env → pre = pre' ∧ a = a' ∧ rest = rest'
  | [], [], _, _, _, _, h, _, _, _, _ => by
    obtain ⟨rfl, rfl⟩ := List.cons.inj h; exact ⟨rfl, rfl, rfl⟩
  | [], b :: _, _, _, _, _, h, _, hpre', ha, _ => by
    obtain ⟨rfl, -⟩ := List.cons.inj h; exact absurd (hpre' _ (.head _)) ha
  | b :: _, [], _, _, _, _, h, hpre, _, _, ha' => by
    obtain ⟨rfl, -⟩ := List.cons.inj h; exact absurd (hpre _ (.head _)) ha'
  | b :: pre, b' :: pre', _, _, _, _, h, hpre, hpre', ha, ha' => by
    rw [List.cons_append, List.cons_append] at h
    obtain ⟨rfl, htail⟩ := List.cons.inj h
    obtain ⟨rfl, rfl, rfl⟩ := cut_unique htail (fun s hs => hpre s (List.mem_cons_of_mem _ hs))
      (fun s hs => hpre' s (List.mem_cons_of_mem _ hs)) ha ha'
    exact ⟨rfl, rfl, rfl⟩

/-- Two spec runs with the same data are equal, after the start worlds are identified; any
    property of the one is a property of the other. -/
theorem _root_.Spec.Run.transfer [Spec.PoseidonHashes] [Spec.Sha] [Spec.Groups]
    [AddCommGroup Spec.G1] [Module Spec.F Spec.G1] [CommGroup Spec.GT] [Spec.Pairing]
    [Spec.Deployment] {w0 w0' : Spec.World} {r : Spec.Run w0} {r' : Spec.Run w0'}
    (h : w0 = w0') (htxs : r.txs = r'.txs) (hws : r.ws = r'.ws)
    (huv : r.updatedValues = r'.updatedValues) (P : ∀ w, Spec.Run w → Prop) (hp : P w0 r) :
    P w0' r' := by
  subst h
  obtain ⟨txs, ws, uv, _, _, _⟩ := r
  obtain ⟨txs', ws', uv', _, _, _⟩ := r'
  subst htxs hws huv
  exact hp

section
variable [Spec.PoseidonHashes] [Spec.Sha] [Spec.Groups] [AddCommGroup Spec.G1]
  [Module Spec.F Spec.G1] [CommGroup Spec.GT] [Spec.Pairing] [Spec.Deployment]
  {d : CodeModel.Deployment} {rent : Nat → U64} {steps : List RunStep}
  {params params' : Spec.InitParams} {r : Spec.Run (Spec.initWorld params)}
  {r' : Spec.Run (Spec.initWorld params')}

omit [Spec.Sha] [Spec.Groups] [AddCommGroup Spec.G1] [Module Spec.F Spec.G1] [CommGroup Spec.GT]
  [Spec.Pairing] [Spec.Deployment] in
/-- `initialize` is not an outside action. -/
theorem InitializeStarts.event_ne_env {init : RunStep} (h : InitializeStarts d rent init params) :
    init.event ≠ .env := by
  intro he
  have hk := h.kind
  unfold toMappedStepKind? at hk
  rw [he] at hk
  cases hk

omit [Spec.Sha] [Spec.Groups] [AddCommGroup Spec.G1] [Module Spec.F Spec.G1] [CommGroup Spec.GT]
  [Spec.Pairing] [Spec.Deployment] in
/-- Two starts by the same `initialize` instruction start from the same world: `params` is
    fixed up to the balances `initWorld` overwrites. -/
theorem InitializeStarts.initWorld_eq {init : RunStep}
    (h : InitializeStarts d rent init params) (h' : InitializeStarts d rent init params') :
    Spec.initWorld params = Spec.initWorld params' := by
  have hd := h.deployment.trans h'.deployment.symm
  simp only [Spec.InitParams.deploymentData, DeploymentData.mk.injEq] at hd
  obtain ⟨hpool, hnull, htree, hconf, hrent, hnrent, htrent, hcrent, -⟩ := hd
  obtain ⟨w, hw, hs⟩ := h.start
  obtain ⟨w', hw', hs'⟩ := h'.start
  obtain rfl : w = w' := Option.some.inj (hw.symm.trans hw')
  have hcfg : params.cfg = params'.cfg :=
    (reach_nil hs.start.1.config).trans (reach_nil hs'.start.1.config).symm
  have hbal : ∀ x, x ≠ params.pool → x ≠ params.treeAccount →
      x ≠ params.configAccount → params.balances x = params'.balances x := fun x h1 h2 h3 =>
    (hs.balances x h1 h2 h3).trans
      (hs'.balances x (hpool ▸ h1) (htree ▸ h2) (hconf ▸ h3)).symm
  unfold Spec.initWorld
  rw [hpool, hnull, htree, hconf, hrent, hnrent, htrent, hcrent, hcfg]
  congr 1
  funext x
  simp only [Function.update_apply]
  split_ifs with h1 h2 h3 <;> try rfl
  exact hbal x (hpool ▸ h1) (htree ▸ h3) (hconf ▸ h2)

/-- Two spec runs of the same code run start from the same world and have the same spec
    transactions, worlds and changes between spec transactions. -/
theorem _root_.Spec.Run.IsSpecRunOf.same (h : r.IsSpecRunOf d rent steps)
    (h' : r'.IsSpecRunOf d rent steps) :
    Spec.initWorld params = Spec.initWorld params' ∧ r.txs = r'.txs ∧ r.ws = r'.ws
      ∧ r.updatedValues = r'.updatedValues := by
  obtain ⟨pre, init, run, hsteps, hpre, hinit, htxs, hws, huv⟩ := h
  obtain ⟨pre', init', run', hsteps', hpre', hinit', htxs', hws', huv'⟩ := h'
  obtain ⟨rfl, rfl, rfl⟩ := cut_unique (hsteps.symm.trans hsteps') hpre hpre'
    hinit.event_ne_env hinit'.event_ne_env
  have hW := hinit.initWorld_eq hinit'
  have hworlds : (splitAtTransacts run).specWorlds? d rent params
      = (splitAtTransacts run).specWorlds? d rent params' := by
    unfold SplitRun.specWorlds?; simp only [hW]
  have huvs : (splitAtTransacts run).specUpdatedValues? d rent params
      = (splitAtTransacts run).specUpdatedValues? d rent params' := by
    unfold SplitRun.specUpdatedValues?; simp only [hworlds]
  refine ⟨hW, Option.some.inj (htxs.symm.trans htxs'), funext fun j => ?_, funext fun j => ?_⟩
  · exact Option.some.inj ((hws j).symm.trans ((congrFun hworlds j).trans (hws' j)))
  · exact Option.some.inj ((huv j).symm.trans ((congrFun huvs j).trans (huv' j)))

/-- Two spec runs of the same code run end in the same world. -/
theorem _root_.Spec.Run.IsSpecRunOf.final_eq (h : r.IsSpecRunOf d rent steps)
    (h' : r'.IsSpecRunOf d rent steps) : r.final = r'.final := by
  obtain ⟨-, htxs, hws, -⟩ := h.same h'
  simp only [Spec.Run.final, htxs, hws]

/-- Witnesses for one spec run of a code run are witnesses for any other. -/
theorem _root_.Spec.Run.IsSpecRunOf.witnessesFor (h : r.IsSpecRunOf d rent steps)
    (h' : r'.IsSpecRunOf d rent steps) {wit : ℕ → Spec.Witness} (hw : r.WitnessesFor wit) :
    r'.WitnessesFor wit := by
  obtain ⟨hW, htxs, hws, huv⟩ := h.same h'
  exact Spec.Run.transfer hW htxs hws huv (fun _ r => r.WitnessesFor wit) hw

/-- An honest spend after one spec run of a code run is an honest spend after any other. -/
theorem _root_.Spec.Run.IsSpecRunOf.honestSpend (h : r.IsSpecRunOf d rent steps)
    (h' : r'.IsSpecRunOf d rent steps) {wit : ℕ → Spec.Witness} {inputs : Spec.TxInputs}
    {witness : Spec.Witness} {k : ℕ} (hs : Spec.HonestSpend r wit inputs witness k) :
    Spec.HonestSpend r' wit inputs witness k := by
  obtain ⟨hW, htxs, hws, huv⟩ := h.same h'
  exact Spec.Run.transfer hW htxs hws huv (fun _ r => Spec.HonestSpend r wit inputs witness k) hs

end

/-- An address collision for one `transact` instruction of a code run is one for the code run. -/
theorem addressCollision_of_step {d : CodeModel.Deployment} {steps : List RunStep}
    {step : RunStep} {t : TransactStep} (hmem : step ∈ steps) (ht : step.asTransact? = some t)
    (hcol : AddressCollision d {t.tx.args.proof}) : AddressCollision d (proofsIn steps) := by
  rcases hcol with h | ⟨p, hp, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨p, ⟨step, hmem, t, ht, hp.symm⟩, h⟩

end Connection
