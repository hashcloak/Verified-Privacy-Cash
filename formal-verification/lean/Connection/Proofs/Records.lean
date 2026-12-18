import Connection.Proofs.RunMapsToSpec
import Connection.Proofs.MapsSucceed
open Aeneas Aeneas.Std Result PrivacyCash.Model

/-! # Proofs: a code run, mapped, is a spec run (`run_sound`)

NOT FOR REVIEW. The walk (`Proofs/RunMapsToSpec.lean`) and the completeness proof
(`Proofs/RunComplete.lean`) describe a code run's spec run by index (`Proofs/RunData.lean`). This
file proves that the split at the `transact` instructions (`splitAtTransacts`) is correct,
shows that the split gives the same data as the walk, and proves `run_sound` as the
review surface states it: the code run, cut and mapped field by field (`SplitRun.specTxs`,
`SplitRun.specWorlds`, `SplitRun.specUpdatedValues`), is a spec run.
-/

namespace Connection

/-! ## Decoding a `transact` instruction -/

theorem asTransact?_eq_none_iff (step : RunStep) :
    step.asTransact? = none ↔ step.isTransact = false := by
  rcases step with ⟨b, ev, af⟩
  cases ev with
  | env => simp [RunStep.asTransact?, RunStep.isTransact]
  | program txEnv ix em => cases ix <;> simp [RunStep.asTransact?, RunStep.isTransact]

/-- A decoded `transact` instruction rebuilds the step it was decoded from. -/
theorem toRunStep_of_asTransact? {step : RunStep} {t : TransactStep}
    (h : step.asTransact? = some t) : t.toRunStep = step := by
  obtain ⟨txEnv, a, proof, ext, fee, out1, out2, em, he, rfl⟩ := asTransact?_eq_some_iff.mp h
  rcases step with ⟨b, ev, af⟩
  simp only at he
  subst he
  rfl

@[simp] theorem TransactStep.toRunStep_before (t : TransactStep) :
    t.toRunStep.before = t.before := rfl

@[simp] theorem TransactStep.toRunStep_after (t : TransactStep) :
    t.toRunStep.after = t.after := rfl

theorem isTransact_of_asTransact? {step : RunStep} {t : TransactStep}
    (h : step.asTransact? = some t) : step.isTransact = true := by
  cases hT : step.isTransact
  · rw [← asTransact?_eq_none_iff] at hT; rw [hT] at h; cases h
  · rfl

/-! ## Splitting a code run at its `transact` instructions -/

/-- `splitAtTransacts` of a step and the rest. -/
theorem splitAtTransacts_cons (step : RunStep) (rest : List RunStep) :
    splitAtTransacts (step :: rest) =
      match step.asTransact? with
      | some t => ⟨⟨[], t⟩ :: (splitAtTransacts rest).segments, (splitAtTransacts rest).trailing⟩
      | none => match (splitAtTransacts rest).segments with
        | seg :: segs =>
            ⟨⟨step :: seg.between, seg.transact⟩ :: segs, (splitAtTransacts rest).trailing⟩
        | [] => ⟨[], step :: (splitAtTransacts rest).trailing⟩ := by
  conv_lhs => unfold splitAtTransacts
  rcases step.asTransact? with _ | t <;>
    rcases splitAtTransacts rest with ⟨_ | ⟨seg, segs⟩, tr⟩ <;> rfl

/-- Steps that are not `transact` instructions, put in front of a code run, join its first
    segment, or its trailing steps if it has no `transact` instruction. -/
theorem splitAtTransacts_prefix (p run : List RunStep) (hp : ∀ x ∈ p, x.asTransact? = none) :
    splitAtTransacts (p ++ run) =
      match splitAtTransacts run with
      | ⟨seg :: segs, tr⟩ => ⟨⟨p ++ seg.between, seg.transact⟩ :: segs, tr⟩
      | ⟨[], tr⟩ => ⟨[], p ++ tr⟩ := by
  induction p with
  | nil =>
    rw [List.nil_append]
    rcases splitAtTransacts run with ⟨_ | ⟨seg, segs⟩, tr⟩ <;> rfl
  | cons x p ih =>
    have hx : x.asTransact? = none := hp x List.mem_cons_self
    rw [List.cons_append, splitAtTransacts_cons, hx,
      ih (fun y hy => hp y (List.mem_cons_of_mem _ hy))]
    rcases splitAtTransacts run with ⟨_ | ⟨seg, segs⟩, tr⟩ <;> rfl

theorem SplitRun.join_trailing_cons (x : RunStep) (tr : List RunStep) :
    (SplitRun.mk [] (x :: tr)).join = x :: (SplitRun.mk [] tr).join := by
  simp [SplitRun.join]

theorem SplitRun.join_cons_transact (t : TransactStep) (segs : List TransactSegment)
    (tr : List RunStep) :
    (SplitRun.mk (⟨[], t⟩ :: segs) tr).join = t.toRunStep :: (SplitRun.mk segs tr).join := by
  simp [SplitRun.join]

theorem SplitRun.join_cons_between (x : RunStep) (b : List RunStep) (t : TransactStep)
    (segs : List TransactSegment) (tr : List RunStep) :
    (SplitRun.mk (⟨x :: b, t⟩ :: segs) tr).join = x :: (SplitRun.mk (⟨b, t⟩ :: segs) tr).join := by
  simp [SplitRun.join]

theorem SplitRun.others_trailing_cons (x : RunStep) (tr : List RunStep) :
    (SplitRun.mk [] (x :: tr)).others = x :: (SplitRun.mk [] tr).others := by
  simp [SplitRun.others]

theorem SplitRun.others_cons_transact (t : TransactStep) (segs : List TransactSegment)
    (tr : List RunStep) :
    (SplitRun.mk (⟨[], t⟩ :: segs) tr).others = (SplitRun.mk segs tr).others := by
  simp [SplitRun.others]

theorem SplitRun.others_cons_between (x : RunStep) (b : List RunStep) (t : TransactStep)
    (segs : List TransactSegment) (tr : List RunStep) :
    (SplitRun.mk (⟨x :: b, t⟩ :: segs) tr).others =
      x :: (SplitRun.mk (⟨b, t⟩ :: segs) tr).others := by
  simp [SplitRun.others]

/-- **The split is correct (proof).** -/
theorem splitAtTransacts_correct_of : ∀ run : List RunStep,
    (splitAtTransacts run).join = run
    ∧ ∀ step ∈ (splitAtTransacts run).others, step.asTransact? = none
  | [] => ⟨rfl, by simp [splitAtTransacts, SplitRun.others]⟩
  | step :: rest => by
    obtain ⟨ih1, ih2⟩ := splitAtTransacts_correct_of rest
    rw [splitAtTransacts_cons]
    rcases hsp : splitAtTransacts rest with ⟨_ | ⟨⟨b, t'⟩, segs⟩, tr⟩ <;>
      rcases hst : step.asTransact? with _ | t <;>
      rw [hsp] at ih1 ih2 <;> dsimp only
    · rw [SplitRun.join_trailing_cons, ih1, SplitRun.others_trailing_cons]
      refine ⟨rfl, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      exacts [hst, ih2 x hx]
    · rw [SplitRun.join_cons_transact, ih1, SplitRun.others_cons_transact,
        toRunStep_of_asTransact? hst]
      exact ⟨rfl, ih2⟩
    · rw [SplitRun.join_cons_between, ih1, SplitRun.others_cons_between]
      refine ⟨rfl, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      exacts [hst, ih2 x hx]
    · rw [SplitRun.join_cons_transact, ih1, SplitRun.others_cons_transact,
        toRunStep_of_asTransact? hst]
      exact ⟨rfl, ih2⟩

/-- Every `transact` instruction of a split is in its joined pieces. -/
theorem SplitRun.mem_join_of_mem_transacts {split : SplitRun} {t : TransactStep}
    (ht : t ∈ split.transacts) : t.toRunStep ∈ split.join := by
  obtain ⟨seg, hseg, rfl⟩ := List.mem_map.mp ht
  exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨seg, hseg, by simp⟩)

/-- Every other step of a split is in its joined pieces. -/
theorem SplitRun.mem_join_of_mem_others {split : SplitRun} {step : RunStep}
    (hs : step ∈ split.others) : step ∈ split.join := by
  rcases List.mem_append.mp hs with hs | hs
  · obtain ⟨seg, hseg, hx⟩ := List.mem_flatMap.mp hs
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨seg, hseg, List.mem_append_left _ hx⟩)
  · exact List.mem_append_right _ hs

/-- `filter isTransact` is the split's `transact` instructions. -/
theorem filter_isTransact_eq : ∀ l : List RunStep,
    List.filter RunStep.isTransact l =
      (splitAtTransacts l).transacts.map TransactStep.toRunStep
  | [] => rfl
  | step :: rest => by
    have ih := filter_isTransact_eq rest
    rw [splitAtTransacts_cons]
    rcases hst : step.asTransact? with _ | t
    · have hT : step.isTransact = false := (asTransact?_eq_none_iff step).mp hst
      rw [List.filter_cons_of_neg (by simp [hT]), ih]
      rcases splitAtTransacts rest with ⟨_ | ⟨c, cs⟩, tr⟩ <;> rfl
    · rw [List.filter_cons_of_pos (by simp [isTransact_of_asTransact? hst]), ih]
      conv_lhs => rw [← toRunStep_of_asTransact? hst]
      rfl

/-- `toTxInputs` is the split's spec transactions. -/
theorem toTxInputs_eq : ∀ l : List RunStep,
    toTxInputs l = (splitAtTransacts l).specTxs
  | [] => rfl
  | step :: rest => by
    have ih := toTxInputs_eq rest
    have hcons : toTxInputs (step :: rest) = toTxInputs [step] ++ toTxInputs rest := by
      rw [← toTxInputs_append]; rfl
    rw [hcons, ih, splitAtTransacts_cons]
    rcases hst : step.asTransact? with _ | t
    · have h0 : toTxInputs [step] = [] := by
        rcases step with ⟨b, ev, af⟩
        cases ev with
        | env => rfl
        | program txEnv ix em => cases ix <;> first | rfl | simp [RunStep.asTransact?] at hst
      rw [h0, List.nil_append]
      rcases splitAtTransacts rest with ⟨_ | ⟨c, cs⟩, tr⟩ <;> rfl
    · have h0 : toTxInputs [step] = [toInputs t.tx] := by
        rcases step with ⟨b, ev, af⟩
        cases ev with
        | env => simp [RunStep.asTransact?] at hst
        | program txEnv ix em =>
          cases ix with
          | transact a proof ext fee out1 out2 =>
            simp only [RunStep.asTransact?, Option.some.injEq] at hst
            subst hst
            rfl
          | «initialize» => simp [RunStep.asTransact?] at hst
          | updateDepositLimit => simp [RunStep.asTransact?] at hst
          | updateGlobalConfig => simp [RunStep.asTransact?] at hst
      rw [h0]
      rfl

/-- `stepsBetweenTransacts` is the split's steps before each `transact` instruction, then the
    trailing steps. -/
theorem stepsBetweenTransacts_eq : ∀ l : List RunStep,
    stepsBetweenTransacts l =
      (splitAtTransacts l).segments.map (·.between) ++ [(splitAtTransacts l).trailing]
  | [] => rfl
  | step :: rest => by
    have ih := stepsBetweenTransacts_eq rest
    rw [splitAtTransacts_cons]
    rcases hst : step.asTransact? with _ | t
    · have hT : step.isTransact = false := (asTransact?_eq_none_iff step).mp hst
      simp only [stepsBetweenTransacts, hT, Bool.false_eq_true, if_false, ih]
      rcases splitAtTransacts rest with ⟨_ | ⟨c, cs⟩, tr⟩ <;> rfl
    · simp only [stepsBetweenTransacts, isTransact_of_asTransact? hst, if_true, ih]
      rfl

/-! ## The walk's data is the mapped code run -/

section
variable [Spec.PoseidonHashes]

/-- For a code run split at its `initialize` instruction, the walk's data by index is the steps
    after it, cut and mapped (`SplitRun.specTxs`, `SplitRun.specWorlds`,
    `SplitRun.specUpdatedValues`). -/
theorem walkData_eq {d : Deployment} {rent : Nat → U64} {params : Spec.InitParams}
    {steps preInit run : List RunStep} {init : RunStep} (sₙ : State)
    (hs : steps = preInit ++ init :: run) (hpre : ∀ step ∈ preInit, step.event = .env)
    (hinit : init.isInitialize = true) :
    toTxInputs steps = (splitAtTransacts run).specTxs ∧
    (∀ j ≤ (splitAtTransacts run).specTxs.length,
      worldAfterTransacts d rent (Spec.initWorld params) steps j =
        (splitAtTransacts run).specWorlds d rent params j) ∧
    (∀ j < (splitAtTransacts run).specTxs.length,
      (⟨(worldBeforeTransact d rent steps sₙ j).balances,
        (worldBeforeTransact d rent steps sₙ j).state.config, adminChangesBefore d steps j⟩ :
          Spec.UpdatedValuesBetweenTransacts) =
        (splitAtTransacts run).specUpdatedValues d rent params j) ∧
    (∀ j seg, (splitAtTransacts run).segments[j]? = some seg →
      worldBeforeTransact d rent steps sₙ j = toWorld d rent seg.transact.before ∧
      worldAfterTransacts d rent (Spec.initWorld params) steps (j + 1) =
        toWorld d rent seg.transact.after) := by
  have hsp : steps = (preInit ++ [init]) ++ run := by rw [hs]; simp
  have hpNone : ∀ x ∈ preInit ++ [init], x.asTransact? = none ∧ adminChangesOf d [x] = [] := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases x with ⟨b, ev, af⟩
      have := hpre _ hx
      simp only at this
      subst this
      exact ⟨rfl, rfl⟩
    · rw [List.mem_singleton.mp hx]
      rcases init with ⟨b, ev, af⟩
      cases ev with
      | env => simp [RunStep.isInitialize] at hinit
      | program txEnv ix em =>
        cases ix <;> first | exact ⟨rfl, rfl⟩ | simp [RunStep.isInitialize] at hinit
  have hpA : adminChangesOf d (preInit ++ [init]) = [] := by
    unfold adminChangesOf
    rw [List.filterMap_eq_nil_iff]
    intro x hx
    have := (hpNone x hx).2
    simpa [adminChangesOf] using this
  -- the split of `steps` is the split of `run`, with `preInit ++ [init]` in front
  have hsplit := splitAtTransacts_prefix (preInit ++ [init]) run (fun x hx => (hpNone x hx).1)
  rw [← hsp] at hsplit
  have hT : List.filter RunStep.isTransact steps =
      (splitAtTransacts run).transacts.map TransactStep.toRunStep := by
    rw [filter_isTransact_eq, hsplit]
    rcases splitAtTransacts run with ⟨_ | ⟨c, cs⟩, tr⟩ <;> rfl
  have htxs : toTxInputs steps = (splitAtTransacts run).specTxs := by
    rw [toTxInputs_eq, hsplit]
    rcases splitAtTransacts run with ⟨_ | ⟨c, cs⟩, tr⟩ <;> rfl
  have hadm : ∀ j seg, (splitAtTransacts run).segments[j]? = some seg →
      adminChangesBefore d steps j = adminChangesOf d seg.between := by
    intro j seg hj
    unfold adminChangesBefore
    rw [stepsBetweenTransacts_eq, hsplit]
    rcases hr : splitAtTransacts run with ⟨_ | ⟨c, cs⟩, tr⟩
    · rw [hr] at hj; simp at hj
    · rw [hr] at hj
      dsimp only
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
        subst hj
        simp only [List.map_cons, List.cons_append, List.getElem?_cons_zero, Option.getD_some]
        rw [adminChanges_append, hpA, List.nil_append]
      | succ j =>
        simp only [List.getElem?_cons_succ] at hj
        have hjc : j < cs.length := (List.getElem?_eq_some_iff.mp hj).1
        simp only [List.map_cons, List.cons_append, List.getElem?_cons_succ]
        rw [List.getElem?_append_left (by simpa using hjc), List.getElem?_map, hj]
        rfl
  refine ⟨htxs, fun j hj => ?_, fun j hj => ?_, fun j seg hseg => ?_⟩
  · have hj' : j ≤ (splitAtTransacts run).segments.length := by
      simpa [SplitRun.specTxs, SplitRun.transacts] using hj
    cases j with
    | zero => simp [worldAfterTransacts, SplitRun.specWorlds]
    | succ j =>
      have hjc : j < (splitAtTransacts run).segments.length := by omega
      simp [worldAfterTransacts, SplitRun.specWorlds, SplitRun.transacts, hT,
        List.getElem?_eq_getElem hjc]
      omega
  · have hjc : j < (splitAtTransacts run).segments.length := by
      simpa [SplitRun.specTxs, SplitRun.transacts] using hj
    have hseg := List.getElem?_eq_getElem hjc
    have hbefore : worldBeforeTransact d rent steps sₙ j =
        toWorld d rent ((splitAtTransacts run).segments[j]).transact.before := by
      simp [worldBeforeTransact, hT, SplitRun.transacts, hseg]
    rw [hbefore, hadm j _ hseg]
    simp [SplitRun.specUpdatedValues, hseg]
  · constructor
    · simp [worldBeforeTransact, hT, SplitRun.transacts, hseg]
    · simp [worldAfterTransacts, hT, SplitRun.transacts, hseg]

end

/-! ## A spec run with given data -/

section
variable [Spec.PoseidonHashes] [Spec.Sha] [Spec.Groups] [AddCommGroup Spec.G1]
  [Module Spec.F Spec.G1] [CommGroup Spec.GT] [Spec.Pairing] [Spec.Deployment]

/-- A spec run whose data agrees with given data up to its end gives a spec run with exactly that
    data. -/
theorem Spec.Run.exists_with {w₀ : Spec.World} (r : Spec.Run w₀) (txs : List Spec.TxInputs)
    (ws : ℕ → Spec.World) (uv : ℕ → Spec.UpdatedValuesBetweenTransacts) (htxs : r.txs = txs)
    (hws : ∀ j ≤ txs.length, r.ws j = ws j) (huv : ∀ j < txs.length, r.updatedValues j = uv j) :
    ∃ r' : Spec.Run w₀, r'.txs = txs ∧ r'.ws = ws ∧ r'.updatedValues = uv := by
  subst htxs
  exact ⟨{
    txs := r.txs
    ws := ws
    updatedValues := uv
    start := by rw [← hws 0 (Nat.zero_le _)]; exact r.start
    allowed := fun j hj => by rw [← hws j hj.le, ← huv j hj]; exact r.allowed j hj
    step := fun j hj => by rw [← hws j hj.le, ← huv j hj, ← hws (j + 1) hj]; exact r.step j hj },
    rfl, rfl, rfl⟩

end

/-! ## `initialize` starts the spec run -/

section
variable [Spec.PoseidonHashes] [Spec.Sha] [Spec.Groups] [AddCommGroup Spec.G1]
  [Module Spec.F Spec.G1] [CommGroup Spec.GT] [Spec.Pairing] [Spec.Deployment]

omit [Spec.Sha] [Spec.Groups] [AddCommGroup Spec.G1] [Module Spec.F Spec.G1] [CommGroup Spec.GT]
  [Spec.Pairing] [Spec.Deployment] in
/-- What `initialize` gives (`InitializeMatches`): it starts the spec run (`InitializeStarts`). -/
theorem starts_of {d : Deployment} {rent : Nat → U64} {params : Spec.InitParams}
    {init : RunStep} {txEnv : TxEnv} {a : InitializeAccounts} {em : List CommitmentData}
    (hev : init.event = .program txEnv (.initialize a) em)
    (hm : InitializeMatches d rent params txEnv a init.after)
    (hw : toWorld? d rent init.after = some (toWorld d rent init.after)) :
    InitializeStarts d rent init params := by
  obtain ⟨hdep, hinit, hsig, -, hstart, hchange⟩ := hm
  refine ⟨hdep, ?_, _, hw, fun x hp ht hc => ?_, hchange⟩
  · rcases init with ⟨b, ev, af⟩
    simp only at hev
    subst hev
    show some (MappedStepKind.initialize _ _) = _
    rw [hinit, hsig]
  · have h := congrArg (fun w => Spec.World.balances w x) hstart
    simp only [startWorldOf, Spec.initWorld] at h
    rw [← hdep] at h
    simp only [Spec.InitParams.deploymentData, Function.update_apply, hp, ht, hc, if_false] at h
    exact h.symm

/-- The walk's `initialize` instruction starts the spec run (`InitializeStarts`). -/
theorem MapsToSpecRun.initializeStarts {d : Deployment} {rent : Nat → U64} {steps : List RunStep}
    {sₙ : State} {params : Spec.InitParams} (h : MapsToSpecRun d rent steps sₙ params)
    {preInit run : List RunStep} {init : RunStep} (hs : steps = preInit ++ init :: run)
    (hinit : init.isInitialize = true)
    (hw : toWorld? d rent init.after = some (toWorld d rent init.after)) :
    InitializeStarts d rent init params := by
  rcases init with ⟨b, ev, af⟩
  cases ev with
  | env => simp [RunStep.isInitialize] at hinit
  | program txEnv ix em =>
    cases ix with
    | «initialize» a => exact starts_of rfl (h.start _ (by rw [hs]; simp) txEnv a em rfl) hw
    | _ => simp [RunStep.isInitialize] at hinit

/-- The walk's spec run, with exactly the mapped data. -/
theorem MapsToSpecRun.exists_mapped {d : Deployment} {rent : Nat → U64} {steps : List RunStep}
    {sₙ : State} {params : Spec.InitParams} (h : MapsToSpecRun d rent steps sₙ params)
    {preInit run : List RunStep} {init : RunStep} (hs : steps = preInit ++ init :: run)
    (hpre : ∀ step ∈ preInit, step.event = .env) (hinit : init.isInitialize = true) :
    ∃ r : Spec.Run (Spec.initWorld params), r.txs = (splitAtTransacts run).specTxs ∧
      r.ws = (splitAtTransacts run).specWorlds d rent params ∧
      r.updatedValues = (splitAtTransacts run).specUpdatedValues d rent params := by
  obtain ⟨r, htx, hws, huv⟩ := h.exists_run
  obtain ⟨hT, hW, hU, -⟩ := walkData_eq (d := d) (rent := rent) (params := params) sₙ hs hpre hinit
  rw [hT] at htx
  exact Spec.Run.exists_with r _ _ _ htx
    (fun j hj => (hws j (by rw [htx]; exact hj)).trans (hW j hj))
    (fun j hj => (huv j (by rw [htx]; exact hj)).trans (hU j hj))

end

/-! ## Soundness over runs -/

/-- With the spec's rent, a positive sysvar rent makes the spec's rent positive. -/
theorem rentIsPositive_of_sameRent {rent : Nat → U64} {txEnv : TxEnv}
    (hpos : txEnv.RentPositive) (same : SameRent rent txEnv.minimumBalance) :
    RentIsPositive rent :=
  hpos rent same

section
variable [Spec.PoseidonHashes] [Spec.Sha] {G1 G2 GT : Type} [AddCommGroup G1] [Inhabited G2]
  [Module Spec.F G1] [CommGroup GT]

/-- **After `initialize` the program is initialized.** In a code run from genesis with the
    soundness assumptions, split at its `initialize` instruction `init`, the state right after
    `init` is well-formed and initialized, and the rest is a code run from it. -/
theorem after_initialize {d : Deployment} {rent : Nat → U64}
    (C : AltBn128Contracts d.crypto.altBn128 G1 G2 GT) (laws : PairingLaws C.e)
    (hpid : d.programId ≠ systemProgram) (hashes : HashesAgree d)
    {s₀ sₙ : State} (hgen : Genesis d.programId s₀) {preInit run : List RunStep} {init : RunStep}
    (hrun : CodeRun d s₀ (preInit ++ init :: run) sₙ)
    (hf : RunFacts d (eventsOf (preInit ++ init :: run)))
    (sameRent : ∀ tx ix em, .program tx ix em ∈ eventsOf (preInit ++ init :: run) →
      SameRent rent tx.minimumBalance)
    (hinit : init.isInitialize = true) :
    WellFormed d init.after ∧ Initialized d init.after ∧ CodeRun d init.after run sₙ := by
  obtain ⟨hpref, hev, hrest⟩ := CodeRun.split hrun
  have hupto : CodeRun d s₀ (preInit ++ [init]) init.after := hpref.append (.cons hev (.nil _))
  have hsplit : preInit ++ init :: run = (preInit ++ [init]) ++ run := by simp
  have hsub : ∀ e, e ∈ eventsOf (preInit ++ [init]) → e ∈ eventsOf (preInit ++ init :: run) :=
    fun e he => by rw [hsplit, eventsOf_append]; exact List.mem_append_left _ he
  obtain ⟨wf, hn | ⟨hi, -⟩⟩ := mapInv_of_runFacts (C := C) laws hpid hashes hgen hupto
    ⟨hf.fixedAddressesDiffer, fun tx ix em hm => hf.eachStep tx ix em (hsub _ hm)⟩
    (fun tx ix em hm => sameRent tx ix em (hsub _ hm))
  · have := hn.2 init (by simp)
    rcases init with ⟨b, ev, af⟩
    simp only at this
    subst this
    simp [RunStep.isInitialize] at hinit
  · exact ⟨wf, hi, hrest⟩

/-- **Every map of the split succeeds.** In a code run from a well-formed, initialized state,
    every `transact` instruction and its states, every other step, and the admin changes of
    every segment map into the spec, to the total maps' values. -/
theorem run_maps {d : Deployment} (rent : Nat → U64) (hpid : d.programId ≠ systemProgram)
    (hashes : HashesAgree d) {s sₙ : State} {run : List RunStep} (hrun : CodeRun d s run sₙ)
    (wf : WellFormed d s) (hi : Initialized d s) :
    (∀ t ∈ (splitAtTransacts run).transacts, toInputs? t.tx = some (toInputs t.tx) ∧
      toWorld? d rent t.before = some (toWorld d rent t.before) ∧
      toWorld? d rent t.after = some (toWorld d rent t.after))
    ∧ (∀ x ∈ (splitAtTransacts run).others, toMappedStep? d rent x = some (toMappedStep d rent x))
    ∧ (∀ seg ∈ (splitAtTransacts run).segments,
        adminChangesOf? d seg.between = some (adminChangesOf d seg.between)) := by
  have along := along_initialized hpid hashes hrun wf hi
  have hc := splitAtTransacts_correct_of run
  refine ⟨fun t ht => ?_, fun x hx => ?_, fun seg hseg => ?_⟩
  · obtain ⟨hb, ha, hev⟩ := along t.toRunStep (hc.1 ▸ SplitRun.mem_join_of_mem_transacts ht)
    obtain ⟨hstep, -⟩ := hev
    obtain ⟨-, hcan⟩ := transact_maps hb.1 hstep
    exact ⟨toInputs?_of_canonical t.tx hcan, toWorld?_of_initialized rent hb.1 hb.2,
      toWorld?_of_initialized rent ha.1 ha.2⟩
  · obtain ⟨hb, ha, hev⟩ := along x (hc.1 ▸ SplitRun.mem_join_of_mem_others hx)
    exact toMappedStep?_of rent hb ha hev
  · have hxo : ∀ x ∈ seg.between, x ∈ (splitAtTransacts run).others := fun x hx => by
      simp only [SplitRun.others, List.mem_append, List.mem_flatMap]
      exact Or.inl ⟨seg, hseg, hx⟩
    apply adminChangesOf?_of
    · intro x hx
      obtain ⟨hb, -, hev⟩ := along x (hc.1 ▸ SplitRun.mem_join_of_mem_others (hxo x hx))
      exact toMappedStepKind?_of hb.1 hb.2 hev
    · intro x hx
      exact MappedStep.isBetweenTransacts_of_allowed (others_allowed (rent := rent) hpid hashes
        hrun wf hi x (hc.1 ▸ SplitRun.mem_join_of_mem_others (hxo x hx)) (hc.2 x (hxo x hx)))

/-- The spec run's data, given as the total maps' values, is what the partial maps return, once
    every map of the split succeeds (`run_maps`). -/
theorem split_maps_eq {d : Deployment} {rent : Nat → U64} {run : List RunStep}
    (params : Spec.InitParams) {txs : List Spec.TxInputs} {ws : ℕ → Spec.World}
    {uv : ℕ → Spec.UpdatedValuesBetweenTransacts}
    (hT : ∀ t ∈ (splitAtTransacts run).transacts, toInputs? t.tx = some (toInputs t.tx) ∧
      toWorld? d rent t.before = some (toWorld d rent t.before) ∧
      toWorld? d rent t.after = some (toWorld d rent t.after))
    (hA : ∀ seg ∈ (splitAtTransacts run).segments,
      adminChangesOf? d seg.between = some (adminChangesOf d seg.between))
    (htx : txs = (splitAtTransacts run).specTxs)
    (hws : ws = (splitAtTransacts run).specWorlds d rent params)
    (huv : uv = (splitAtTransacts run).specUpdatedValues d rent params) :
    (splitAtTransacts run).specTxs? = some txs
    ∧ (∀ j, (splitAtTransacts run).specWorlds? d rent params j = some (ws j))
    ∧ (∀ j, (splitAtTransacts run).specUpdatedValues? d rent params j = some (uv j)) := by
  refine ⟨?_, fun j => ?_, fun j => ?_⟩
  · rw [SplitRun.specTxs?_of (fun t ht => (hT t ht).1), htx]
  · rw [SplitRun.specWorlds?_of params (fun t ht => (hT t ht).2.2) j, hws]
  · rw [SplitRun.specUpdatedValues?_of params
      (fun seg hseg => ⟨(hT seg.transact (List.mem_map_of_mem hseg)).2.1, hA seg hseg⟩)
      (fun t ht => (hT t ht).2.2) j, huv]

/-- **Every code run, mapped, is a spec run (proof).** -/
theorem run_sound_of {d : Deployment} {rent : Nat → U64} {s₀ sₙ : State}
    {steps : List RunStep}
    (hpid : d.programId ≠ systemProgram)
    (C : AltBn128Contracts d.crypto.altBn128 G1 G2 GT) (laws : PairingLaws C.e)
    (hashes : HashesAgree d)
    (everyTxAssumptions : TransactAssumptionsInRun d steps) (sameRent : SameRentInRun rent steps)
    (hgen : Genesis d.programId s₀) (hrun : CodeRun d s₀ steps sₙ) :
    withSyscallSpec C in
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
    ∨ AddressCollision d (proofsIn steps) := by
  withSyscallSpec C
  by_cases hc : AddressCollision d (proofsIn steps)
  · exact Or.inr (Or.inr hc)
  have hf := RunFacts.of_assumptions everyTxAssumptions hc
  rcases (mapInv_of_runFacts laws hpid hashes hgen hrun hf sameRent.events).2 with
    ⟨hn, henv⟩ | ⟨_, params, h⟩
  · exact Or.inl ⟨henv, hn⟩
  obtain ⟨preInit, init, run, hs, hpre, hinit, -⟩ := h.split
  obtain ⟨r, htx, hws, huv⟩ := h.exists_mapped hs hpre hinit
  have hsq := transactSquare_of_runFacts laws hpid hashes hgen hrun hf sameRent.events
  have hrun' := hrun; have hf' := hf; have hsr := sameRent.events
  rw [hs] at hrun' hf' hsr
  obtain ⟨wfi, hii, hrest⟩ := after_initialize C laws hpid hashes hgen hrun' hf' hsr hinit
  obtain ⟨hT, hO, hA⟩ := run_maps rent hpid hashes hrest wfi hii
  have hall := others_allowed (rent := rent) hpid hashes hrest wfi hii
  have hcorrect := splitAtTransacts_correct_of run
  have hinRun : ∀ x ∈ run, x ∈ steps := fun x hx => by
    rw [hs]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hx)
  obtain ⟨e1, e2, e3⟩ := split_maps_eq params hT hA htx hws huv
  refine Or.inr (Or.inl ⟨preInit, init, run, params, r, hs, hpre,
    h.initializeStarts hs hinit (toWorld?_of_initialized rent wfi hii), e1, e2, e3,
    fun t ht => ?_, fun x hx => ?_⟩)
  · obtain ⟨h1, h2, h3⟩ := hT t ht
    have hsq' := hsq t.toRunStep (hinRun _ (hcorrect.1 ▸ SplitRun.mem_join_of_mem_transacts ht))
      _ _ _ _ _ _ _ _ rfl
    unfold TransactHolds HoldsMapped
    rw [h1, h2, h3]
    exact hsq'
  · unfold RunStep.AllowedBetweenTransacts
    rw [hO x hx]
    exact hall _ (hcorrect.1 ▸ SplitRun.mem_join_of_mem_others hx) (hcorrect.2 x hx)

end

end Connection

namespace Connection

section
variable [Spec.PoseidonHashes] [Spec.Sha] {G1 G2 GT : Type} [AddCommGroup G1] [Inhabited G2]
  [Module Spec.F G1] [CommGroup GT]

/-- **What the spec proves of all its runs holds of an initialized code run's spec run**
    (`IsSpecRunOf`). -/
theorem mapped_satisfies {d : Deployment} {rent : Nat → U64} {s₀ s : State}
    {steps : List RunStep}
    (hgen : Genesis d.programId s₀) (hrun : CodeRun d s₀ steps s)
    (hpid : d.programId ≠ systemProgram)
    (C : AltBn128Contracts d.crypto.altBn128 G1 G2 GT) (laws : PairingLaws C.e)
    (hashes : HashesAgree d) (runFacts : RunFacts d (eventsOf steps))
    (sameRent : ∀ tx ix em, .program tx ix em ∈ eventsOf steps →
      SameRent rent tx.minimumBalance) (hi : Initialized d s) :
    withSyscallSpec C in
    ∀ (P : ∀ params : Spec.InitParams, Spec.Run (Spec.initWorld params) → Prop),
      (∀ params r, P params r) →
      ∃ (params : Spec.InitParams) (r : Spec.Run (Spec.initWorld params)),
        r.IsSpecRunOf d rent steps ∧ P params r := by
  withSyscallSpec C
  intro P hP
  rcases (mapInv_of_runFacts (C := C) laws hpid hashes hgen hrun runFacts sameRent).2 with
    ⟨hn, -⟩ | ⟨-, params, h⟩
  · obtain ⟨⟨t, ht⟩, -, -⟩ := hi
    exact (hn.1 _ _ ht).elim
  · obtain ⟨preInit, init, run, hs, hpre, hinit, -⟩ := h.split
    obtain ⟨r, htx, hws, huv⟩ := h.exists_mapped hs hpre hinit
    have hrun' := hrun; have hf' := runFacts; have hsr := sameRent
    rw [hs] at hrun' hf' hsr
    obtain ⟨wfi, hii, hrest⟩ := after_initialize C laws hpid hashes hgen hrun' hf' hsr hinit
    obtain ⟨hT, -, hA⟩ := run_maps rent hpid hashes hrest wfi hii
    exact ⟨params, r, ⟨preInit, init, run, hs, hpre,
      h.initializeStarts hs hinit (toWorld?_of_initialized rent wfi hii),
      split_maps_eq params hT hA htx hws huv⟩, hP params r⟩

end

end Connection

namespace Connection

/-! ## Reading the code run's spec run by index (for the example code runs) -/

section
variable [Spec.PoseidonHashes] [Spec.Sha] [Spec.Groups] [AddCommGroup Spec.G1]
  [Module Spec.F Spec.G1] [CommGroup Spec.GT] [Spec.Pairing] [Spec.Deployment]
variable {d : Deployment} {rent : Nat → U64} {steps : List RunStep}
  {params : Spec.InitParams} {r : Spec.Run (Spec.initWorld params)}

omit [Spec.Sha] [Spec.Groups] [AddCommGroup Spec.G1] [Module Spec.F Spec.G1] [CommGroup Spec.GT]
  [Spec.Pairing] [Spec.Deployment] in
/-- The step that starts the spec run is `initialize`. -/
theorem InitializeStarts.isInitialize {step : RunStep}
    (h : InitializeStarts d rent step params) : step.isInitialize = true := by
  have hk := h.kind
  rcases step with ⟨b, ev, af⟩
  cases ev with
  | env => cases hk
  | program txEnv ix em =>
    cases ix <;> simp_all [toMappedStepKind?, RunStep.isInitialize, Option.bind_eq_bind,
      Option.bind_eq_some_iff, Option.map_eq_some_iff]

theorem _root_.Spec.Run.IsSpecRunOf.deployment (h : r.IsSpecRunOf d rent steps) :
    params.deploymentData = toDeploymentData d rent := by
  obtain ⟨_, _, _, -, -, hst, -⟩ := h
  exact hst.deployment

theorem _root_.Spec.Run.IsSpecRunOf.txs_eq (h : r.IsSpecRunOf d rent steps) :
    r.txs = toTxInputs steps := by
  obtain ⟨_, init, _, hs, hpre, hst, htx, -⟩ := h
  exact (SplitRun.specTxs?_eq_some htx).trans (walkData_eq (d := d) (rent := rent) (params := params) init.after hs
    hpre hst.isInitialize).1.symm

theorem _root_.Spec.Run.IsSpecRunOf.updatedValues_eq (h : r.IsSpecRunOf d rent steps)
    (sₙ : State) (j : ℕ) (hj : j < r.txs.length) :
    r.updatedValues j = ⟨(worldBeforeTransact d rent steps sₙ j).balances,
      (worldBeforeTransact d rent steps sₙ j).state.config, adminChangesBefore d steps j⟩ := by
  obtain ⟨_, _, _, hs, hpre, hst, htx, -, huv⟩ := h
  have h := (walkData_eq (d := d) (rent := rent) (params := params) sₙ hs
    hpre hst.isInitialize).2.2.1 j (by rw [← SplitRun.specTxs?_eq_some htx]; exact hj)
  rw [SplitRun.specUpdatedValues?_eq_some (huv j), h]

/-- The spec run's world `j`, up to its last transaction, is the code run's world after its `j`-th
    `transact` instruction (`worldAfterTransacts`). -/
theorem _root_.Spec.Run.IsSpecRunOf.ws_eq (h : r.IsSpecRunOf d rent steps) (j : ℕ)
    (hj : j ≤ r.txs.length) :
    r.ws j = worldAfterTransacts d rent (Spec.initWorld params) steps j := by
  obtain ⟨_, init, _, hs, hpre, hst, htx, hws, -⟩ := h
  have h := (walkData_eq (d := d) (rent := rent) (params := params) init.after hs
    hpre hst.isInitialize).2.1 j (by rw [← SplitRun.specTxs?_eq_some htx]; exact hj)
  rw [SplitRun.specWorlds?_eq_some (hws j), h]

end

end Connection
