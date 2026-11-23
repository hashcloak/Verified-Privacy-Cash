import Connection.Proofs.Run
open Aeneas Aeneas.Std Result PrivacyCash.Model

/-! # Proofs: a code run, mapped into the spec, follows the spec's rules for a run

NOT FOR REVIEW: the statement is `run_connection` (`Connection/ConnectionTheorems.lean`). The proof
walks over the code run one step at a time and keeps `MapsToSpecRun` for the steps so far. Before
`initialize`, only outside actions succeed. `initialize` starts the spec run. Each `transact`
instruction is `transact_connection_pf` and opens a new stretch. Admin instructions and outside
actions extend the current stretch by an allowed change.
-/

namespace Connection

/-! ## `transact` steps and stretches, one step at a time -/

theorem filter_isTransact_snoc (steps : List RunStep) (x : RunStep) :
    List.filter RunStep.isTransact (steps ++ [x]) =
      List.filter RunStep.isTransact steps ++ (if x.isTransact then [x] else []) := by
  rw [List.filter_append]
  cases h : x.isTransact <;> simp [h]

/-- Adds `x` to the last list of `L`. -/
def appendLast {α : Type} : List (List α) → α → List (List α)
  | [], x => [[x]]
  | [g], x => [g ++ [x]]
  | g :: g' :: gs, x => g :: appendLast (g' :: gs) x

theorem stretchesOf_cons (y : RunStep) (l : List RunStep) :
    stepsBetweenTransacts (y :: l) =
      if y.isTransact then [] :: stepsBetweenTransacts l
      else match stepsBetweenTransacts l with
        | first :: others => (y :: first) :: others
        | [] => [[y]] := rfl

theorem stretchesOf_ne_nil (steps : List RunStep) : stepsBetweenTransacts steps ≠ [] := by
  cases steps with
  | nil => simp [stepsBetweenTransacts]
  | cons y l =>
    rw [stretchesOf_cons]
    split
    · simp
    · split <;> simp

theorem stretchesOf_length (steps : List RunStep) :
    (stepsBetweenTransacts steps).length = (List.filter RunStep.isTransact steps).length + 1 := by
  induction steps with
  | nil => rfl
  | cons y l ih =>
    rw [stretchesOf_cons]
    by_cases hy : y.isTransact
    · simp [hy, ih]
    · have hT : List.filter RunStep.isTransact (y :: l) = List.filter RunStep.isTransact l := by simp [hy]
      rw [hT, if_neg hy]
      obtain ⟨g, gs, hgs⟩ := List.exists_cons_of_ne_nil (stretchesOf_ne_nil l)
      rw [hgs] at ih ⊢
      simpa using ih

theorem stretchesOf_snoc_transact (l : List RunStep) (x : RunStep) (hx : x.isTransact) :
    stepsBetweenTransacts (l ++ [x]) = stepsBetweenTransacts l ++ [[]] := by
  induction l with
  | nil => simp [stepsBetweenTransacts, hx]
  | cons y l ih =>
    rw [List.cons_append, stretchesOf_cons, stretchesOf_cons, ih]
    by_cases hy : y.isTransact
    · simp [hy]
    · rw [if_neg hy, if_neg hy]
      obtain ⟨g, gs, hgs⟩ := List.exists_cons_of_ne_nil (stretchesOf_ne_nil l)
      rw [hgs]
      rfl

theorem stretchesOf_snoc_other (l : List RunStep) (x : RunStep) (hx : x.isTransact = false) :
    stepsBetweenTransacts (l ++ [x]) = appendLast (stepsBetweenTransacts l) x := by
  induction l with
  | nil => simp [stepsBetweenTransacts, hx, appendLast]
  | cons y l ih =>
    rw [List.cons_append, stretchesOf_cons, stretchesOf_cons, ih]
    obtain ⟨g, gs, hgs⟩ := List.exists_cons_of_ne_nil (stretchesOf_ne_nil l)
    rw [hgs]
    by_cases hy : y.isTransact
    · simp only [hy, if_true]
      rfl
    · simp only [hy, Bool.false_eq_true, if_false]
      cases gs with
      | nil => simp [appendLast]
      | cons h t => rfl

theorem appendLast_getElem?_lt {α : Type} (L : List (List α)) (x : α) (j : ℕ)
    (hj : j + 1 < L.length) : (appendLast L x)[j]? = L[j]? := by
  induction L generalizing j with
  | nil => simp at hj
  | cons g gs ih =>
    cases gs with
    | nil => simp at hj
    | cons g' gs =>
      cases j with
      | zero => rfl
      | succ j =>
        show (appendLast (g' :: gs) x)[j]? = (g' :: gs)[j]?
        exact ih j (by simp at hj ⊢; omega)

theorem appendLast_getElem?_last {α : Type} (L : List (List α)) (x : α) (hL : L ≠ []) :
    (appendLast L x)[L.length - 1]? = L[L.length - 1]?.map (· ++ [x]) := by
  induction L with
  | nil => exact absurd rfl hL
  | cons g gs ih =>
    cases gs with
    | nil => rfl
    | cons g' gs =>
      show (appendLast (g' :: gs) x)[gs.length]? = (g' :: gs)[gs.length]?.map (· ++ [x])
      simpa using ih (by simp)

theorem adminChangesBefore_snoc_transact (d : Deployment) (l : List RunStep) (x : RunStep)
    (hx : x.isTransact) (j : ℕ) (hj : j ≤ (List.filter RunStep.isTransact l).length) :
    adminChangesBefore d (l ++ [x]) j = adminChangesBefore d l j := by
  unfold adminChangesBefore
  rw [stretchesOf_snoc_transact l x hx,
    List.getElem?_append_left (by rw [stretchesOf_length]; omega)]

theorem adminChangesBefore_snoc_transact_new (d : Deployment) (l : List RunStep) (x : RunStep)
    (hx : x.isTransact) :
    adminChangesBefore d (l ++ [x]) ((List.filter RunStep.isTransact l).length + 1) = [] := by
  unfold adminChangesBefore
  rw [stretchesOf_snoc_transact l x hx, List.getElem?_append_right (by rw [stretchesOf_length])]
  simp [stretchesOf_length, adminChanges]

theorem adminChangesBefore_snoc_other_lt (d : Deployment) (l : List RunStep) (x : RunStep)
    (hx : x.isTransact = false) (j : ℕ) (hj : j < (List.filter RunStep.isTransact l).length) :
    adminChangesBefore d (l ++ [x]) j = adminChangesBefore d l j := by
  unfold adminChangesBefore
  rw [stretchesOf_snoc_other l x hx,
    appendLast_getElem?_lt _ _ _ (by rw [stretchesOf_length]; omega)]

theorem adminChangesBefore_snoc_other_last (d : Deployment) (l : List RunStep) (x : RunStep)
    (hx : x.isTransact = false) :
    adminChangesBefore d (l ++ [x]) (List.filter RunStep.isTransact l).length =
      adminChangesBefore d l (List.filter RunStep.isTransact l).length ++ adminChanges d [x] := by
  unfold adminChangesBefore
  have hlen : (List.filter RunStep.isTransact l).length = (stepsBetweenTransacts l).length - 1 := by
    rw [stretchesOf_length]; rfl
  rw [stretchesOf_snoc_other l x hx, hlen,
    appendLast_getElem?_last _ _ (stretchesOf_ne_nil l)]
  have : (stepsBetweenTransacts l).length - 1 < (stepsBetweenTransacts l).length := by
    have := stretchesOf_ne_nil l
    have : 0 < (stepsBetweenTransacts l).length := List.length_pos_iff.mpr this
    omega
  rw [List.getElem?_eq_getElem this]
  simp [adminChanges_append]

/-- With no `transact` instruction, the whole code run is one stretch. -/
theorem stretchesOf_of_no_transact (l : List RunStep) (h : ∀ y ∈ l, y.isTransact = false) :
    stepsBetweenTransacts l = [l] := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    rw [stretchesOf_cons, if_neg (by simp [h y (by simp)]),
      ih (fun z hz => h z (by simp [hz]))]

/-! ## Several steps without a `transact` instruction -/

theorem filter_isTransact_append_others (l more : List RunStep)
    (hm : ∀ x ∈ more, x.isTransact = false) :
    List.filter RunStep.isTransact (l ++ more) = List.filter RunStep.isTransact l := by
  rw [List.filter_append, (List.filter_eq_nil_iff (l := more)).mpr (fun x hx => by simp [hm x hx]),
    List.append_nil]

theorem adminChangesBefore_append_others (d : Deployment) (l : List RunStep) :
    ∀ more : List RunStep, (∀ x ∈ more, x.isTransact = false) →
      (∀ j < (List.filter RunStep.isTransact l).length, adminChangesBefore d (l ++ more) j = adminChangesBefore d l j) ∧
      adminChangesBefore d (l ++ more) (List.filter RunStep.isTransact l).length =
        adminChangesBefore d l (List.filter RunStep.isTransact l).length ++ adminChanges d more := by
  intro more
  induction more using List.reverseRecOn with
  | nil => intro _; simp [adminChanges]
  | append_singleton m y ih =>
    intro hm
    have hm' : ∀ x ∈ m, x.isTransact = false := fun x hx => hm x (by simp [hx])
    have hy : y.isTransact = false := hm y (by simp)
    obtain ⟨ih1, ih2⟩ := ih hm'
    have hT := filter_isTransact_append_others l m hm'
    rw [← List.append_assoc]
    refine ⟨fun j hj => ?_, ?_⟩
    · rw [adminChangesBefore_snoc_other_lt d (l ++ m) y hy j (by rw [hT]; exact hj), ih1 j hj]
    · have := adminChangesBefore_snoc_other_last d (l ++ m) y hy
      rw [hT] at this
      rw [this, ih2, adminChanges_append, List.append_assoc]

theorem stretchEnd_append_others_lt (d : Deployment) (rent : Nat → U64) (l more : List RunStep)
    (s s' : State) (hm : ∀ x ∈ more, x.isTransact = false) (j : ℕ)
    (hj : j < (List.filter RunStep.isTransact l).length) :
    worldBeforeTransact d rent (l ++ more) s' j = worldBeforeTransact d rent l s j := by
  simp only [worldBeforeTransact, filter_isTransact_append_others l more hm, List.getElem?_eq_getElem hj]

theorem stretchEnd_append_others_last (d : Deployment) (rent : Nat → U64) (l more : List RunStep)
    (s' : State) (hm : ∀ x ∈ more, x.isTransact = false) :
    worldBeforeTransact d rent (l ++ more) s' (List.filter RunStep.isTransact l).length = toWorld d rent s' := by
  simp [worldBeforeTransact, filter_isTransact_append_others l more hm]

theorem specWorld_append_others [Spec.PoseidonHashes] (d : Deployment) (rent : Nat → U64)
    (params : Spec.InitParams) (l more : List RunStep) (hm : ∀ x ∈ more, x.isTransact = false) :
    worldAfterTransacts d rent (Spec.initWorld params) (l ++ more) = worldAfterTransacts d rent (Spec.initWorld params) l := by
  funext j
  cases j with
  | zero => rfl
  | succ k => simp only [worldAfterTransacts, filter_isTransact_append_others l more hm]

/-! ## Worlds, one step at a time -/

section
variable [Spec.PoseidonHashes]

theorem specWorld_snoc (d : Deployment) (rent : Nat → U64) (params : Spec.InitParams)
    (l : List RunStep) (x : RunStep) (j : ℕ) (hj : j ≤ (List.filter RunStep.isTransact l).length) :
    worldAfterTransacts d rent (Spec.initWorld params) (l ++ [x]) j = worldAfterTransacts d rent (Spec.initWorld params) l j := by
  cases j with
  | zero => rfl
  | succ k =>
    simp only [worldAfterTransacts, filter_isTransact_snoc,
      List.getElem?_append_left (show k < (List.filter RunStep.isTransact l).length by omega)]

theorem specWorld_snoc_new (d : Deployment) (rent : Nat → U64) (params : Spec.InitParams)
    (l : List RunStep) (x : RunStep) (hx : x.isTransact) :
    worldAfterTransacts d rent (Spec.initWorld params) (l ++ [x]) ((List.filter RunStep.isTransact l).length + 1) = toWorld d rent x.after := by
  simp [worldAfterTransacts, hx]

end

theorem stretchEnd_snoc_lt (d : Deployment) (rent : Nat → U64) (l : List RunStep) (x : RunStep)
    (s s' : State) (j : ℕ) (hj : j < (List.filter RunStep.isTransact l).length) :
    worldBeforeTransact d rent (l ++ [x]) s' j = worldBeforeTransact d rent l s j := by
  simp only [worldBeforeTransact, filter_isTransact_snoc, List.getElem?_append_left hj,
    List.getElem?_eq_getElem hj]

theorem stretchEnd_last (d : Deployment) (rent : Nat → U64) (l : List RunStep) (s : State) :
    worldBeforeTransact d rent l s (List.filter RunStep.isTransact l).length = toWorld d rent s := by
  simp [worldBeforeTransact]

theorem stretchEnd_snoc_other (d : Deployment) (rent : Nat → U64) (l : List RunStep)
    (x : RunStep) (s' : State) (hx : x.isTransact = false) :
    worldBeforeTransact d rent (l ++ [x]) s' (List.filter RunStep.isTransact l).length = toWorld d rent s' := by
  simp [worldBeforeTransact, hx]

theorem stretchEnd_snoc_transact (d : Deployment) (rent : Nat → U64) (l : List RunStep)
    (x : RunStep) (s' : State) (hx : x.isTransact) :
    worldBeforeTransact d rent (l ++ [x]) s' (List.filter RunStep.isTransact l).length = toWorld d rent x.before := by
  simp [worldBeforeTransact, hx]

theorem stretchEnd_snoc_transact_new (d : Deployment) (rent : Nat → U64) (l : List RunStep)
    (x : RunStep) (s' : State) (hx : x.isTransact) :
    worldBeforeTransact d rent (l ++ [x]) s' ((List.filter RunStep.isTransact l).length + 1) = toWorld d rent s' := by
  simp [worldBeforeTransact, hx]

/-! ## `MapsToSpecRun`, one step at a time -/

section
variable [Spec.PoseidonHashes] [Spec.Sha] [Spec.Groups] [AddCommGroup Spec.G1]
  [Module Spec.F Spec.G1] [CommGroup Spec.GT] [Spec.Pairing] [Spec.Deployment]

/-- `InitializeMatches d rent params txEnv a after`: the `initialize` instruction (accounts `a`,
    environment `txEnv`, chain state `after` right after it), mapped into the spec, is the spec's
    start `params`, and its start world is `initWorld params`. -/
structure InitializeMatches (d : Deployment) (rent : Nat → U64) (params : Spec.InitParams)
    (txEnv : TxEnv) (a : InitializeAccounts) (after : State) : Prop where
  data : params.data = toInitParamsData d rent txEnv a after
  start : startWorldOf d rent after = Spec.initWorld params

/-- `AllowedBetweenTransacts w chs w'`: world `w'` follows world `w` by a change the spec allows
    between spec transactions, which made the admin changes `chs`. That is, `w'` is `w` with new
    balances and config (`withUpdatedValues`), and these are allowed (`Allowed`). -/
def AllowedBetweenTransacts (w : Spec.World) (chs : List Spec.AdminChange) (w' : Spec.World) :
    Prop :=
  let b : Spec.UpdatedValuesBetweenTransacts := ⟨w'.balances, w'.state.config, chs⟩
  b.Allowed w ∧ w' = w.withUpdatedValues b

/-- `MapsToSpecRun d rent steps sₙ params`: the invariant of the walk over a code run. Mapped into
    the spec by `toWorld`, the code run `steps` ending in `sₙ` follows the rules of a spec run from
    `initWorld params`: this deployment, one `initialize` instruction that starts it
    (`InitializeMatches`), the spec's `transact` around every `transact` instruction, and an
    allowed change between them (and after the last). `MapsToSpecRun.toSpecRunData_eq` and
    `MapsToSpecRun.exists_mappedRun` turn it into the conclusion of `run_connection`. -/
structure MapsToSpecRun (d : Deployment) (rent : Nat → U64) (steps : List RunStep)
    (sₙ : State) (params : Spec.InitParams) : Prop where
  deployment : params.deploymentData = toDeploymentData d rent
  initializeOnce : (steps.filter RunStep.isInitialize).length = 1
  start : ∀ step ∈ steps, ∀ txEnv a emitted,
    step.event = .program txEnv (.initialize a) emitted →
    InitializeMatches d rent params txEnv a step.after
  transactInstructions : ∀ step ∈ steps, ∀ txEnv accounts proof ext fee out1 out2 emitted,
    step.event = .program txEnv (.transact accounts proof ext fee out1 out2) emitted →
      Spec.transact (toInputs ⟨txEnv.toTxContext, accounts, ⟨proof, ext, fee, out1, out2⟩⟩)
        (toWorld d rent step.before) (toWorld d rent step.after)
  betweenTransacts : ∀ j ≤ (List.filter RunStep.isTransact steps).length,
    AllowedBetweenTransacts (worldAfterTransacts d rent (Spec.initWorld params) steps j)
      (adminChangesBefore d steps j)
      (worldBeforeTransact d rent steps sₙ j)

omit [Spec.PoseidonHashes] [Spec.Sha] [Spec.Groups] [AddCommGroup Spec.G1]
  [Module Spec.F Spec.G1] [CommGroup Spec.GT] [Spec.Pairing] [Spec.Deployment] in
/-- Two allowed changes in a row are one allowed change, with both lists of admin changes. -/
theorem AllowedBetweenTransacts.trans {w w' w'' : Spec.World} {chs chs' : List Spec.AdminChange}
    (h : AllowedBetweenTransacts w chs w') (h' : AllowedBetweenTransacts w' chs' w'') :
    AllowedBetweenTransacts w (chs ++ chs') w'' := by
  obtain ⟨ha, hw⟩ := h
  obtain ⟨ha', hw'⟩ := h'
  have hA := Spec.UpdatedValuesBetweenTransacts.Allowed.trans ha (hw ▸ ha')
  refine ⟨hA, ?_⟩
  rw [hw']
  conv_lhs => rw [hw]
  rfl

omit [Spec.PoseidonHashes] [Spec.Sha] [Spec.Groups] [AddCommGroup Spec.G1]
  [Module Spec.F Spec.G1] [CommGroup Spec.GT] [Spec.Pairing] [Spec.Deployment] in
/-- No change is an allowed change. -/
theorem AllowedBetweenTransacts.refl (d : Deployment) (rent : Nat → U64) (s : State) :
    AllowedBetweenTransacts (toWorld d rent s) [] (toWorld d rent s) :=
  ⟨Spec.UpdatedValuesBetweenTransacts.Allowed.self _ (toWorld_fit d rent s),
    (Spec.World.withUpdatedValues_self _).symm⟩

/-- A step that is neither `initialize` nor `transact` and whose change is allowed extends the
    last stretch. -/
theorem MapsToSpecRun.snoc_other {d : Deployment} {rent : Nat → U64} {l : List RunStep}
    {s s' : State} {params : Spec.InitParams} {x : RunStep}
    (h : MapsToSpecRun d rent l s params)
    (hinit : x.isInitialize = false) (hx : x.isTransact = false)
    (hchange : AllowedBetweenTransacts (toWorld d rent s) (adminChanges d [x]) (toWorld d rent s')) :
    MapsToSpecRun d rent (l ++ [x]) s' params where
  deployment := h.deployment
  initializeOnce := by rw [List.filter_append]; simpa [hinit] using h.initializeOnce
  start := by
    intro step hmem txEnv a em he
    rcases List.mem_append.mp hmem with hmem | hmem
    · exact h.start step hmem txEnv a em he
    · rw [List.mem_singleton.mp hmem] at he
      simp [RunStep.isInitialize, he] at hinit
  transactInstructions := by
    intro step hmem txEnv a proof ext fee out1 out2 em he
    rcases List.mem_append.mp hmem with hmem | hmem
    · exact h.transactInstructions step hmem txEnv a proof ext fee out1 out2 em he
    · rw [List.mem_singleton.mp hmem] at he
      simp [RunStep.isTransact, he] at hx
  betweenTransacts := by
    intro j hj
    rw [filter_isTransact_snoc, if_neg (by simp [hx]), List.append_nil] at hj
    rw [specWorld_snoc d rent params l x j hj]
    rcases Nat.lt_or_ge j (List.filter RunStep.isTransact l).length with hlt | hge
    · rw [adminChangesBefore_snoc_other_lt d l x hx j hlt, stretchEnd_snoc_lt d rent l x s s' j hlt]
      exact h.betweenTransacts j hj
    · obtain rfl : j = (List.filter RunStep.isTransact l).length := by omega
      rw [adminChangesBefore_snoc_other_last d l x hx, stretchEnd_snoc_other d rent l x s' hx]
      have hold := h.betweenTransacts _ le_rfl
      rw [stretchEnd_last] at hold
      exact hold.trans hchange

/-- A `transact` step whose square holds closes the last stretch and opens a new one. -/
theorem MapsToSpecRun.snoc_transact {d : Deployment} {rent : Nat → U64} {l : List RunStep}
    {params : Spec.InitParams} {x : RunStep}
    (h : MapsToSpecRun d rent l x.before params)
    (hinit : x.isInitialize = false) (hx : x.isTransact)
    (hsquare : ∀ txEnv a proof ext fee out1 out2 em,
      x.event = .program txEnv (.transact a proof ext fee out1 out2) em →
        Spec.transact (toInputs ⟨txEnv.toTxContext, a, ⟨proof, ext, fee, out1, out2⟩⟩)
          (toWorld d rent x.before) (toWorld d rent x.after)) :
    MapsToSpecRun d rent (l ++ [x]) x.after params where
  deployment := h.deployment
  initializeOnce := by rw [List.filter_append]; simpa [hinit] using h.initializeOnce
  start := by
    intro step hmem txEnv a em he
    rcases List.mem_append.mp hmem with hmem | hmem
    · exact h.start step hmem txEnv a em he
    · rw [List.mem_singleton.mp hmem] at he
      simp [RunStep.isInitialize, he] at hinit
  transactInstructions := by
    intro step hmem txEnv a proof ext fee out1 out2 em he
    rcases List.mem_append.mp hmem with hmem | hmem
    · exact h.transactInstructions step hmem txEnv a proof ext fee out1 out2 em he
    · rw [List.mem_singleton.mp hmem] at he ⊢
      exact hsquare txEnv a proof ext fee out1 out2 em he
  betweenTransacts := by
    intro j hj
    rw [filter_isTransact_snoc, if_pos hx, List.length_append, List.length_singleton] at hj
    rcases Nat.lt_or_ge j ((List.filter RunStep.isTransact l).length + 1) with hlt | hge
    · rw [specWorld_snoc d rent params l x j (by omega)]
      rw [adminChangesBefore_snoc_transact d l x hx j (by omega)]
      rcases Nat.lt_or_ge j (List.filter RunStep.isTransact l).length with hlt' | hge'
      · rw [stretchEnd_snoc_lt d rent l x x.before x.after j hlt']
        exact h.betweenTransacts j (by omega)
      · obtain rfl : j = (List.filter RunStep.isTransact l).length := by omega
        rw [stretchEnd_snoc_transact d rent l x x.after hx]
        have hold := h.betweenTransacts _ le_rfl
        rwa [stretchEnd_last] at hold
    · obtain rfl : j = (List.filter RunStep.isTransact l).length + 1 := by omega
      rw [specWorld_snoc_new d rent params l x hx,
        adminChangesBefore_snoc_transact_new d l x hx, stretchEnd_snoc_transact_new d rent l x x.after hx]
      exact AllowedBetweenTransacts.refl d rent x.after

/-- Steps that are neither `initialize` nor `transact`, with an allowed change overall, extend
    the last stretch. -/
theorem MapsToSpecRun.append_others {d : Deployment} {rent : Nat → U64} {l more : List RunStep}
    {s s' : State} {params : Spec.InitParams}
    (h : MapsToSpecRun d rent l s params)
    (hmore : ∀ x ∈ more, x.isTransact = false ∧ x.isInitialize = false)
    (hchange : AllowedBetweenTransacts (toWorld d rent s) (adminChanges d more) (toWorld d rent s')) :
    MapsToSpecRun d rent (l ++ more) s' params where
  deployment := h.deployment
  initializeOnce := by
    rw [List.filter_append,
      (List.filter_eq_nil_iff (l := more)).mpr (fun x hx => by simp [(hmore x hx).2]), List.append_nil]
    exact h.initializeOnce
  start := by
    intro step hmem txEnv a em he
    rcases List.mem_append.mp hmem with hmem | hmem
    · exact h.start step hmem txEnv a em he
    · have := (hmore step hmem).2
      simp [RunStep.isInitialize, he] at this
  transactInstructions := by
    intro step hmem txEnv a proof ext fee out1 out2 em he
    rcases List.mem_append.mp hmem with hmem | hmem
    · exact h.transactInstructions step hmem txEnv a proof ext fee out1 out2 em he
    · have := (hmore step hmem).1
      simp [RunStep.isTransact, he] at this
  betweenTransacts := by
    have hm : ∀ x ∈ more, x.isTransact = false := fun x hx => (hmore x hx).1
    have hT := filter_isTransact_append_others l more hm
    obtain ⟨hlt, hlast⟩ := adminChangesBefore_append_others d l more hm
    intro j hj
    rw [hT] at hj
    rw [specWorld_append_others d rent params l more hm]
    rcases Nat.lt_or_ge j (List.filter RunStep.isTransact l).length with hj' | hj'
    · rw [hlt j hj', stretchEnd_append_others_lt d rent l more s s' hm j hj']
      exact h.betweenTransacts j hj
    · obtain rfl : j = (List.filter RunStep.isTransact l).length := by omega
      rw [hlast, stretchEnd_append_others_last d rent l more s' hm]
      have hold := h.betweenTransacts _ le_rfl
      rw [stretchEnd_last] at hold
      exact hold.trans hchange

omit [Spec.Sha] [Spec.Groups] [AddCommGroup Spec.G1]
  [Module Spec.F Spec.G1] [CommGroup Spec.GT] [Spec.Pairing] [Spec.Deployment] in
/-- The spec run's start world, from the chain state `s` right after `initialize`, is
    `initWorld params` if the state is the spec's initial one and every balance other than those
    of the three accounts `initialize` creates is the spec's. -/
theorem startWorldOf_eq {d : Deployment} {rent : Nat → U64} {s : State}
    {params : Spec.InitParams} (hdep : params.deploymentData = toDeploymentData d rent)
    (hst : (toWorld d rent s).state = (Spec.initWorld params).state)
    (hb : ∀ x, x ≠ params.pool → x ≠ params.configAccount → x ≠ params.treeAccount →
      (toWorld d rent s).balances x = params.balances x) :
    startWorldOf d rent s = Spec.initWorld params := by
  rw [deployment_pool hdep, deployment_configAccount hdep, deployment_treeAccount hdep] at hb
  simp only [startWorldOf, toDeploymentData, Spec.initWorld]
  congr 1
  all_goals first
    | exact hst
    | (rw [deployment_rentExemptMin hdep]; rfl)
    | (rw [deployment_nullifierRent hdep]; rfl)
    | (rw [deployment_pool hdep, deployment_configAccount hdep, deployment_treeAccount hdep,
          deployment_treeRent hdep, deployment_configRent hdep, deployment_rentExemptMin hdep]
       funext x
       simp only [Function.update_apply]
       split_ifs <;> first | rfl | exact hb x ‹_› ‹_› ‹_›)

omit [Spec.Sha] [Spec.Groups] [AddCommGroup Spec.G1]
  [Module Spec.F Spec.G1] [CommGroup Spec.GT] [Spec.Pairing] [Spec.Deployment] in
/-- What `init_between` gives is `InitializeMatches`. -/
theorem initializeMatches_of {d : Deployment} {rent : Nat → U64} {s' : State} {tx : TxEnv}
    {a : InitializeAccounts} {params : Spec.InitParams}
    (hdep : params.deploymentData = toDeploymentData d rent)
    (hinit : params.initializer = toPubkey a.authority)
    (hsigners : params.signers = tx.signers.map toPubkey)
    (hcfg : params.cfg = (toWorld d rent s').state.config)
    (hbal : params.balances = (toWorld d rent s').balances)
    (heq : toWorld d rent s' = (Spec.initWorld params).withUpdatedValues
      (Spec.UpdatedValuesBetweenTransacts.unchanged (toWorld d rent s'))) :
    InitializeMatches d rent params tx a s' where
  data := by
    simp only [Spec.InitParams.data, toInitParamsData, hdep, hcfg, hinit, hsigners]
  start := by
    refine startWorldOf_eq hdep ?_ (fun x _ _ _ => by rw [hbal])
    have h1 := congrArg Spec.World.state heq
    rw [h1]
    show { (Spec.initWorld params).state with config := (toWorld d rent s').state.config } = _
    rw [← hcfg]
    rfl

end

/-! ## The walk over the code run -/

theorem toTxInputs_of_env {steps : List RunStep}
    (h : ∀ step ∈ steps, step.event = .env) : toTxInputs steps = [] := by
  unfold toTxInputs
  rw [List.filterMap_eq_nil_iff]
  intro st hst
  simp [h st hst]

section
variable [Spec.PoseidonHashes] [Spec.Sha] {G1 G2 GT : Type} [AddCommGroup G1] [Inhabited G2]
  [Module Spec.F G1] [CommGroup GT]

/-- What the walk keeps after each prefix of the code run: the chain is well formed, and either
    the program is not initialized and only outside actions happened, or the prefix, mapped into
    the spec, follows the rules of a spec run. -/
def MapInv (d : Deployment) (rent : Nat → U64) (C : AltBn128Contracts d.crypto.altBn128 G1 G2 GT)
    (steps : List RunStep) (s : State) : Prop :=
  WellFormed d s ∧
    ((NoProgramAccounts d s ∧ ∀ step ∈ steps, step.event = .env) ∨
      (Initialized d s ∧ withSyscallSpec C in ∃ params, MapsToSpecRun d rent steps s params))

/-- `TransactSquare d rent C x`: if step `x` is a `transact` instruction, the spec's `transact` holds
    between the worlds right before and right after it. -/
def TransactSquare (d : Deployment) (rent : Nat → U64)
    (C : AltBn128Contracts d.crypto.altBn128 G1 G2 GT) (x : RunStep) : Prop :=
  withSyscallSpec C in
  ∀ txEnv a proof ext fee out1 out2 em,
    x.event = .program txEnv (.transact a proof ext fee out1 out2) em →
      Spec.transact (toInputs ⟨txEnv.toTxContext, a, ⟨proof, ext, fee, out1, out2⟩⟩)
        (toWorld d rent x.before) (toWorld d rent x.after)

/-- **One step of the walk.** -/
theorem mapInv_snoc {d : Deployment} {rent : Nat → U64}
    {C : AltBn128Contracts d.crypto.altBn128 G1 G2 GT}
    (hpid : d.programId ≠ systemProgram) (hashes : HashesAgree d)
    (hdist : d.treeAddress ≠ d.poolAddress ∧ d.treeAddress ≠ d.configAddress ∧
      d.poolAddress ≠ d.configAddress)
    {pre : List RunStep} {x : RunStep} (hinv : MapInv d rent C pre x.before)
    (hev : EventStep d x.before x.event x.after)
    (hrent : ∀ tx ix em, x.event = .program tx ix em → SameRent rent tx.minimumBalance)
    (hsquare : TransactSquare d rent C x) :
    MapInv d rent C (pre ++ [x]) x.after := by
  rcases x with ⟨s, e, s'⟩
  obtain ⟨wf, hn | ⟨hi, hr⟩⟩ := hinv
  · -- not initialized yet
    cases e with
    | env =>
      exact ⟨wf_envStep wf hev, Or.inl ⟨env_noProgramAccounts hev hn.1, fun st hst => by
        rcases List.mem_append.mp hst with h | h
        · exact hn.2 st h
        · rw [List.mem_singleton.mp h]⟩⟩
    | program tx ix em =>
      obtain ⟨hstep, hrentPos⟩ := hev
      have hR := hrent tx ix em rfl
      have wf' := wf_step hashes.poseidon_canonical hashes.zeroBytes_canonical wf hstep
      obtain ⟨a, rfl⟩ := noProgram_step hn.1 hstep
      obtain ⟨s₁, h1, h2⟩ := PrivacyCash.Model.Except.bind_ok hstep
      cases h2
      obtain ⟨hi', params, hdep, hp5, hp6, hp7, hp8, heq, ha⟩ := init_between hdist hpid hR
        (fun n => hrentPos rent hR n) hn.1.2.2.2 hashes.zeroBytes_agree h1
      refine ⟨wf', Or.inr ⟨hi', ?_⟩⟩
      withSyscallSpec C
      have hnoT : ∀ st ∈ pre ++ [⟨s, .program tx (.initialize a) [], s'⟩], st.isTransact = false := by
        intro st hst
        rcases List.mem_append.mp hst with h | h
        · simp [RunStep.isTransact, hn.2 st h]
        · rw [List.mem_singleton.mp h]; rfl
      have hT : List.filter RunStep.isTransact (pre ++ [⟨s, .program tx (.initialize a) [], s'⟩]) = [] :=
        List.filter_eq_nil_iff.mpr (fun st hst => by simp [hnoT st hst])
      refine ⟨params, ⟨hdep, ?_, ?_, ?_, ?_⟩⟩
      · rw [List.filter_append, List.filter_eq_nil_iff.mpr
          (fun st hst => by simp [RunStep.isInitialize, hn.2 st hst])]
        rfl
      · intro st hst txEnv' a' em' he
        rcases List.mem_append.mp hst with h | h
        · rw [hn.2 st h] at he; cases he
        · obtain rfl := List.mem_singleton.mp h
          simp only [Event.program.injEq, Instruction.initialize.injEq] at he
          obtain ⟨rfl, rfl, -⟩ := he
          exact initializeMatches_of hdep hp5 hp6 hp7 hp8 heq
      · intro st hst txEnv' a' p' e' f' o1 o2 em' he
        rcases List.mem_append.mp hst with h | h
        · rw [hn.2 st h] at he; cases he
        · rw [List.mem_singleton.mp h] at he
          simp at he
      · intro j hj
        rw [hT] at hj
        obtain rfl : j = 0 := by simpa using hj
        have hS := stretchesOf_of_no_transact _ hnoT
        have hAdm : adminChanges d (pre ++ [⟨s, .program tx (.initialize a) [], s'⟩]) = [] := by
          have hpreAdm : adminChanges d pre = [] := by
            unfold adminChanges
            rw [List.filterMap_eq_nil_iff]
            intro st hst
            simp [hn.2 st hst]
          rw [adminChanges_append, hpreAdm]
          rfl
        show AllowedBetweenTransacts (Spec.initWorld params)
          (adminChanges d ((stepsBetweenTransacts (pre ++ [⟨s, .program tx (.initialize a) [], s'⟩]))[0]?.getD []))
          (worldBeforeTransact d rent (pre ++ [⟨s, .program tx (.initialize a) [], s'⟩]) s' 0)
        rw [hS]
        simp only [List.getElem?_cons_zero, Option.getD_some, hAdm, worldBeforeTransact, hT,
          List.getElem?_nil]
        exact ⟨ha, heq⟩
  · -- initialized
    cases e with
    | env =>
      obtain ⟨hw, ha⟩ := env_between (rent := rent) hev hi
      refine ⟨wf_envStep wf hev, Or.inr ⟨env_initialized hev hi, ?_⟩⟩
      withSyscallSpec C
      obtain ⟨params, hp⟩ := hr
      exact ⟨params, hp.snoc_other rfl rfl ⟨ha, hw⟩⟩
    | program tx ix em =>
      obtain ⟨hstep, hrentPos⟩ := hev
      have wf' := wf_step hashes.poseidon_canonical hashes.zeroBytes_canonical wf hstep
      cases ix with
      | «initialize» a => exact (initialized_no_initialize hpid hi hstep).elim
      | updateDepositLimit a l =>
        obtain ⟨s₁, h1, h2⟩ := PrivacyCash.Model.Except.bind_ok hstep
        cases h2
        obtain ⟨hi', hw, ha⟩ := udl_between (rent := rent) wf hi h1
        refine ⟨wf', Or.inr ⟨hi', ?_⟩⟩
        withSyscallSpec C
        obtain ⟨params, hp⟩ := hr
        exact ⟨params, hp.snoc_other rfl rfl ⟨ha, hw⟩⟩
      | updateGlobalConfig a dep wd m =>
        obtain ⟨s₁, h1, h2⟩ := PrivacyCash.Model.Except.bind_ok hstep
        cases h2
        obtain ⟨hi', hw, ha⟩ := ugc_between (rent := rent) wf hi h1
        refine ⟨wf', Or.inr ⟨hi', ?_⟩⟩
        withSyscallSpec C
        obtain ⟨params, hp⟩ := hr
        exact ⟨params, hp.snoc_other rfl rfl ⟨ha, hw⟩⟩
      | transact a proof ext fee out1 out2 =>
        have hi' := transact_initialized wf hi hstep
        refine ⟨wf', Or.inr ⟨hi', ?_⟩⟩
        withSyscallSpec C
        obtain ⟨params, hp⟩ := hr
        exact ⟨params, hp.snoc_transact rfl rfl hsquare⟩

/-- **The walk.** Every code run from genesis keeps `MapInv`, given the rent each instruction
    sees and the square of each `transact` step. -/
theorem mapInv_run {d : Deployment} {rent : Nat → U64}
    {C : AltBn128Contracts d.crypto.altBn128 G1 G2 GT}
    (hpid : d.programId ≠ systemProgram) (hashes : HashesAgree d)
    (hdist : d.treeAddress ≠ d.poolAddress ∧ d.treeAddress ≠ d.configAddress ∧
      d.poolAddress ≠ d.configAddress)
    {s₀ : State} (hgen : Genesis d.programId s₀) :
    ∀ (steps : List RunStep) {sₙ : State}, CodeRun d s₀ steps sₙ →
      (∀ tx ix em, .program tx ix em ∈ eventsOf steps → SameRent rent tx.minimumBalance) →
      (∀ x ∈ steps, TransactSquare d rent C x) →
      MapInv d rent C steps sₙ := by
  intro steps
  induction steps using List.reverseRecOn with
  | nil =>
    intro sₙ hrun _ _
    cases hrun
    exact ⟨wf_genesis hgen hpid, Or.inl ⟨genesis_noProgramAccounts hgen, by simp⟩⟩
  | append_singleton l x ih =>
    intro sₙ hrun hr hsq
    obtain ⟨hl, hx, hlast⟩ := CodeRun.split (later := []) hrun
    cases hlast
    rw [eventsOf_append] at hr
    have ih' := ih hl (fun tx ix em hm => hr tx ix em (List.mem_append_left _ hm))
      (fun y hy => hsq y (List.mem_append_left _ hy))
    refine mapInv_snoc hpid hashes hdist ih' hx ?_ (hsq x (by simp))
    intro tx ix em he
    exact hr tx ix em (by simp [eventsOf, he])

/-- In a code run from genesis with the soundness assumptions, every `transact` step has its
    square (`transact_connection_pf`). -/
theorem transactSquare_of_runFacts {d : Deployment} {rent : Nat → U64}
    {C : AltBn128Contracts d.crypto.altBn128 G1 G2 GT} (laws : PairingLaws C.e)
    (hpid : d.programId ≠ systemProgram) (hashes : HashesAgree d)
    {s₀ sₙ : State} (hgen : Genesis d.programId s₀) {steps : List RunStep}
    (hrun : CodeRun d s₀ steps sₙ) (hf : RunFacts d (eventsOf steps))
    (sameRent : ∀ tx ix em, .program tx ix em ∈ eventsOf steps →
      SameRent rent tx.minimumBalance) :
    ∀ x ∈ steps, TransactSquare d rent C x := by
  intro x hx txEnv a proof ext fee out1 out2 em he
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hx
  obtain ⟨h1, hev, -⟩ := CodeRun.split hrun
  rw [he] at hev
  obtain ⟨hstep, hrentPos⟩ := hev
  have hm : Event.program txEnv (.transact a proof ext fee out1 out2) em ∈
      eventsOf (l₁ ++ x :: l₂) := by
    simp only [eventsOf, List.map_append, List.map_cons, List.mem_append, List.mem_cons]
    exact Or.inr (Or.inl he.symm)
  obtain ⟨txAssumptions, newDiffer⟩ := hf.eachStep _ _ _ hm
  exact transact_connection_pf ⟨s₀, eventsOf l₁, hgen, h1.toRun⟩ hpid
    (.program hstep hrentPos (.nil _)) C laws hashes txAssumptions newDiffer (sameRent _ _ _ hm)

/-- `mapInv_run` with the soundness assumptions. -/
theorem mapInv_of_runFacts {d : Deployment} {rent : Nat → U64}
    {C : AltBn128Contracts d.crypto.altBn128 G1 G2 GT} (laws : PairingLaws C.e)
    (hpid : d.programId ≠ systemProgram) (hashes : HashesAgree d)
    {s₀ sₙ : State} (hgen : Genesis d.programId s₀) {steps : List RunStep}
    (hrun : CodeRun d s₀ steps sₙ) (hf : RunFacts d (eventsOf steps))
    (sameRent : ∀ tx ix em, .program tx ix em ∈ eventsOf steps →
      SameRent rent tx.minimumBalance) :
    MapInv d rent C steps sₙ :=
  mapInv_run hpid hashes (fixed_addresses_differ hf) hgen steps hrun sameRent
    (transactSquare_of_runFacts laws hpid hashes hgen hrun hf sameRent)

end

/-! ## The mapped spec run -/

/-- The `j`-th `transact` step's spec transaction is the `j`-th of `toTxInputs`. -/
theorem transactInputs_at : ∀ (steps : List RunStep) (j : ℕ) (st : RunStep),
    (List.filter RunStep.isTransact steps)[j]? = some st →
    ∃ txEnv a proof ext fee out1 out2 em,
      st.event = .program txEnv (.transact a proof ext fee out1 out2) em ∧
      (toTxInputs steps)[j]? =
        some (toInputs ⟨txEnv.toTxContext, a, ⟨proof, ext, fee, out1, out2⟩⟩)
  | [], j, st, h => by simp at h
  | ⟨b, ev, af⟩ :: l, j, st, h => by
    cases ev with
    | env =>
      have hT : List.filter RunStep.isTransact (⟨b, .env, af⟩ :: l) = List.filter RunStep.isTransact l := by
        simp [RunStep.isTransact]
      rw [hT] at h
      exact transactInputs_at l j st h
    | program tx ix em =>
      cases ix with
      | transact a proof ext fee out1 out2 =>
        have hT : List.filter RunStep.isTransact (⟨b, .program tx (.transact a proof ext fee out1 out2) em, af⟩ :: l) =
            ⟨b, .program tx (.transact a proof ext fee out1 out2) em, af⟩ :: List.filter RunStep.isTransact l := by
          simp [RunStep.isTransact]
        rw [hT] at h
        cases j with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h
          subst h
          exact ⟨tx, a, proof, ext, fee, out1, out2, em, rfl, rfl⟩
        | succ j =>
          simp only [List.getElem?_cons_succ] at h
          obtain ⟨t, a', p', e', f', o1, o2, em', h1, h2⟩ := transactInputs_at l j st h
          exact ⟨t, a', p', e', f', o1, o2, em', h1, by
            simpa [toTxInputs] using h2⟩
      | «initialize» a =>
        have hT : List.filter RunStep.isTransact (⟨b, .program tx (.initialize a) em, af⟩ :: l) =
            List.filter RunStep.isTransact l := by simp [RunStep.isTransact]
        rw [hT] at h
        simpa [toTxInputs] using transactInputs_at l j st h
      | updateDepositLimit a lim =>
        have hT : List.filter RunStep.isTransact (⟨b, .program tx (.updateDepositLimit a lim) em, af⟩ :: l) =
            List.filter RunStep.isTransact l := by simp [RunStep.isTransact]
        rw [hT] at h
        simpa [toTxInputs] using transactInputs_at l j st h
      | updateGlobalConfig a dep wd m =>
        have hT : List.filter RunStep.isTransact (⟨b, .program tx (.updateGlobalConfig a dep wd m) em, af⟩ :: l) =
            List.filter RunStep.isTransact l := by simp [RunStep.isTransact]
        rw [hT] at h
        simpa [toTxInputs] using transactInputs_at l j st h

theorem toTxInputs_length : ∀ steps : List RunStep,
    (toTxInputs steps).length = (List.filter RunStep.isTransact steps).length
  | [] => rfl
  | ⟨b, ev, af⟩ :: l => by
    have ih := toTxInputs_length l
    cases ev with
    | env => simpa [toTxInputs, RunStep.isTransact] using ih
    | program tx ix em =>
      cases ix <;> simpa [toTxInputs, RunStep.isTransact] using ih

section
variable [Spec.PoseidonHashes] [Spec.Sha] [Spec.Groups] [AddCommGroup Spec.G1]
  [Module Spec.F Spec.G1] [CommGroup Spec.GT] [Spec.Pairing] [Spec.Deployment]

/-- The map finds the code run's one `initialize` instruction, and maps the code run to the data
    of the spec run from `initWorld params`. -/
theorem MapsToSpecRun.toSpecRunData_eq {d : Deployment} {rent : Nat → U64}
    {steps : List RunStep} {sₙ : State} {params : Spec.InitParams}
    (h : MapsToSpecRun d rent steps sₙ params) :
    toSpecRunData d rent steps sₙ = some
      { params := params.data
        txs := toTxInputs steps
        ws := worldAfterTransacts d rent (Spec.initWorld params) steps
        updatedValues := fun j => ⟨(worldBeforeTransact d rent steps sₙ j).balances,
          (worldBeforeTransact d rent steps sₙ j).state.config, adminChangesBefore d steps j⟩ } := by
  obtain ⟨⟨before, ev, after⟩, hx⟩ := List.length_eq_one_iff.mp h.initializeOnce
  have hmem : ⟨before, ev, after⟩ ∈ steps.filter RunStep.isInitialize := by
    rw [hx]; exact List.mem_singleton_self _
  obtain ⟨hxs, hxi⟩ := List.mem_filter.mp hmem
  cases ev with
  | env => simp [RunStep.isInitialize] at hxi
  | program txEnv ix em =>
    cases ix <;> simp [RunStep.isInitialize] at hxi
    rename_i a
    have hm := h.start _ hxs txEnv a em rfl
    unfold toSpecRunData
    rw [hx]
    simp only [hm.data, hm.start]

/-- The mapped code run sees only allowed chain changes between its `transact` instructions,
    and after the last one. -/
theorem MapsToSpecRun.chainChangesAllowed {d : Deployment} {rent : Nat → U64}
    {steps : List RunStep} {sₙ : State} {params : Spec.InitParams}
    (h : MapsToSpecRun d rent steps sₙ params) :
    ChainChangesAllowed d rent steps sₙ
      { params := params.data
        txs := toTxInputs steps
        ws := worldAfterTransacts d rent (Spec.initWorld params) steps
        updatedValues := fun j => ⟨(worldBeforeTransact d rent steps sₙ j).balances,
          (worldBeforeTransact d rent steps sₙ j).state.config, adminChangesBefore d steps j⟩ } :=
  have hlen := toTxInputs_length steps
  ⟨fun j hj => (h.betweenTransacts j (hlen ▸ hj)).2, (h.betweenTransacts _ hlen.le).1⟩

/-- **The mapped spec run exists.** A code run that follows the spec's rules has a spec run made
    of its mapped data. -/
theorem MapsToSpecRun.exists_mappedRun {d : Deployment} {rent : Nat → U64}
    {steps : List RunStep} {sₙ : State} {params : Spec.InitParams}
    (h : MapsToSpecRun d rent steps sₙ params) :
    ∃ r : Spec.Run (Spec.initWorld params),
      toSpecRunData d rent steps sₙ = some r.data ∧ ChainChangesAllowed d rent steps sₙ r.data := by
  have hlen := toTxInputs_length steps
  refine ⟨{
    txs := toTxInputs steps
    ws := worldAfterTransacts d rent (Spec.initWorld params) steps
    updatedValues := fun j =>
      ⟨(worldBeforeTransact d rent steps sₙ j).balances, (worldBeforeTransact d rent steps sₙ j).state.config,
        adminChangesBefore d steps j⟩
    start := rfl
    allowed := fun j hj => (h.betweenTransacts j (by omega)).1
    step := fun j hj => ?_ }, h.toSpecRunData_eq, h.chainChangesAllowed⟩
  have hj' : j < (List.filter RunStep.isTransact steps).length := by omega
  have heq := (h.betweenTransacts j hj'.le).2
  obtain ⟨txEnv, a, proof, ext, fee, out1, out2, em, hev, hin⟩ :=
    transactInputs_at steps j _ (List.getElem?_eq_getElem hj')
  have hmem : (List.filter RunStep.isTransact steps)[j] ∈ steps :=
    (List.mem_filter.mp (List.getElem_mem hj')).1
  have hsq := h.transactInstructions _ hmem txEnv a proof ext fee out1 out2 em hev
  have htx : (toTxInputs steps)[j] =
      toInputs ⟨txEnv.toTxContext, a, ⟨proof, ext, fee, out1, out2⟩⟩ :=
    Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans hin)
  have hb : worldBeforeTransact d rent steps sₙ j = toWorld d rent (List.filter RunStep.isTransact steps)[j].before := by
    simp [worldBeforeTransact, List.getElem?_eq_getElem hj']
  have ha : worldAfterTransacts d rent (Spec.initWorld params) steps (j + 1) =
      toWorld d rent (List.filter RunStep.isTransact steps)[j].after := by
    simp [worldAfterTransacts, List.getElem?_eq_getElem hj']
  show Spec.transact (toTxInputs steps)[j]
    ((worldAfterTransacts d rent (Spec.initWorld params) steps j).withUpdatedValues
      ⟨(worldBeforeTransact d rent steps sₙ j).balances, (worldBeforeTransact d rent steps sₙ j).state.config,
        adminChangesBefore d steps j⟩)
    (worldAfterTransacts d rent (Spec.initWorld params) steps (j + 1))
  rw [← heq, htx, hb, ha]
  exact hsq

end

section
variable [Spec.PoseidonHashes] [Spec.Sha] {G1 G2 GT : Type} [AddCommGroup G1] [Inhabited G2]
  [Module Spec.F G1] [CommGroup GT]

/-- **What the spec proves of all its runs holds of an initialized code run's mapped spec run.** -/
theorem mapped_run_satisfies {d : Deployment} {rent : Nat → U64} {s₀ s : State}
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
        toSpecRunData d rent steps s = some r.data ∧ P params r := by
  withSyscallSpec C
  intro P hP
  rcases (mapInv_of_runFacts (C := C) laws hpid hashes hgen hrun runFacts sameRent).2 with
    ⟨hn, -⟩ | ⟨-, params, h⟩
  · obtain ⟨⟨t, ht⟩, -, -⟩ := hi
    exact (hn.1 _ _ ht).elim
  · obtain ⟨r, hr, -⟩ := h.exists_mappedRun
    exact ⟨params, r, hr, hP params r⟩

omit [Spec.PoseidonHashes] [Spec.Sha] in
/-- A code run of outside actions only has no `initialize` instruction, so the map gives
    nothing. -/
theorem toSpecRunData_of_env {d : Deployment} {rent : Nat → U64} {steps : List RunStep}
    {sₙ : State} (h : ∀ step ∈ steps, step.event = .env) : toSpecRunData d rent steps sₙ = none := by
  unfold toSpecRunData
  rw [List.filter_eq_nil_iff.mpr (fun st hst => by simp [RunStep.isInitialize, h st hst])]

/-- `mapInv_of_runFacts` and `MapsToSpecRun.exists_mappedRun` as `run_connection` states them,
    arguments in its order. -/
theorem run_connection_of {d : Deployment} {rent : Nat → U64} {s₀ sₙ : State}
    {steps : List RunStep}
    (hpid : d.programId ≠ systemProgram)
    (C : AltBn128Contracts d.crypto.altBn128 G1 G2 GT) (laws : PairingLaws C.e)
    (hashes : HashesAgree d)
    (everyTxAssumptions : TransactAssumptionsInRun d steps) (sameRent : SameRentInRun rent steps)
    (hgen : Genesis d.programId s₀) (hrun : CodeRun d s₀ steps sₙ) :
    withSyscallSpec C in
    (match toSpecRunData d rent steps sₙ with
      | none => NoProgramAccounts d sₙ ∧ toTxInputs steps = []
      | some data => ∃ (params : Spec.InitParams) (specRun : SpecRun C params),
          specRun.data = data ∧ ChainChangesAllowed d rent steps sₙ data)
      ∨ AddressCollision d (proofsIn steps) := by
  withSyscallSpec C
  refine or_collision fun hc => ?_
  rcases (mapInv_of_runFacts laws hpid hashes hgen hrun
      (RunFacts.of_assumptions everyTxAssumptions hc) sameRent.events).2 with ⟨hn, henv⟩ | ⟨_, params, h⟩
  · rw [toSpecRunData_of_env henv]
    exact ⟨hn, toTxInputs_of_env henv⟩
  · obtain ⟨r, hr, hch⟩ := h.exists_mappedRun
    rw [hr]
    exact ⟨params, r, rfl, hch⟩

end

end Connection
