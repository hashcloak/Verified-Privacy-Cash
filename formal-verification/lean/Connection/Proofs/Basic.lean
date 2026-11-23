import Connection.ConnectionVocabulary
open Aeneas Aeneas.Std PrivacyCash.Model

/-! # Definitions used only inside the proofs (not for review)

Helpers the connection's proofs share, kept off the review surface (`Mapping.lean`). -/

namespace Connection

/-- `withSyscallSpec C`: in a proof, sets the same three instances as the term form
    `withSyscallSpec C in t` (`Mapping.lean`). -/
macro "withSyscallSpec " C:term:max : tactic =>
  `(tactic| (letI : Spec.Groups := syscallGroups $C
             letI : Spec.Pairing := syscallPairing $C
             letI : Spec.Deployment := programDeployment $C))

/-! ## The mapping's byte readers are the code's -/

/-- The spec's big-endian reading of code bytes is the code's. -/
theorem natOfBE_toBytes (l : List U8) :
    Spec.natOfBE (toBytes l) = l.foldl (fun acc x => acc * 256 + x.val) 0 := by
  unfold Spec.natOfBE toBytes
  rw [List.foldl_map]
  congr 1; funext acc x
  show 256 * acc + x.val = acc * 256 + x.val
  ring

theorem toBytes_length (l : List U8) : (toBytes l).length = l.length := by simp [toBytes]

/-- A 32-byte array, as the spec's bytes: the spec reads the same number (`beNat`). -/
theorem natOfBE_toBytes_arr (b : Std.Array U8 32#usize) :
    Spec.natOfBE (toBytes b.val) = beNat b := natOfBE_toBytes b.val

/-- The spec's little-endian reading of code bytes is the code's (`leNatOfList`). -/
theorem natOfLE_toBytes_leNat (l : List U8) : Spec.natOfLE (toBytes l) = leNatOfList l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [toBytes, List.map_cons, Spec.natOfLE, List.foldr_cons, leNatOfList] at ih ⊢
    rw [ih]; rfl

theorem toF_def (b : Std.Array U8 32#usize) : toF b = (beNat b : Spec.F) := by
  rw [toF, natOfBE_toBytes_arr]

theorem canonical_def (b : Std.Array U8 32#usize) : Canonical b ↔ beNat b < bn254ScalarModulus := by
  rw [Canonical, natOfBE_toBytes_arr]; rfl

theorem toPubkey_def (k : Pubkey) : toPubkey k = BitVec.ofNat 256 (leNatOfList k.val) := by
  rw [toPubkey, natOfLE_toBytes_leNat]

/-- `toSlice bs`: the spec's bytes as a code slice (empty if too long, which no real
    transaction is). -/
def toSlice (bs : Spec.Bytes) : Slice U8 :=
  let l : List U8 := bs.map (fun b => ⟨b⟩)
  if h : l.length ≤ Usize.max then Slice.from l h else Slice.from [] (by simp)


/-- `TreeShape t`: the tree fields `initialize` sets and nothing changes: height 26, 100 roots
    of history, and a root index below 100. -/
def TreeShape (t : zkcash_core.merkle_tree.MerkleTreeAccount) : Prop :=
  t.height.val = 26 ∧ t.root_history_size.val = 100 ∧ t.root_index.val < 100

theorem toWorld_nullifierAddr (d : Deployment) (rent : Nat → U64) (s : State) :
    (toWorld d rent s).state.nullifierAddr = nullifierAddrOf d := rfl

/-! ## Decidability (so a proof can say the code returns `decide (…)`) -/

instance (extAmt : ℤ) (f : ℕ) (pubAmt : Spec.F) :
    Decidable (Spec.pubAmtConsistent extAmt f pubAmt) := by
  unfold Spec.pubAmtConsistent; infer_instance

instance (extAmt : ℤ) (f : ℕ) : Decidable (Spec.amountsInRange extAmt f) := by
  unfold Spec.amountsInRange; infer_instance

instance (inputs : Spec.TxInputs) : Decidable (Spec.encOutsFit inputs) := by
  unfold Spec.encOutsFit; infer_instance

instance (T : Spec.Tree) (R : Spec.F) : Decidable (Spec.rootKnown T R) :=
  decidable_of_iff ((∃ i, T.history i = R) ∧ R ≠ 0) (by simp [Spec.rootKnown, Set.mem_range])

instance (T : Spec.Tree) (bs : Spec.Bytes) : Decidable (Spec.rootBytesKnown T bs) := by
  unfold Spec.rootBytesKnown; infer_instance

/-! ## Code runs, one event at a time -/

/-- A `CodeRun` step by an accepted program instruction (as `Run.program`). -/
theorem CodeRun.program {d : Deployment} {s s' s'' : State} {tx : TxEnv} {ix : Instruction}
    {em : List CommitmentData} {steps : List RunStep}
    (h : step d s tx ix = .ok (s', em)) (hr : tx.RentPositive) (rest : CodeRun d s' steps s'') :
    CodeRun d s (⟨s, .program tx ix em, s'⟩ :: steps) s'' :=
  .cons ⟨h, hr⟩ rest

/-- A `CodeRun` step by an outside action (as `Run.env`). -/
theorem CodeRun.env {d : Deployment} {s s' s'' : State} {steps : List RunStep}
    (h : EnvStep d.programId s s') (rest : CodeRun d s' steps s'') :
    CodeRun d s (⟨s, .env, s'⟩ :: steps) s'' :=
  .cons h rest

/-- Splits a code run at one of its steps: the steps before it form a code run to the state
    before it, the step itself is a step of the code, and the steps after it form a code run
    from the state after it. -/
theorem CodeRun.split {d : Deployment} {s₀ sₙ : State} {earlier later : List RunStep}
    {step : RunStep} (h : CodeRun d s₀ (earlier ++ step :: later) sₙ) :
    CodeRun d s₀ earlier step.before ∧ EventStep d step.before step.event step.after ∧
      CodeRun d step.after later sₙ := by
  induction earlier generalizing s₀ with
  | nil =>
    cases h with
    | cons he hrest => exact ⟨.nil _, he, hrest⟩
  | cons x earlier ih =>
    cases h with
    | cons he hrest =>
      obtain ⟨h1, h2, h3⟩ := ih hrest
      exact ⟨.cons he h1, h2, h3⟩

/-- `eventsOf steps`: the events of the steps `steps`, in order (the Code Model's `Run` is over
    events). -/
def eventsOf (steps : List RunStep) : List Event :=
  steps.map RunStep.event

theorem mem_eventsOf {steps : List RunStep} {e : Event} :
    e ∈ eventsOf steps ↔ ∃ step ∈ steps, step.event = e :=
  List.mem_map

theorem eventsOf_append (l l' : List RunStep) : eventsOf (l ++ l') = eventsOf l ++ eventsOf l' :=
  List.map_append ..

theorem adminChanges_append (d : Deployment) (l l' : List RunStep) :
    adminChanges d (l ++ l') = adminChanges d l ++ adminChanges d l' := by
  simp [adminChanges, List.filterMap_append]

theorem toTxInputs_append (l l' : List RunStep) :
    toTxInputs (l ++ l') = toTxInputs l ++ toTxInputs l' := by
  simp [toTxInputs, List.filterMap_append]

/-! ## The data of a mapped code run -/

section
variable {d : CodeModel.Deployment} {rent : Nat → U64} {steps : List RunStep}
  {sₙ : CodeModel.State} {p : SpecRunData}

/-- What `toSpecRunData` returns, when it returns something. -/
theorem toSpecRunData_some (h : toSpecRunData d rent steps sₙ = some p) :
    ∃ before txEnv a em after,
      steps.filter RunStep.isInitialize = [⟨before, .program txEnv (.initialize a) em, after⟩] ∧
      p = { params := toInitParamsData d rent txEnv a after
            txs := toTxInputs steps
            ws := worldAfterTransacts d rent (startWorldOf d rent after) steps
            updatedValues := fun j => ⟨(worldBeforeTransact d rent steps sₙ j).balances,
              (worldBeforeTransact d rent steps sₙ j).state.config,
              adminChangesBefore d steps j⟩ } := by
  unfold toSpecRunData at h
  split at h
  · rename_i before txEnv a em after hf
    exact ⟨before, txEnv, a, em, after, hf, (Option.some.inj h).symm⟩
  · cases h

theorem txs_of_toSpecRunData (h : toSpecRunData d rent steps sₙ = some p) :
    p.txs = toTxInputs steps := by
  obtain ⟨-, -, -, -, -, -, rfl⟩ := toSpecRunData_some h; rfl

theorem updatedValues_of_toSpecRunData (h : toSpecRunData d rent steps sₙ = some p) (j : ℕ) :
    p.updatedValues j = ⟨(worldBeforeTransact d rent steps sₙ j).balances,
      (worldBeforeTransact d rent steps sₙ j).state.config, adminChangesBefore d steps j⟩ := by
  obtain ⟨-, -, -, -, -, -, rfl⟩ := toSpecRunData_some h; rfl

theorem pool_of_toSpecRunData (h : toSpecRunData d rent steps sₙ = some p) :
    p.params.deployment.pool = toPubkey d.poolAddress ∧
      p.params.deployment.rentExemptMin = (rent CodeModel.treeTokenAccountSpace).val := by
  obtain ⟨-, -, -, -, -, -, rfl⟩ := toSpecRunData_some h; exact ⟨rfl, rfl⟩

end

/-! ## The deployment's part of the start parameters, field by field -/

section
variable {params : Spec.InitParams} {d : CodeModel.Deployment} {rent : Nat → U64}
  (h : params.deploymentData = toDeploymentData d rent)
include h

theorem deployment_pool : params.pool = toPubkey d.poolAddress :=
  congrArg DeploymentData.pool h
theorem deployment_nullifierAddr : params.nullifierAddr = nullifierAddrOf d :=
  congrArg DeploymentData.nullifierAddr h
theorem deployment_treeAccount : params.treeAccount = toPubkey d.treeAddress :=
  congrArg DeploymentData.treeAccount h
theorem deployment_configAccount : params.configAccount = toPubkey d.configAddress :=
  congrArg DeploymentData.configAccount h
theorem deployment_rentExemptMin :
    params.rentExemptMin = (rent CodeModel.treeTokenAccountSpace).val :=
  congrArg DeploymentData.rentExemptMin h
theorem deployment_nullifierRent :
    params.nullifierRent = (rent CodeModel.nullifierAccountSpace).val :=
  congrArg DeploymentData.nullifierRent h
theorem deployment_treeRent : params.treeRent = (rent CodeModel.treeAccountSpace).val :=
  congrArg DeploymentData.treeRent h
theorem deployment_configRent : params.configRent = (rent CodeModel.globalConfigSpace).val :=
  congrArg DeploymentData.configRent h
theorem deployment_admin : params.admin = d.adminPubkey.map toPubkey :=
  congrArg DeploymentData.admin h

end

end Connection
