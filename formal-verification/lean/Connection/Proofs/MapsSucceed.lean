import Connection.Proofs.Run
open Aeneas Aeneas.Std Result PrivacyCash.Model

/-! # Proofs: the partial maps succeed, and agree with the total ones

NOT FOR REVIEW. The review surface maps partially (`toF?`, `toWorld?`, `toInputs?`, …); the
proofs use the total maps (`Proofs/TotalMaps.lean`). Here:
- where a partial map succeeds, it returns the total map's value;
- in a state the program has initialized and that is well-formed, `toWorld?` succeeds; on the
  public inputs of an accepted `transact` instruction, `toInputs?` succeeds. -/

namespace Connection

/-! ## Where a partial map succeeds, it is the total one -/

theorem toFs?_index {n : Usize} (a : Std.Array (Std.Array U8 32#usize) n) (i : Fin n.val) :
    a.val[i.val]! = a.val[i.val]'(by simp) :=
  getElem!_pos _ _ _

theorem toFs?_of_some {n : Usize} {a : Std.Array (Std.Array U8 32#usize) n}
    (g : Fin n.val → Spec.F) (h : ∀ i : Fin n.val, toF? a.val[i.val]! = some (g i)) :
    toFs? a = some g := by
  simp only [toFs?_index] at h
  have hs : ∀ i : Fin n.val, (toF? (a.val[i.val]'(by simp))).isSome := fun i => by rw [h i]; rfl
  unfold toFs?; dsimp only
  rw [dif_pos hs]
  congr 1
  funext i
  exact Option.some_injective _ (by rw [Option.some_get, h i])

theorem toFs?_eq_some {n : Usize} {a : Std.Array (Std.Array U8 32#usize) n}
    {g : Fin n.val → Spec.F} (h : toFs? a = some g) :
    ∀ i : Fin n.val, toF? a.val[i.val]! = some (g i) := by
  unfold toFs? at h; dsimp only at h
  split_ifs at h with hs
  intro i; cases h; rw [toFs?_index]; exact (Option.some_get _).symm

theorem toF?_of_canonical {b : Std.Array U8 32#usize} (h : Canonical b) : toF? b = some (toF b) :=
  (toF?_eq_some_iff _ _).mpr ⟨h, rfl⟩

theorem toF?_eq_some {b : Std.Array U8 32#usize} {x : Spec.F} (h : toF? b = some x) :
    x = toF b ∧ Canonical b :=
  have h' := (toF?_eq_some_iff _ _).mp h
  ⟨h'.2.symm, h'.1⟩

theorem toTree?_eq_some {t : CodeModel.MerkleTreeAccount} {T : Spec.Tree}
    (h : toTree? t = some T) : T = toTree t := by
  unfold toTree? at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨sub, hsub, root, hroot, hist, hhist, idx, hidx, rfl⟩ := h
  have hs := toFs?_eq_some hsub
  have hh := toFs?_eq_some hhist
  have hi : idx.val = t.root_index.val ∧ t.root_index.val < 100 := by
    split_ifs at hidx with hlt
    cases hidx; exact ⟨rfl, hlt⟩
  unfold toTree
  congr 1
  · funext i; exact (toF?_eq_some (hs i)).1
  · exact (toF?_eq_some hroot).1
  · funext i; exact (toF?_eq_some (hh i)).1
  · ext; simp [hi.1, Nat.mod_eq_of_lt hi.2]

theorem toTree?_of_shape {t : CodeModel.MerkleTreeAccount} (hshape : TreeShape t)
    (hroots : Canonical t.root ∧ ∀ j : Fin 100, Canonical t.root_history.val[j.val]!)
    (hsub : ∀ j : Fin 26, Canonical t.subtrees.val[j.val]!) : toTree? t = some (toTree t) := by
  unfold toTree?
  rw [toFs?_of_some (a := t.subtrees) _ (fun i => toF?_of_canonical (hsub i)), toF?_of_canonical hroots.1,
    toFs?_of_some (a := t.root_history) _ (fun i => toF?_of_canonical (hroots.2 i))]
  simp only [Option.bind_eq_bind, Option.bind_some, dif_pos hshape.2.2, Option.pure_def]
  congr 1
  unfold toTree
  congr 1
  ext
  simp [Nat.mod_eq_of_lt hshape.2.2]

theorem toWorld?_eq_some {d : Deployment} {rent : Nat → U64} {s : State} {w : Spec.World}
    (h : toWorld? d rent s = some w) : w = toWorld d rent s := by
  unfold toWorld? at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨t, ht, c, hc, T, hT, h⟩ := h
  cases h
  have htt : s.treeAccount d.treeAddress = t := by
    unfold State.treeAccount? at ht; unfold State.treeAccount
    split at ht <;> simp_all
  have hcc : s.configAccount d.configAddress = c := by
    unfold State.configAccount? at hc; unfold State.configAccount
    split at hc <;> simp_all
  rw [toTree?_eq_some hT]
  simp [toWorld, htt, hcc]

theorem toWorld?_of_initialized {d : Deployment} (rent : Nat → U64) {s : State}
    (wf : WellFormed d s) (hi : Initialized d s) : toWorld? d rent s = some (toWorld d rent s) := by
  obtain ⟨⟨t, ht⟩, -, ⟨c, hc⟩⟩ := hi
  have htA : s.treeAccount? d.treeAddress = some t := by
    simp [State.treeAccount?, ht.2]
  have hcA : s.configAccount? d.configAddress = some c := by
    simp [State.configAccount?, hc.2]
  obtain ⟨-, hshape, -⟩ := wf.tree _ _ ht
  have hT := toTree?_of_shape hshape (wf.storedRoots _ _ ht) (wf.storedSubtrees _ _ ht)
  obtain ⟨w, hw⟩ : ∃ w, toWorld? d rent s = some w := by
    unfold toWorld?
    simp only [htA, hcA, hT, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    exact ⟨_, rfl⟩
  rw [hw, toWorld?_eq_some hw]

theorem toInputs?_eq_some {tx : TransactTx} {i : Spec.TxInputs} (h : toInputs? tx = some i) :
    i = toInputs tx := by
  unfold toInputs? at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨R, hR, pa, hpa, eh, heh, k0, hk0, k1, hk1, c0, hc0, c1, hc1, h⟩ := h
  cases h
  simp only [toInputs, (toF?_eq_some hR).1, (toF?_eq_some hpa).1, (toF?_eq_some heh).1,
    (toF?_eq_some hk0).1, (toF?_eq_some hk1).1, (toF?_eq_some hc0).1, (toF?_eq_some hc1).1]

theorem toInputs?_of_canonical (tx : TransactTx)
    (h : ∀ j, j < 7 → Canonical ((CodeModel.publicInputs tx.args.proof)[j]!)) :
    toInputs? tx = some (toInputs tx) := by
  have h0 : Canonical tx.args.proof.root := by simpa [publicInputs] using h 0 (by decide)
  have h1 : Canonical tx.args.proof.public_amount := by simpa [publicInputs] using h 1 (by decide)
  have h2 : Canonical tx.args.proof.ext_data_hash := by simpa [publicInputs] using h 2 (by decide)
  have h3 : Canonical tx.args.proof.input_nullifiers.val[0]! := by
    simpa [publicInputs] using h 3 (by decide)
  have h4 : Canonical tx.args.proof.input_nullifiers.val[1]! := by
    simpa [publicInputs] using h 4 (by decide)
  have h5 : Canonical tx.args.proof.output_commitments.val[0]! := by
    simpa [publicInputs] using h 5 (by decide)
  have h6 : Canonical tx.args.proof.output_commitments.val[1]! := by
    simpa [publicInputs] using h 6 (by decide)
  obtain ⟨i, hi⟩ : ∃ i, toInputs? tx = some i := by
    unfold toInputs?
    simp only [toF?_of_canonical h0, toF?_of_canonical h1, toF?_of_canonical h2,
      toF?_of_canonical h3, toF?_of_canonical h4, toF?_of_canonical h5, toF?_of_canonical h6,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    exact ⟨_, rfl⟩
  rw [hi, toInputs?_eq_some hi]

/-! ## An accepted `transact` instruction -/

/-- An accepted `transact` instruction finds the program initialized, and its public inputs are
    canonical (the verifier checks them). -/
theorem transact_maps {d : Deployment} {s s' : State} {tx : TxEnv} {a : TransactAccounts}
    {proof : zkcash_core.transact.Proof} {ext : I64} {fee : U64} {out1 out2 : Slice U8}
    {events : List CommitmentData} (wf : WellFormed d s)
    (h : step d s tx (.transact a proof ext fee out1 out2) = .ok (s', events)) :
    Initialized d s ∧ ∀ j, j < 7 → Canonical ((publicInputs proof)[j]!) := by
  obtain ⟨tree, tt, config, mb, s₁, env', tree', ap, hvalid, hmb, hs₁, hhandler, hs', -⟩ :=
    execTransact_ok h
  have hok := handler_ok d.crypto d.crypto.sha256 _ tree config proof ext fee a.recipient
    a.feeRecipientAccount out1 out2 ap env' tree' hhandler
  refine ⟨⟨⟨tree, ?_⟩, ⟨tt, ?_⟩, ⟨config, ?_⟩⟩, verifyProof_canonical _ proof _ hok.verify⟩
  · rw [← (wf.tree _ _ hvalid.treeAccount.1).1]; exact hvalid.treeAccount.1
  · rw [← (wf.pool _ _ hvalid.treeTokenAccount.1).1]; exact hvalid.treeTokenAccount.1
  · rw [← (wf.config _ _ hvalid.globalConfig.1).1]; exact hvalid.globalConfig.1


/-! ## Steps of a code run, and the split -/

/-- The kind of an accepted step from an initialized, well-formed state maps. -/
theorem toMappedStepKind?_of {d : Deployment} {x : RunStep} (wf : WellFormed d x.before)
    (hi : Initialized d x.before) (hev : EventStep d x.before x.event x.after) :
    toMappedStepKind? d x = some (toMappedStepKind d x) := by
  rcases x with ⟨b, ev, af⟩
  cases ev with
  | env => rfl
  | program tx ix em =>
    obtain ⟨hstep, -⟩ := hev
    cases ix with
    | «initialize» a => rfl
    | updateDepositLimit a l => rfl
    | updateGlobalConfig a dep wd m =>
      obtain ⟨-, -, ⟨c, hc⟩⟩ := hi
      have hd : (b d.configAddress).data = .globalConfig c := hc.2
      have hcA : b.configAccount? d.configAddress = some c := by
        simp [State.configAccount?, hd]
      have hcT : b.configAccount d.configAddress = c := by
        simp [State.configAccount, hd]
      simp [toMappedStepKind?, toMappedStepKind, hcA, hcT]
    | transact a proof ext fee out1 out2 =>
      obtain ⟨-, hcan⟩ := transact_maps wf hstep
      simp [toMappedStepKind?, toMappedStepKind,
        toInputs?_of_canonical (transactTxOf tx a proof ext fee out1 out2) hcan]

/-- An accepted step between initialized, well-formed states maps. -/
theorem toMappedStep?_of {d : Deployment} (rent : Nat → U64) {x : RunStep}
    (hb : WellFormed d x.before ∧ Initialized d x.before)
    (ha : WellFormed d x.after ∧ Initialized d x.after)
    (hev : EventStep d x.before x.event x.after) :
    toMappedStep? d rent x = some (toMappedStep d rent x) := by
  unfold toMappedStep?
  rw [toWorld?_of_initialized rent hb.1 hb.2, toMappedStepKind?_of hb.1 hb.2 hev,
    toWorld?_of_initialized rent ha.1 ha.2]
  rfl

theorem mapM_some {α β : Type} (f : α → Option β) (g : α → β) :
    ∀ l : List α, (∀ x ∈ l, f x = some (g x)) → l.mapM f = some (l.map g)
  | [], _ => rfl
  | x :: l, h => by
    rw [List.mapM_cons, h x List.mem_cons_self,
      mapM_some f g l (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    rfl

/-- `kind.IsBetweenTransacts`: `kind` can occur between two `transact` instructions: an admin
    change or an outside action. -/
def MappedStepKind.IsBetweenTransacts : MappedStepKind → Prop
  | .admin _ | .outside => True
  | .initialize .. | .tx _ => False

theorem MappedStep.isBetweenTransacts_of_allowed {st : MappedStep}
    (h : st.AllowedBetweenTransacts) : st.kind.IsBetweenTransacts := by
  rcases st with ⟨w, k, w'⟩
  cases k <;> trivial

/-- `adminChangesOfStep d step`: the admin changes of one step, with the total maps; what
    `adminChangesOf?` computes for each step. -/
def adminChangesOfStep (d : Deployment) (step : RunStep) : List Spec.AdminChange :=
  match toMappedStepKind d step with
  | .admin change => [change]
  | _ => []

theorem adminChangesOf_eq_flatten (d : Deployment) :
    ∀ steps : List RunStep, adminChangesOf d steps = (steps.map (adminChangesOfStep d)).flatten
  | [] => rfl
  | x :: l => by
    rw [List.map_cons, List.flatten_cons, ← adminChangesOf_eq_flatten d l]
    unfold adminChangesOf adminChangesOfStep
    rw [List.filterMap_cons]
    cases toMappedStepKind d x <;> rfl

theorem adminChangesOf?_of {d : Deployment} {steps : List RunStep}
    (h : ∀ x ∈ steps, toMappedStepKind? d x = some (toMappedStepKind d x))
    (hbetween : ∀ x ∈ steps, (toMappedStepKind d x).IsBetweenTransacts) :
    adminChangesOf? d steps = some (adminChangesOf d steps) := by
  unfold adminChangesOf?
  rw [mapM_some _ (adminChangesOfStep d) steps (fun x hx => by
    have hb := hbetween x hx
    rw [h x hx]
    unfold adminChangesOfStep
    revert hb
    cases toMappedStepKind d x <;> intro hb <;> first | rfl | exact hb.elim)]
  rw [adminChangesOf_eq_flatten]
  rfl

theorem SplitRun.specTxs?_of {split : SplitRun}
    (h : ∀ t ∈ split.transacts, toInputs? t.tx = some (toInputs t.tx)) :
    split.specTxs? = some split.specTxs :=
  mapM_some _ _ _ h

theorem SplitRun.specWorlds?_of [Spec.PoseidonHashes] {split : SplitRun} {d : Deployment}
    {rent : Nat → U64} (params : Spec.InitParams)
    (h : ∀ t ∈ split.transacts, toWorld? d rent t.after = some (toWorld d rent t.after)) (j : ℕ) :
    split.specWorlds? d rent params j = some (split.specWorlds d rent params j) := by
  unfold SplitRun.specWorlds?
  rw [mapM_some _ (toWorld d rent ·.after) _ h]
  rfl


theorem SplitRun.specUpdatedValues?_of [Spec.PoseidonHashes] {split : SplitRun} {d : Deployment}
    {rent : Nat → U64} (params : Spec.InitParams)
    (hseg : ∀ seg ∈ split.segments,
      toWorld? d rent seg.transact.before = some (toWorld d rent seg.transact.before) ∧
      adminChangesOf? d seg.between = some (adminChangesOf d seg.between))
    (hafter : ∀ t ∈ split.transacts, toWorld? d rent t.after = some (toWorld d rent t.after))
    (j : ℕ) :
    split.specUpdatedValues? d rent params j = some (split.specUpdatedValues d rent params j) := by
  unfold SplitRun.specUpdatedValues? SplitRun.specUpdatedValues
  cases hs : split.segments[j]? with
  | some seg =>
    obtain ⟨h1, h2⟩ := hseg seg (List.mem_of_getElem? hs)
    simp [h1, h2]
  | none =>
    simp [SplitRun.specWorlds?_of params hafter j]


/-! ## Where the maps of a step or a split succeed, they are the total ones -/

theorem State.treeAccount_of_some {s : State} {k : Pubkey} {t : CodeModel.MerkleTreeAccount}
    (h : s.treeAccount? k = some t) : s.treeAccount k = t := by
  unfold State.treeAccount? at h; unfold State.treeAccount
  split at h <;> simp_all

theorem State.configAccount_of_some {s : State} {k : Pubkey} {c : CodeModel.GlobalConfig}
    (h : s.configAccount? k = some c) : s.configAccount k = c := by
  unfold State.configAccount? at h; unfold State.configAccount
  split at h <;> simp_all

theorem mapM_eq_some {α β : Type} (f : α → Option β) (g : α → β)
    (hfg : ∀ x y, f x = some y → y = g x) :
    ∀ (l : List α) (l' : List β), l.mapM f = some l' → l' = l.map g
  | [], l', h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    rw [← h]; rfl
  | x :: l, l', h => by
    rw [List.mapM_cons] at h
    simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨y, hy, ys, hys, rfl⟩ := h
    rw [List.map_cons, hfg x y hy, mapM_eq_some f g hfg l ys hys]

theorem toMappedStepKind?_eq_some {d : Deployment} {x : RunStep} {k : MappedStepKind}
    (h : toMappedStepKind? d x = some k) : k = toMappedStepKind d x := by
  rcases x with ⟨b, ev, af⟩
  cases ev with
  | env => cases h; rfl
  | program tx ix em =>
    cases ix with
    | «initialize» a => cases h; rfl
    | updateDepositLimit a l => cases h; rfl
    | updateGlobalConfig a dep wd m =>
      simp only [toMappedStepKind?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨c, hc, rfl⟩ := h
      simp [toMappedStepKind, State.configAccount_of_some hc]
    | transact a proof ext fee out1 out2 =>
      simp only [toMappedStepKind?, Option.map_eq_some_iff] at h
      obtain ⟨i, hi, rfl⟩ := h
      simp [toMappedStepKind, toInputs?_eq_some hi]

theorem toMappedStep?_eq_some {d : Deployment} {rent : Nat → U64} {x : RunStep}
    {st : MappedStep} (h : toMappedStep? d rent x = some st) : st = toMappedStep d rent x := by
  simp only [toMappedStep?, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨w, hw, k, hk, w', hw', rfl⟩ := h
  rw [toWorld?_eq_some hw, toMappedStepKind?_eq_some hk, toWorld?_eq_some hw']
  rfl

theorem adminChangesOf?_eq_some {d : Deployment} {steps : List RunStep}
    {l : List Spec.AdminChange} (h : adminChangesOf? d steps = some l) :
    l = adminChangesOf d steps := by
  simp only [adminChangesOf?, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
    Option.some.injEq] at h
  obtain ⟨perStep, hp, rfl⟩ := h
  rw [mapM_eq_some _ (adminChangesOfStep d) (fun x y hxy => by
    simp only [Option.bind_eq_some_iff] at hxy
    obtain ⟨k, hk, hky⟩ := hxy
    unfold adminChangesOfStep
    rw [← toMappedStepKind?_eq_some hk]
    cases k <;> simp_all) _ _ hp, adminChangesOf_eq_flatten]

theorem SplitRun.specTxs?_eq_some {split : SplitRun} {l : List Spec.TxInputs}
    (h : split.specTxs? = some l) : l = split.specTxs :=
  mapM_eq_some (fun t : TransactStep => toInputs? t.tx) (fun t : TransactStep => toInputs t.tx)
    (fun _ _ => toInputs?_eq_some) _ _ h

theorem SplitRun.specWorlds?_eq_some [Spec.PoseidonHashes] {split : SplitRun} {d : Deployment}
    {rent : Nat → U64} {params : Spec.InitParams} {j : ℕ} {w : Spec.World}
    (h : split.specWorlds? d rent params j = some w) : w = split.specWorlds d rent params j := by
  simp only [SplitRun.specWorlds?, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨after, ha, rfl⟩ := h
  rw [mapM_eq_some (fun t : TransactStep => toWorld? d rent t.after)
    (fun t : TransactStep => toWorld d rent t.after) (fun _ _ => toWorld?_eq_some) _ _ ha]
  rfl

theorem SplitRun.specUpdatedValues?_eq_some [Spec.PoseidonHashes] {split : SplitRun}
    {d : Deployment} {rent : Nat → U64} {params : Spec.InitParams} {j : ℕ}
    {u : Spec.UpdatedValuesBetweenTransacts}
    (h : split.specUpdatedValues? d rent params j = some u) :
    u = split.specUpdatedValues d rent params j := by
  unfold SplitRun.specUpdatedValues? at h
  unfold SplitRun.specUpdatedValues
  cases hs : split.segments[j]? with
  | some seg =>
    rw [hs] at h
    simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨w, hw, ch, hch, rfl⟩ := h
    rw [toWorld?_eq_some hw, adminChangesOf?_eq_some hch]
  | none =>
    rw [hs] at h
    simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨w, hw, rfl⟩ := h
    rw [SplitRun.specWorlds?_eq_some hw]

end Connection

namespace Connection

section
variable [Spec.PoseidonHashes] [Spec.Sha] {G1 G2 GT : Type} [AddCommGroup G1] [Inhabited G2]
  [Module Spec.F G1] [CommGroup GT]

/-- For an accepted `transact` instruction from a state a code run reached, a claim about the
    total maps is the claim about the partial maps (`HoldsMapped`). -/
theorem holdsMapped_of {d : Deployment} {rent : Nat → U64} (hpid : d.programId ≠ systemProgram)
    (hashes : HashesAgree d) {s s' : State} {tx : TxEnv} {a : TransactAccounts}
    {proof : zkcash_core.transact.Proof} {extAmount : I64} {fee : U64} {out1 out2 : Slice U8}
    {events : List CommitmentData} (reachable : Reachable d s)
    (hstep : Run d s [.program tx (.transact a proof extAmount fee out1 out2) events] s')
    {P : Spec.TxInputs → Spec.World → Spec.World → Prop}
    (h : P (toInputs ⟨⟨tx.signers⟩, a, ⟨proof, extAmount, fee, out1, out2⟩⟩) (toWorld d rent s)
      (toWorld d rent s')) :
    HoldsMapped d rent ⟨⟨tx.signers⟩, a, ⟨proof, extAmount, fee, out1, out2⟩⟩ s s' P := by
  have ⟨hs, _⟩ := Run.single_inv hstep
  have ⟨_, _, hgen, hrun⟩ := reachable
  have wf := wf_reachable hgen hrun hpid hashes
  obtain ⟨hi, hcan⟩ := transact_maps wf hs
  have wf' := wf_step hashes.poseidon_canonical hashes.zeroBytes_canonical wf hs
  have hi' := transact_initialized wf hi hs
  unfold HoldsMapped
  rw [toInputs?_of_canonical _ hcan, toWorld?_of_initialized rent wf hi,
    toWorld?_of_initialized rent wf' hi']
  exact h

/-- **1a (proof):** `transact_sound_total_of` with the partial maps: in a state a code run
    reached, an accepted `transact` instruction and the states around it all map. -/
theorem transact_sound_of {d : Deployment} {rent : Nat → U64} {tx : TransactTx}
    {sysvarRent : Option (Nat → U64)} {s : State} (hpid : d.programId ≠ systemProgram)
    (C : AltBn128Contracts d.crypto.altBn128 G1 G2 GT) (laws : PairingLaws C.e)
    (hashes : HashesAgree d) (rentPositive : RentIsPositive rent)
    (txAssumptions : TransactAssumptions d tx.ctx tx.args.proof)
    (sameRent : SameRent rent sysvarRent)
    (reachable : Reachable d s) :
    withSyscallSpec C in
    TransactSound d rent tx sysvarRent s ∨ AddressCollision d {tx.args.proof} := by
  withSyscallSpec C
  rcases transact_sound_total_of hpid C laws hashes rentPositive txAssumptions sameRent
    reachable with h | h
  · left
    have ⟨_, _, hgen, hrun⟩ := reachable
    have wf := wf_reachable hgen hrun hpid hashes
    unfold TransactSound
    revert h
    cases hs : step d s (tx.env sysvarRent) tx.instruction with
    | error e => intro _; trivial
    | ok r =>
      obtain ⟨s', em⟩ := r
      intro h
      obtain ⟨hi, hcan⟩ := transact_maps wf hs
      have wf' := wf_step hashes.poseidon_canonical hashes.zeroBytes_canonical wf hs
      have hi' := transact_initialized wf hi hs
      show TransactHolds d rent tx s s'
      unfold TransactHolds HoldsMapped
      rw [toInputs?_of_canonical tx hcan, toWorld?_of_initialized rent wf hi,
        toWorld?_of_initialized rent wf' hi']
      exact h
  · exact Or.inr h

end

end Connection
