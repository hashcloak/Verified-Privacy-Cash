import Connection.Proofs.Records
import Connection.Proofs.ToySpend
open Aeneas Aeneas.Std Result PrivacyCash.Model

/-! # An example code run with an admin change inside the run (not for review)

Genesis, `initialize`, `update_deposit_limit` (the authority sets the limit to 7 lamports),
`update_global_config` (the authority sets the withdrawal fee rate, to 25 basis points: the toy
deposit's proof needs the default rates), then the deposit of 2 lamports of
`Connection/Proofs/ToyRun.lean`. Because a transaction follows the admin instructions, both
changes are in the spec run (`IsSpecRunOf`): every spec run the code run maps to records them.
So G5a and G5b for the code are not vacuous on either kind of admin change
(`toy_admin_change_nonvacuous`). -/

namespace Connection.Example
open zkcash_core
attribute [local instance] poseidon specSha specGroups specG1Group
  specG1Module specGTGroup specPairing specDeployment

/-- **The authority can change the deposit limit**: after the toy `initialize`,
    `update_deposit_limit` to 7 lamports, signed by the authority, is accepted, and only the tree's
    limit changes. -/
theorem toy_admin_step {s₁ : State} {tree : merkle_tree.MerkleTreeAccount}
    (hT : s₁ treeA = ⟨1#u64, deployment.programId, .treeAccount tree⟩) (hTb : tree.bump = 255#u8)
    (hauth : tree.authority = pk 1#u8) :
    step deployment s₁ txEnv (.updateDepositLimit ⟨treeA, pk 1#u8⟩ 7#u64) =
      .ok (s₁.set treeA ⟨1#u64, deployment.programId, .treeAccount { tree with max_deposit_amount := 7#u64 }⟩,
        []) := by
  have hd : (s₁ treeA).data = .treeAccount tree := by rw [hT]
  have hv : UpdateDepositLimitAccountsValid deployment.toAddresses s₁ txEnv.toTxContext ⟨treeA, pk 1#u8⟩ tree := by
    refine ⟨⟨⟨by rw [hT], hd⟩, ?_, hauth⟩, by simp [txEnv]⟩
    show treeA = deployment.createProgramAddress (merkleTreeSeeds ++ [tree.bump])
    rw [hTb]; rfl
  show (do let s' ← execUpdateDepositLimit deployment s₁ txEnv ⟨treeA, pk 1#u8⟩ 7#u64; pure (s', [])) = _
  unfold execUpdateDepositLimit
  simp only [hd]
  rw [if_neg (not_not.mpr hv), hT]
  rfl

/-- The tree's authority after the toy `initialize` is the toy signer. -/
theorem toy_init_authority {s₁ : State} {tree : merkle_tree.MerkleTreeAccount}
    (hinit : execInitialize deployment toyS0 txEnv toyInitA = .ok s₁)
    (hT : s₁ treeA = ⟨1#u64, deployment.programId, .treeAccount tree⟩) :
    tree.authority = pk 1#u8 := by
  have hpid : deployment.programId ≠ systemProgram := by unfold deployment; decide +kernel
  have hdist := singleton_pdas_distinct_of _ _ _ toy_fixed_addresses
  obtain ⟨-, params, -, hI, -, hcfg, -⟩ :=
    init_between (rent := rent) hdist hpid rfl (toyTx_rentPositive _ rfl) (fun k h => toyGenesis k h.1) toyHashesAgree.zeroBytes_agree hinit
  have h1 := params.limitAuthority_init
  rw [hcfg, hI] at h1
  have h2 : toPubkey tree.authority = toPubkey (pk 1#u8) := by
    have htree : s₁.treeAccount deployment.treeAddress = tree := by
      show (match (s₁ treeA).data with | .treeAccount t => t | _ => _) = tree
      rw [hT]
    rw [← htree]
    exact h1
  simpa [fromPubkey_toPubkey] using congrArg fromPubkey h2

/-- **The authority can change the fee settings**: `update_global_config` setting the withdrawal
    fee rate to 25 basis points, signed by the config's authority, is accepted, and only that
    rate changes. -/
theorem toy_ugc_step {s : State} {config : admin.GlobalConfig}
    (hC : s configA = ⟨1#u64, deployment.programId, .globalConfig config⟩) (hcb : config.bump = 255#u8)
    (hauth : config.authority = pk 1#u8) :
    step deployment s txEnv (.updateGlobalConfig ⟨configA, pk 1#u8⟩ none (some 25#u16) none) =
      .ok (s.set configA ⟨1#u64, deployment.programId,
        .globalConfig { config with withdrawal_fee_rate := 25#u16 }⟩, []) := by
  have hd : (s configA).data = .globalConfig config := by rw [hC]
  have hv : UpdateGlobalConfigAccountsValid deployment.toAddresses s txEnv.toTxContext
      ⟨configA, pk 1#u8⟩ config := by
    refine ⟨⟨⟨by rw [hC], hd⟩, ?_, hauth⟩, by simp [txEnv]⟩
    show configA = deployment.createProgramAddress (globalConfigSeeds ++ [config.bump])
    rw [hcb]; rfl
  have hugc : admin.update_global_config config none (some 25#u16) none
      = ok (.Ok (), { config with withdrawal_fee_rate := 25#u16 }) := by
    have h25 : (25#u16 : U16) ≤ admin.MAX_BASIS_POINTS := by
      simp [admin.MAX_BASIS_POINTS, UScalar.le_equiv]
    unfold admin.update_global_config
    simp only [if_pos h25]
  show (do
      let s' ← execUpdateGlobalConfig deployment s txEnv ⟨configA, pk 1#u8⟩ none (some 25#u16) none
      pure (s', [])) = _
  unfold execUpdateGlobalConfig
  simp only [hd]
  rw [if_neg (not_not.mpr hv), hugc, hC]
  rfl

/-- The config's authority after the toy `initialize` is the toy signer. -/
theorem toy_init_config_authority {s₁ : State} {config : admin.GlobalConfig}
    (hinit : execInitialize deployment toyS0 txEnv toyInitA = .ok s₁)
    (hC : s₁ configA = ⟨1#u64, deployment.programId, .globalConfig config⟩) :
    config.authority = pk 1#u8 := by
  have hpid : deployment.programId ≠ systemProgram := by unfold deployment; decide +kernel
  have hdist := singleton_pdas_distinct_of _ _ _ toy_fixed_addresses
  obtain ⟨-, params, -, hI, -, hcfg, -⟩ :=
    init_between (rent := rent) hdist hpid rfl (toyTx_rentPositive _ rfl) (fun k h => toyGenesis k h.1) toyHashesAgree.zeroBytes_agree hinit
  have h1 := params.authority_init
  rw [hcfg, hI] at h1
  have h2 : toPubkey config.authority = toPubkey (pk 1#u8) := by
    have hconfig : s₁.configAccount deployment.configAddress = config := by
      show (match (s₁ configA).data with | .globalConfig c => c | _ => _) = config
      rw [hC]
    rw [← hconfig]
    exact h1
  simpa [fromPubkey_toPubkey] using congrArg fromPubkey h2

/-- **The hypotheses of `run_sound` and of the goals about runs hold with both kinds of admin
    change inside the run.** The code run `initialize`, `update_deposit_limit`,
    `update_global_config`, deposit satisfies every hypothesis of `run_sound` and initializes the
    pool, and every spec run it maps to (`IsSpecRunOf`) records a deposit-limit change and a
    fee-settings change before its last transaction. -/
theorem toy_admin_change_nonvacuous :
    ∃ (s₀ s : State) (steps : List RunStep),
      Genesis deployment.programId s₀ ∧ CodeRun deployment s₀ steps s ∧ ProgramNotSystem deployment ∧
      PairingLaws contracts.e ∧ HashesAgree deployment ∧
      TransactAssumptionsInRun deployment steps ∧
      ¬ AddressCollision deployment (proofsIn steps) ∧
      SameRentInRun rent steps ∧ Initialized deployment s ∧
      ∀ (params : Spec.InitParams) (r : Spec.Run (Spec.initWorld params)),
        r.IsSpecRunOf deployment rent steps →
          (∃ ch ∈ r.adminChangesUpTo r.txs.length, ∃ l, ch.action = .depositLimit l)
          ∧ ∃ ch ∈ r.adminChangesUpTo r.txs.length, ∃ d w m, ch.action = .feeSettings d w m := by
  obtain ⟨s₁, tree, token, config, hinit, hT, hK, hC, hP, hO, hshape, hroots, hsubs, hT0, hTn, hTb, -,
    hkb, hcb, hdr, hwr, hmr⟩ := toy_init_ok
  have hpid : deployment.programId ≠ systemProgram := by unfold deployment; decide +kernel
  obtain ⟨g1, g2, g3, g4, g5, g6, -⟩ := addr_facts
  have h1 : step deployment toyS0 txEnv (.initialize toyInitA) = .ok (s₁, []) := by
    show (do let s' ← execInitialize deployment toyS0 txEnv toyInitA; pure (s', [])) = _
    rw [hinit]; rfl
  -- the admin change
  set tree₂ : merkle_tree.MerkleTreeAccount := { tree with max_deposit_amount := 7#u64 } with htree₂
  set s₂ := s₁.set treeA ⟨1#u64, deployment.programId, .treeAccount tree₂⟩ with hs₂
  have h2 : step deployment s₁ txEnv (.updateDepositLimit ⟨treeA, pk 1#u8⟩ 7#u64) = .ok (s₂, []) :=
    toy_admin_step hT hTb (toy_init_authority hinit hT)
  -- the fee-settings change
  have hO₂ : ∀ k, k ≠ treeA → k ≠ tokenA → k ≠ configA → k ≠ pk 1#u8 → s₂ k = toyS0 k :=
    fun k e1 e2 e3 e4 => by rw [hs₂, State.set_other _ _ e1]; exact hO k e1 e2 e3 e4
  have hC₂ : s₂ configA = ⟨1#u64, deployment.programId, .globalConfig config⟩ := by
    rw [hs₂, State.set_other _ _ (Ne.symm g5)]; exact hC
  set config₂ : admin.GlobalConfig := { config with withdrawal_fee_rate := 25#u16 } with hconfig₂
  set s₃ := s₂.set configA ⟨1#u64, deployment.programId, .globalConfig config₂⟩ with hs₃
  have h3 : step deployment s₂ txEnv (.updateGlobalConfig ⟨configA, pk 1#u8⟩ none (some 25#u16) none)
      = .ok (s₃, []) :=
    toy_ugc_step hC₂ hcb (toy_init_config_authority hinit hC)
  -- the deposit, from the state after both admin changes
  have hO₃ : ∀ k, k ≠ treeA → k ≠ tokenA → k ≠ configA → k ≠ pk 1#u8 → s₃ k = toyS0 k :=
    fun k e1 e2 e3 e4 => by rw [hs₃, State.set_other _ _ e3]; exact hO₂ k e1 e2 e3 e4
  obtain ⟨s₄, e₄, -, h4, -⟩ := toy_deposit_ok s₃ tree₂ token config₂
    (by rw [hs₃, State.set_other _ _ g5, hs₂, State.set_same])
    (by rw [hs₃, State.set_other _ _ g6, hs₂, State.set_other _ _ (Ne.symm g4)]; exact hK)
    (by rw [hs₃, State.set_same])
    (by rw [hs₃, State.set_other _ _ (Ne.symm g3), hs₂, State.set_other _ _ (Ne.symm g1)]; exact hP)
    hO₃ hshape hroots hsubs hT0 hTn hTb (by show 2 ≤ (7#u64 : U64).val; decide) hkb hcb hdr
    (by show (25#u16 : U16).val = 25; decide) hmr
  -- the facts the deposit needs, from the toy deposit after `initialize`
  obtain ⟨-, -, -, -, -, -, -, -, depAssumptions, depAddressesDiffer, -⟩ := toy_run
  -- the pool stays initialized
  have wf₁ := wf_reachable toyGenesis (.program h1 toyTx_rentPositive (.nil _)) hpid toyHashesAgree
  have wf₂ := wf_reachable toyGenesis (.program h1 toyTx_rentPositive (.program h2 toyTx_rentPositive (.nil _))) hpid toyHashesAgree
  have wf₃ := wf_reachable toyGenesis (.program h1 toyTx_rentPositive (.program h2 toyTx_rentPositive
    (.program h3 toyTx_rentPositive (.nil _)))) hpid toyHashesAgree
  obtain ⟨hi₁, -⟩ := init_between (rent := rent) (singleton_pdas_distinct_of _ _ _ toy_fixed_addresses)
    hpid rfl (toyTx_rentPositive _ rfl) (fun k h => toyGenesis k h.1) toyHashesAgree.zeroBytes_agree hinit
  obtain ⟨s₂', h2', h2e⟩ := PrivacyCash.Model.Except.bind_ok h2
  cases h2e
  obtain ⟨hi₂, -, -⟩ := udl_between (rent := rent) wf₁ hi₁ h2'
  obtain ⟨s₃', h3', h3e⟩ := PrivacyCash.Model.Except.bind_ok h3
  cases h3e
  obtain ⟨hi₃, -, -⟩ := ugc_between (rent := rent) wf₂ hi₂ h3'
  have hi₄ := transact_initialized wf₃ hi₃ h4
  refine ⟨toyS0, s₄, _, toyGenesis,
    .program h1 toyTx_rentPositive (.program h2 toyTx_rentPositive (.program h3 toyTx_rentPositive
      (.program h4 toyTx_rentPositive (.nil _)))), toyProgramNotSystem, toyLaws, toyHashesAgree,
    RunFacts.toAssumptions ⟨toy_fixed_addresses, ?_⟩,
    toy_noCollision _ (by
      intro tx a proof ext fee out1 out2 em hm
      simp only [eventsOf, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h | h <;> cases h; simp), SameRentInRun.of_events ?_, hi₄, ?_⟩
  · intro tx ix em hm
    simp only [eventsOf, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hev | hev | hev | hev <;> cases hev
    · trivial
    · trivial
    · trivial
    · exact ⟨depAssumptions, depAddressesDiffer⟩
  · intro tx ix em hm
    simp only [eventsOf, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h | h <;> cases h <;> rfl
  · intro params r hr
    have hlen : r.txs.length = 1 := by rw [hr.txs_eq]; rfl
    -- the deposit is the only spec transaction; both admin instructions are in the stretch before it
    rw [hlen]
    simp only [Spec.Run.adminChangesUpTo, List.range_one, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    rw [hr.updatedValues_eq s₄ 0 (by rw [hlen]; decide)]
    simp [adminChangesBefore, stepsBetweenTransacts, RunStep.isTransact, adminChangesOf, toMappedStepKind]

end Connection.Example
