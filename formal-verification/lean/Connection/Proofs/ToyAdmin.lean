import Connection.Proofs.Records
import Connection.Proofs.ToySpend
open Aeneas Aeneas.Std Result PrivacyCash.Model

/-! # An example code run with an admin change inside the run (not for review)

Genesis, `initialize`, `update_deposit_limit` (the authority sets the limit to 7 lamports), then
the deposit of 2 lamports of `Connection/Proofs/ToyRun.lean`. Because a transaction follows the
admin instruction, the change is in the spec run (`IsSpecRunOf`): every spec run
the code run maps to records it. So G5a and G5b for the code are not vacuous on an admin change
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

/-- **The hypotheses of `run_sound` and of the goals about runs hold with an admin change
    inside the run.** The code run `initialize`, `update_deposit_limit`, deposit satisfies every
    hypothesis of `run_sound` and initializes the pool, and every spec run it maps to
    (`IsSpecRunOf`) records an admin change before its last transaction. -/
theorem toy_admin_change_nonvacuous :
    ∃ (s₀ s : State) (steps : List RunStep),
      Genesis deployment.programId s₀ ∧ CodeRun deployment s₀ steps s ∧ ProgramNotSystem deployment ∧
      PairingLaws contracts.e ∧ HashesAgree deployment ∧
      TransactAssumptionsInRun deployment steps ∧
      ¬ AddressCollision deployment (proofsIn steps) ∧
      SameRentInRun rent steps ∧ Initialized deployment s ∧
      ∀ (params : Spec.InitParams) (r : Spec.Run (Spec.initWorld params)),
        r.IsSpecRunOf deployment rent steps → r.adminChangesUpTo r.txs.length ≠ [] := by
  obtain ⟨s₁, tree, token, config, hinit, hT, hK, hC, hP, hO, hshape, hroots, hsubs, hT0, hTn, hTb, -,
    hkb, hcb, hdr, hwr, hmr⟩ := toy_init_ok
  have hpid : deployment.programId ≠ systemProgram := by unfold deployment; decide +kernel
  obtain ⟨g1, g2, g3, g4, g5, -, -⟩ := addr_facts
  have h1 : step deployment toyS0 txEnv (.initialize toyInitA) = .ok (s₁, []) := by
    show (do let s' ← execInitialize deployment toyS0 txEnv toyInitA; pure (s', [])) = _
    rw [hinit]; rfl
  -- the admin change
  set tree₂ : merkle_tree.MerkleTreeAccount := { tree with max_deposit_amount := 7#u64 } with htree₂
  set s₂ := s₁.set treeA ⟨1#u64, deployment.programId, .treeAccount tree₂⟩ with hs₂
  have h2 : step deployment s₁ txEnv (.updateDepositLimit ⟨treeA, pk 1#u8⟩ 7#u64) = .ok (s₂, []) :=
    toy_admin_step hT hTb (toy_init_authority hinit hT)
  -- the deposit, from the state after the admin change
  have hO₂ : ∀ k, k ≠ treeA → k ≠ tokenA → k ≠ configA → k ≠ pk 1#u8 → s₂ k = toyS0 k :=
    fun k e1 e2 e3 e4 => by rw [hs₂, State.set_other _ _ e1]; exact hO k e1 e2 e3 e4
  obtain ⟨s₃, e₃, -, h3, -⟩ := toy_deposit_ok s₂ tree₂ token config (by rw [hs₂, State.set_same])
    (by rw [hs₂, State.set_other _ _ (Ne.symm g4)]; exact hK)
    (by rw [hs₂, State.set_other _ _ (Ne.symm g5)]; exact hC)
    (by rw [hs₂, State.set_other _ _ (Ne.symm g1)]; exact hP) hO₂
    hshape hroots hsubs hT0 hTn hTb (by show 2 ≤ (7#u64 : U64).val; decide) hkb hcb hdr hwr hmr
  -- the facts the deposit needs, from the toy deposit after `initialize`
  obtain ⟨-, -, -, -, -, -, -, -, depAssumptions, depAddressesDiffer, -⟩ := toy_run
  -- the pool stays initialized
  have wf₁ := wf_reachable toyGenesis (.program h1 toyTx_rentPositive (.nil _)) hpid toyHashesAgree
  have wf₂ := wf_reachable toyGenesis (.program h1 toyTx_rentPositive (.program h2 toyTx_rentPositive (.nil _))) hpid toyHashesAgree
  obtain ⟨hi₁, -⟩ := init_between (rent := rent) (singleton_pdas_distinct_of _ _ _ toy_fixed_addresses)
    hpid rfl (toyTx_rentPositive _ rfl) (fun k h => toyGenesis k h.1) toyHashesAgree.zeroBytes_agree hinit
  obtain ⟨s₂', h2', h2e⟩ := PrivacyCash.Model.Except.bind_ok h2
  cases h2e
  obtain ⟨hi₂, -, -⟩ := udl_between (rent := rent) wf₁ hi₁ h2'
  have hi₃ := transact_initialized wf₂ hi₂ h3
  refine ⟨toyS0, s₃, _, toyGenesis,
    .program h1 toyTx_rentPositive (.program h2 toyTx_rentPositive (.program h3 toyTx_rentPositive (.nil _))), toyProgramNotSystem, toyLaws, toyHashesAgree,
    RunFacts.toAssumptions ⟨toy_fixed_addresses, ?_⟩,
    toy_noCollision _ (by
      intro tx a proof ext fee out1 out2 em hm
      simp only [eventsOf, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h <;> cases h; simp), SameRentInRun.of_events ?_, hi₃, ?_⟩
  · intro tx ix em hm
    simp only [eventsOf, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hev | hev | hev <;> cases hev
    · trivial
    · trivial
    · exact ⟨depAssumptions, depAddressesDiffer⟩
  · intro tx ix em hm
    simp only [eventsOf, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h <;> cases h <;> rfl
  · intro params r hr
    have hlen : r.txs.length = 1 := by rw [hr.txs_eq]; rfl
    -- the deposit is the only spec transaction; the admin instruction is in the stretch before it
    rw [hlen]
    simp only [Spec.Run.adminChangesUpTo, List.range_one, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    rw [hr.updatedValues_eq s₃ 0 (by rw [hlen]; decide)]
    simp [adminChangesBefore, stepsBetweenTransacts, RunStep.isTransact, adminChangesOf, toMappedStepKind]

end Connection.Example
