import Connection.Proofs.Records
import Connection.Proofs.ExampleInit
open Aeneas Aeneas.Std Result PrivacyCash.Model

/-! # The admin instructions of the example code run (not for review)

After the example `initialize`, the admin (`adminKey`) changes the deposit limit to 7 lamports
(`update_deposit_limit`) and the fee settings (`update_global_config`: withdrawal fee rate 5000
basis points, fee error margin 0, so that a withdrawal must pay a fee). The example code run with
every kind of step (`Proofs/WitnessRun.lean`) makes both. -/

namespace Connection.Example
open zkcash_core
attribute [local instance] poseidon specSha specGroups specG1Group
  specG1Module specGTGroup specPairing specDeployment

/-- The admin's deposit-limit and fee-settings instructions, as sent. -/
abbrev udlIx : Instruction := .updateDepositLimit ⟨treeA, adminKey⟩ 7#u64
abbrev ugcIx : Instruction := .updateGlobalConfig ⟨configA, adminKey⟩ none (some 5000#u16) (some 0#u16)

/-- **The authority can change the deposit limit**: `update_deposit_limit` to 7 lamports, signed
    by the tree's authority, is accepted, and only the tree's limit changes. -/
theorem ex_admin_step {s₁ : State} {tree : merkle_tree.MerkleTreeAccount} {l : U64}
    (hT : s₁ treeA = ⟨l, deployment.programId, .treeAccount tree⟩) (hTb : tree.bump = 255#u8)
    (hauth : tree.authority = adminKey) :
    step deployment s₁ adminEnv udlIx =
      .ok (s₁.set treeA ⟨l, deployment.programId,
        .treeAccount { tree with max_deposit_amount := 7#u64 }⟩, []) := by
  have hd : (s₁ treeA).data = .treeAccount tree := by rw [hT]
  have hv : UpdateDepositLimitAccountsValid deployment.toAddresses s₁ adminEnv.toTxContext
      ⟨treeA, adminKey⟩ tree := by
    refine ⟨⟨⟨by rw [hT], hd⟩, ?_, hauth⟩, by simp [adminEnv]⟩
    show treeA = deployment.createProgramAddress (merkleTreeSeeds ++ [tree.bump])
    rw [hTb]; rfl
  show (do let s' ← execUpdateDepositLimit deployment s₁ adminEnv ⟨treeA, adminKey⟩ 7#u64
           pure (s', [])) = _
  unfold execUpdateDepositLimit
  simp only [hd]
  rw [if_neg (not_not.mpr hv), hT]
  rfl

/-- The tree's authority after the example `initialize` is the admin. -/
theorem ex_init_authority {s₁ : State} {tree : merkle_tree.MerkleTreeAccount} {l : U64}
    (hinit : execInitialize deployment exS0 adminEnv exInitA = .ok s₁)
    (hT : s₁ treeA = ⟨l, deployment.programId, .treeAccount tree⟩) :
    tree.authority = adminKey := by
  have hpid : deployment.programId ≠ systemProgram := by unfold deployment; decide +kernel
  have hdist := singleton_pdas_distinct_of _ _ _ ex_fixed_addresses
  obtain ⟨-, params, -, hI, -, hcfg, -⟩ :=
    init_between (rent := rent) hdist hpid rfl (adminTx_rentPositive _ rfl)
      (fun k h => exGenesis k h.1) exHashesAgree.zeroBytes_agree hinit
  have h1 := params.limitAuthority_init
  rw [hcfg, hI] at h1
  have h2 : toPubkey tree.authority = toPubkey adminKey := by
    have htree : s₁.treeAccount deployment.treeAddress = tree := by
      show (match (s₁ treeA).data with | .treeAccount t => t | _ => _) = tree
      rw [hT]
    rw [← htree]
    exact h1
  simpa [fromPubkey_toPubkey] using congrArg fromPubkey h2

/-- **The authority can change the fee settings**: `update_global_config` setting the
    withdrawal fee rate to 5000 basis points and the fee error margin to 0, signed by the
    config's authority, is accepted, and only these two change. -/
theorem ex_ugc_step {s : State} {config : admin.GlobalConfig} {l : U64}
    (hC : s configA = ⟨l, deployment.programId, .globalConfig config⟩) (hcb : config.bump = 255#u8)
    (hauth : config.authority = adminKey) :
    step deployment s adminEnv ugcIx =
      .ok (s.set configA ⟨l, deployment.programId, .globalConfig
        { config with withdrawal_fee_rate := 5000#u16, fee_error_margin := 0#u16 }⟩, []) := by
  have hd : (s configA).data = .globalConfig config := by rw [hC]
  have hv : UpdateGlobalConfigAccountsValid deployment.toAddresses s adminEnv.toTxContext
      ⟨configA, adminKey⟩ config := by
    refine ⟨⟨⟨by rw [hC], hd⟩, ?_, hauth⟩, by simp [adminEnv]⟩
    show configA = deployment.createProgramAddress (globalConfigSeeds ++ [config.bump])
    rw [hcb]; rfl
  have hugc : admin.update_global_config config none (some 5000#u16) (some 0#u16)
      = ok (.Ok (), { config with withdrawal_fee_rate := 5000#u16, fee_error_margin := 0#u16 }) := by
    have h1 : (5000#u16 : U16) ≤ admin.MAX_BASIS_POINTS := by
      simp [admin.MAX_BASIS_POINTS, UScalar.le_equiv]
    have h2 : (0#u16 : U16) ≤ admin.MAX_BASIS_POINTS := by
      simp [admin.MAX_BASIS_POINTS, UScalar.le_equiv]
    unfold admin.update_global_config
    simp only [if_pos h1, if_pos h2]
  show (do
      let s' ← execUpdateGlobalConfig deployment s adminEnv ⟨configA, adminKey⟩ none
        (some 5000#u16) (some 0#u16)
      pure (s', [])) = _
  unfold execUpdateGlobalConfig
  simp only [hd]
  rw [if_neg (not_not.mpr hv), hugc, hC]
  rfl

/-- The config's authority after the example `initialize` is the admin. -/
theorem ex_init_config_authority {s₁ : State} {config : admin.GlobalConfig} {l : U64}
    (hinit : execInitialize deployment exS0 adminEnv exInitA = .ok s₁)
    (hC : s₁ configA = ⟨l, deployment.programId, .globalConfig config⟩) :
    config.authority = adminKey := by
  have hpid : deployment.programId ≠ systemProgram := by unfold deployment; decide +kernel
  have hdist := singleton_pdas_distinct_of _ _ _ ex_fixed_addresses
  obtain ⟨-, params, -, hI, -, hcfg, -⟩ :=
    init_between (rent := rent) hdist hpid rfl (adminTx_rentPositive _ rfl)
      (fun k h => exGenesis k h.1) exHashesAgree.zeroBytes_agree hinit
  have h1 := params.authority_init
  rw [hcfg, hI] at h1
  have h2 : toPubkey config.authority = toPubkey adminKey := by
    have hconfig : s₁.configAccount deployment.configAddress = config := by
      show (match (s₁ configA).data with | .globalConfig c => c | _ => _) = config
      rw [hC]
    rw [← hconfig]
    exact h1
  simpa [fromPubkey_toPubkey] using congrArg fromPubkey h2

end Connection.Example
