import Connection.Proofs.Records
import Connection.Proofs.StepComplete
open Aeneas Aeneas.Std Result PrivacyCash.Model

/-! # Proofs: completeness over runs

NOT FOR REVIEW. Every spec run (of this deployment, without transactions of findings L1 and A0)
is the image of a code run: `initialize`, the admin instructions and the outside actions
can do every change the spec allows between transactions, and `transact` every transaction.

The code run is built step by step. It keeps every account either the program's (owned by it,
with one of its account types) or a plain system account (`Tidy`), which gives the premises of
`transact`'s completeness (`PdasOnlyByProgram`, `SignerIsPlain`). -/

namespace Connection

/-! ## Spec transactions as code transactions -/

/-- `bytesToArray n bs`: `toArray? n bs`, or the all-zero array if `bs` does not have exactly `n`
    bytes. -/
def bytesToArray (n : Usize) (bs : Spec.Bytes) : Std.Array U8 n :=
  (toArray? n bs).getD (Std.Array.repeat n 0#u8)

/-- `fromSpecProofOrZero inputs`: `fromSpecProof? inputs` with all-zero arrays for bytes of the
    wrong length, so that every spec transaction gives a code proof. Equal to `fromSpecProof?`
    under the spec's preconditions (`fromSpecProof?_eq_some`). -/
def fromSpecProofOrZero (inputs : Spec.TxInputs) : CodeModel.Proof where
  proof_a := bytesToArray 64#usize inputs.π.A
  proof_b := bytesToArray 128#usize inputs.π.B
  proof_c := bytesToArray 64#usize inputs.π.C
  root := bytesToArray 32#usize (inputs.pubInputBytes 0)
  public_amount := bytesToArray 32#usize (inputs.pubInputBytes 1)
  ext_data_hash := bytesToArray 32#usize (inputs.pubInputBytes 2)
  input_nullifiers := Std.Array.make 2#usize
    [bytesToArray 32#usize (inputs.pubInputBytes 3), bytesToArray 32#usize (inputs.pubInputBytes 4)]
  output_commitments := Std.Array.make 2#usize
    [bytesToArray 32#usize (inputs.pubInputBytes 5), bytesToArray 32#usize (inputs.pubInputBytes 6)]

/-- `fromSpecAccounts d inputs`: the accounts the code transaction lists: the tree, pool and
    config, the four nullifier addresses (as Anchor requires), and the spec's signer, recipient
    and fee recipient. -/
def fromSpecAccounts (d : Deployment) (inputs : Spec.TxInputs) : TransactAccounts where
  treeAccount := d.treeAddress
  nullifier0 := d.pda (nullifier0Seeds (fromSpecProofOrZero inputs).input_nullifiers.val[0]!)
  nullifier1 := d.pda (nullifier1Seeds (fromSpecProofOrZero inputs).input_nullifiers.val[1]!)
  nullifier2 := d.pda (nullifier0Seeds (fromSpecProofOrZero inputs).input_nullifiers.val[1]!)
  nullifier3 := d.pda (nullifier1Seeds (fromSpecProofOrZero inputs).input_nullifiers.val[0]!)
  treeTokenAccount := d.poolAddress
  globalConfig := d.configAddress
  recipient := fromPubkey inputs.A
  feeRecipientAccount := fromPubkey inputs.t
  signer := fromPubkey inputs.s
  systemProgram := systemProgram

/-- `fromSpecTransact d inputs`: the code's `transact` for a spec transaction, with the external
    amount as an `i64` and the fee as a `u64`. -/
def fromSpecTransact (d : Deployment) (inputs : Spec.TxInputs) : Instruction :=
  .transact (fromSpecAccounts d inputs) (fromSpecProofOrZero inputs) ⟨BitVec.ofInt 64 inputs.extAmt⟩
    ⟨BitVec.ofNat 64 inputs.f⟩ (toSlice inputs.encOut0) (toSlice inputs.encOut1)

/-! ## The code's `initialize` returns -/

theorem checkAdmin_complete {auth : Pubkey} {adm : Option Pubkey}
    (h : ∀ k, adm = some k → auth = k) : zkcash_core.admin.check_admin auth adm = ok (.Ok ()) := by
  unfold zkcash_core.admin.check_admin
  cases adm with
  | none => rfl
  | some k =>
    simp only
    obtain ⟨b, hb, hiff⟩ := (WP.spec_equiv_exists _ _).mp (arrayEqU8Spec auth k)
    rw [hb, bind_tc_ok]
    have : b = true := hiff.mpr (h k rfl)
    subst this; rfl

theorem initTree_complete {H : zkcash_core.merkle_tree.Hasher Unit}
    {z : Std.Array (Std.Array U8 32#usize) 41#usize} (hzb : H.zero_bytes = ok z)
    (t0 : zkcash_core.merkle_tree.MerkleTreeAccount) (auth : Pubkey) (b : U8) (m : U64) :
    ∃ t, zkcash_core.admin.init_tree H t0 auth b m = ok (.Ok (), t) := by
  have hspec : zkcash_core.admin.init_tree H t0 auth b m ⦃ r => r.1 = .Ok () ⦄ := by
    unfold zkcash_core.admin.init_tree zkcash_core.merkle_tree.initialize
    step*
    rw [hzb, bind_tc_ok]
    have hh : height.val = 26 := by
      simp [zkcash_core.admin.MERKLE_TREE_HEIGHT] at height_post; scalar_tac
    refine WP.spec_bind (Pₘ := fun _ => True) ?_ ?_
    · unfold zkcash_core.merkle_tree.initialize_loop
      apply loop.spec_decr_nat
        (fun x : (core.ops.range.Range Usize) × (Std.Array (Std.Array U8 32#usize) 26#usize) =>
          26 - x.1.start.val)
        (fun x => x.1.start.val ≤ 26 ∧ x.1.end.val = 26)
      · rintro ⟨it, a⟩ ⟨hk, hend⟩
        dsimp only at hk hend ⊢
        unfold zkcash_core.merkle_tree.initialize_loop.body
        step
        by_cases hlt : it.start.val < it.end.val
        · rw [if_pos hlt] at o_post
          obtain ⟨rfl, hs1⟩ := o_post
          simp only
          step*
        · rw [if_neg hlt] at o_post
          obtain ⟨rfl, -⟩ := o_post
          simp
      · exact ⟨by simp, by simpa using hh⟩
    · intro _ _
      step*
  obtain ⟨⟨r, t⟩, hr, h1⟩ := (WP.spec_equiv_exists _ _).mp hspec
  simp only at h1; subst h1
  exact ⟨t, hr⟩

end Connection

namespace Connection

theorem adminInitialize_complete {H : zkcash_core.merkle_tree.Hasher Unit}
    {z : Std.Array (Std.Array U8 32#usize) 41#usize} (hzb : H.zero_bytes = ok z)
    (t0 : zkcash_core.merkle_tree.MerkleTreeAccount) (tk0 : zkcash_core.admin.TreeTokenAccount)
    (c0 : zkcash_core.admin.GlobalConfig) (auth : Pubkey) (b1 b2 b3 : U8) :
    ∃ t tk c, zkcash_core.admin.initialize H t0 tk0 c0 auth b1 b2 b3 = ok (.Ok (), t, tk, c) := by
  obtain ⟨t, ht⟩ := initTree_complete hzb t0 auth b1 zkcash_core.admin.DEFAULT_MAX_DEPOSIT_AMOUNT
  refine ⟨t, ⟨auth, b2⟩, ⟨auth, 0#u16, 25#u16, 500#u16, b3⟩, ?_⟩
  unfold zkcash_core.admin.initialize
  rw [ht]
  simp [core.result.Result.Insts.CoreOpsTry.branch]

/-- `setOD s k o dt`: `s` with account `k` given owner `o` and data `dt` (its lamports kept). -/
def setOD (s : State) (k o : Pubkey) (dt : AccountData) : State :=
  s.set k { s k with owner := o, data := dt }

@[simp] theorem setOD_lamports (s : State) (k o : Pubkey) (dt : AccountData) (x : Pubkey) :
    (setOD s k o dt x).lamports = (s x).lamports := by
  unfold setOD State.set; split_ifs with h <;> simp [h]

theorem setOD_same (s : State) (k o : Pubkey) (dt : AccountData) :
    setOD s k o dt k = { s k with owner := o, data := dt } := by simp [setOD]

theorem setOD_other (s : State) {k x : Pubkey} (o : Pubkey) (dt : AccountData) (h : x ≠ k) :
    setOD s k o dt x = s x := by simp [setOD, State.set, h]

theorem exb' {ε α β : Type} (a : α) (f : α → Except ε β) : (Except.ok a >>= f) = f a := rfl

/-- Anchor `init` of an address already holding at least its rent (and paid by another account):
    nothing is transferred, the account just becomes the program's. -/
theorem initAccount_funded {pid : Pubkey} {s : State} {mb : Nat → U64} {payer key : Pubkey}
    {space : Nat} {data : AccountData} (hfund : (mb space).val ≤ (s key).lamports.val)
    (hpos : 0 < (mb space).val) (hpk : payer ≠ key) :
    s.initAccount pid mb payer key space data = some (setOD s key pid data) := by
  unfold State.initAccount
  have h0 : (s key).lamports.val ≠ 0 := by omega
  have ht : max (mb space).val 1 - (s key).lamports.val = 0 := by omega
  simp only [if_neg h0, if_neg hpk, ht, if_pos]
  rfl

/-! ## Every account the program's, or a plain system account -/

/-- `Tidy d s`: every account is either the program's (owned by it, with one of its account types)
    or a plain system account (owned by the System Program, no data). The code runs built here
    keep this. -/
def Tidy (d : Deployment) (s : State) : Prop :=
  ∀ k, ((s k).owner = d.programId ∧ (s k).data.isProgramData = true) ∨
    ((s k).owner = systemProgram ∧ (s k).data = .empty)

/-! ## `initialize`: the genesis and the instruction -/

/-- The genesis state for a spec run with balances `bal`: every account a plain system account
    holding its spec balance, except the pool, the config and the tree, which hold exactly their
    rent (so `initialize` transfers nothing). -/
def genesisFor (d : Deployment) (rent : Nat → U64) (bal : Spec.Pubkey → ℕ) : State := fun k =>
  { lamports := if k = d.poolAddress then rent treeTokenAccountSpace
      else if k = d.configAddress then rent globalConfigSpace
      else if k = d.treeAddress then rent treeAccountSpace
      else ⟨BitVec.ofNat 64 (bal (toPubkey k))⟩
    owner := systemProgram, data := .empty }

/-- `initialize`'s accounts, with authority `auth`. -/
def initAccounts (d : Deployment) (auth : Pubkey) : InitializeAccounts :=
  ⟨d.treeAddress, d.poolAddress, d.configAddress, auth, systemProgram⟩

/-- A transaction signed by `signers`, seeing the rent `rent`. -/
def txWith (rent : Nat → U64) (signers : List Pubkey) : TxEnv :=
  { toTxContext := ⟨signers⟩, minimumBalance := some rent }

theorem txWith_rentPositive {rent : Nat → U64} (hpos : ∀ n, 0 < (rent n).val) (signers : List Pubkey) :
    (txWith rent signers).RentPositive := by
  intro mb h n; cases h; exact hpos n

end Connection

namespace Connection

/-- Two start parameters with the same initializer have the same config: `initialize` sets the
    authorities to the initializer and every setting to its default. -/
theorem InitParams.cfg_eq {p q : Spec.InitParams} (h : p.initializer = q.initializer) :
    p.cfg = q.cfg := by
  have h1 := p.authority_init; have h2 := p.limitAuthority_init
  have h3 := q.authority_init; have h4 := q.limitAuthority_init
  have h5 := p.depositFeeRate_default; have h6 := q.depositFeeRate_default
  have h7 := p.withdrawalFeeRate_default; have h8 := q.withdrawalFeeRate_default
  have h9 := p.feeErrorMargin_default; have h10 := q.feeErrorMargin_default
  have h11 := p.maxDepositLimit_default; have h12 := q.maxDepositLimit_default
  cases hp : p.cfg; cases hq : q.cfg
  rw [hp] at h1 h2 h5 h7 h9 h11; rw [hq] at h3 h4 h6 h8 h10 h12
  simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h]

theorem fromPubkey_ne {x : Spec.Pubkey} {k : Pubkey} (h : x ≠ toPubkey k) : fromPubkey x ≠ k :=
  fun e => h (by rw [← e, toPubkey_fromPubkey])

section
variable [Spec.PoseidonHashes] [Spec.Sha]

/-- **`initialize` does what the spec's `initWorld` says.** From the genesis for the run's start
    parameters, `initialize` (signed by the run's signers, with the run's initializer as
    authority) is accepted, and leaves the world `initWorld params`, every account the program's
    or plain. -/
theorem init_complete {d : Deployment} {rent : Nat → U64} {params : Spec.InitParams}
    (hpid : d.programId ≠ systemProgram) (hashes : HashesAgree d) (hpos : ∀ n, 0 < (rent n).val)
    (hdist : d.treeAddress ≠ d.poolAddress ∧ d.treeAddress ≠ d.configAddress ∧ d.poolAddress ≠ d.configAddress)
    (dep : params.deploymentData = toDeploymentData d rent) :
    Genesis d.programId (genesisFor d rent params.balances) ∧
    ∃ s₁, step d (genesisFor d rent params.balances) (txWith rent (params.signers.map fromPubkey))
        (.initialize (initAccounts d (fromPubkey params.initializer))) = .ok (s₁, []) ∧
      toWorld d rent s₁ = Spec.initWorld params ∧ Tidy d s₁ ∧ Initialized d s₁ := by
  set s₀ := genesisFor d rent params.balances with hs₀
  set tx := txWith rent (params.signers.map fromPubkey) with htx
  set auth := fromPubkey params.initializer with hauth
  set a := initAccounts d auth with ha
  obtain ⟨dtp, dtc, dpc⟩ := hdist
  have hgen : Genesis d.programId s₀ := fun k e => hpid (by rw [← e]; rfl)
  refine ⟨hgen, ?_⟩
  -- the initializer is none of the three accounts
  obtain ⟨np, nt, nc⟩ := params.initializer_not_created
  rw [deployment_pool dep] at np
  rw [deployment_treeAccount dep] at nt
  rw [deployment_configAccount dep] at nc
  have ap : auth ≠ d.poolAddress := fromPubkey_ne np
  have at' : auth ≠ d.treeAddress := fromPubkey_ne nt
  have ac : auth ≠ d.configAddress := fromPubkey_ne nc
  -- the genesis balances of the three accounts
  have l0p : (s₀ d.poolAddress).lamports = rent treeTokenAccountSpace := by simp [hs₀, genesisFor]
  have l0c : (s₀ d.configAddress).lamports = rent globalConfigSpace := by
    simp [hs₀, genesisFor, Ne.symm dpc]
  have l0t : (s₀ d.treeAddress).lamports = rent treeAccountSpace := by
    simp [hs₀, genesisFor, dtp, dtc]
  -- the account checks
  have hv : InitializeAccountsValid d.toAddresses s₀ tx.toTxContext a := by
    refine ⟨⟨rfl, ?_, ?_⟩, ⟨rfl, ?_, ?_⟩, ⟨rfl, ?_, ?_⟩, ?_, rfl⟩ <;> try rfl
    exact List.mem_map_of_mem params.initializer_signed
  -- the three inits: nothing is transferred
  set s₀₁ := setOD s₀ d.treeAddress d.programId (.treeAccount zeroTree) with hs₀₁
  set s₀₂ := setOD s₀₁ d.poolAddress d.programId (.treeToken ⟨Std.Array.repeat 32#usize 0#u8, 0#u8⟩)
    with hs₀₂
  set s₁ := setOD s₀₂ d.configAddress d.programId
    (.globalConfig ⟨Std.Array.repeat 32#usize 0#u8, 0#u16, 0#u16, 0#u16, 0#u8⟩) with hs₁
  have i1 : s₀.initAccount d.programId rent auth d.treeAddress treeAccountSpace (.treeAccount zeroTree)
      = some s₀₁ := initAccount_funded (by rw [l0t]) (hpos _) at'
  have i2 : s₀₁.initAccount d.programId rent auth d.poolAddress treeTokenAccountSpace
      (.treeToken ⟨Std.Array.repeat 32#usize 0#u8, 0#u8⟩) = some s₀₂ := by
    refine initAccount_funded ?_ (hpos _) ap
    rw [hs₀₁, setOD_lamports, l0p]
  have i3 : s₀₂.initAccount d.programId rent auth d.configAddress globalConfigSpace
      (.globalConfig ⟨Std.Array.repeat 32#usize 0#u8, 0#u16, 0#u16, 0#u16, 0#u8⟩) = some s₁ := by
    refine initAccount_funded ?_ (hpos _) ac
    rw [hs₀₂, setOD_lamports, hs₀₁, setOD_lamports, l0c]
  obtain ⟨z, hzb, -⟩ := hashes.zeroBytes
  obtain ⟨tree, token, config, hres⟩ := adminInitialize_complete hzb zeroTree
    ⟨Std.Array.repeat 32#usize 0#u8, 0#u8⟩ ⟨Std.Array.repeat 32#usize 0#u8, 0#u16, 0#u16, 0#u16, 0#u8⟩
    auth (d.canonicalBump merkleTreeSeeds) (d.canonicalBump treeTokenSeeds)
    (d.canonicalBump globalConfigSeeds)
  have hadm : zkcash_core.admin.check_admin auth d.adminPubkey = ok (.Ok ()) := by
    apply checkAdmin_complete
    intro k hk
    have := params.admin_init (toPubkey k) (by rw [deployment_admin dep, hk]; rfl)
    rw [hauth, this, fromPubkey_toPubkey]
  set s₂ := setOD s₁ d.treeAddress (s₁ d.treeAddress).owner (.treeAccount tree) with hs₂
  set s₃ := setOD s₂ d.poolAddress (s₂ d.poolAddress).owner (.treeToken token) with hs₃
  set s₄ := setOD s₃ d.configAddress (s₃ d.configAddress).owner (.globalConfig config) with hs₄
  -- lamports never change
  have hlam : ∀ k, (s₄ k).lamports = (s₀ k).lamports := by
    intro k
    simp only [hs₄, hs₃, hs₂, hs₁, hs₀₂, hs₀₁, setOD_lamports]
  have hexec : execInitialize d s₀ tx a = .ok s₄ := by
    unfold execInitialize
    rw [if_neg (not_not.mpr hv)]
    have hA : a.authority = auth := rfl
    have hT : a.treeAccount = d.treeAddress := rfl
    have hP : a.treeTokenAccount = d.poolAddress := rfl
    have hC : a.globalConfig = d.configAddress := rfl
    split
    · rename_i h; simp [htx, txWith] at h
    rename_i mb hmb
    have hmr : mb = rent := by simp [htx, txWith] at hmb; exact hmb.symm
    subst hmr
    split
    · rename_i h
      rw [hA, hT, hP, hC, i1, Option.bind_some, i2, Option.bind_some, i3] at h; cases h
    rename_i s₁' h
    rw [hA, hT, hP, hC, i1, Option.bind_some, i2, Option.bind_some, i3] at h
    cases h
    rw [hA]
    rw [show ofResult (zkcash_core.admin.check_admin auth d.adminPubkey) = .ok (.Ok ()) by
      simp [ofResult, hadm, Option.ofResult], exb']
    rw [show ofResult (zkcash_core.admin.initialize d.crypto.hasher zeroTree
        ⟨Std.Array.repeat 32#usize 0#u8, 0#u8⟩
        ⟨Std.Array.repeat 32#usize 0#u8, 0#u16, 0#u16, 0#u16, 0#u8⟩ auth
        (d.canonicalBump merkleTreeSeeds) (d.canonicalBump treeTokenSeeds)
        (d.canonicalBump globalConfigSeeds)) = .ok (.Ok (), tree, token, config) by
      simp [ofResult, hres, Option.ofResult], exb']
    unfold checkBalanced
    have : s₄.totalLamports [a.treeAccount, a.treeTokenAccount, a.globalConfig, a.authority,
        a.systemProgram] = s₀.totalLamports [a.treeAccount, a.treeTokenAccount, a.globalConfig,
        a.authority, a.systemProgram] := by
      unfold State.totalLamports; simp only [hlam]
    exact if_pos this
  have hnoNull : ∀ k, ¬ d.IsNullifierAccount s₀ k := fun k ⟨ho, _⟩ => hpid (by rw [← ho]; rfl)
  obtain ⟨hi, params', pdep, p5, p6, p7, p8, heq, -⟩ :=
    init_between ⟨dtp, dtc, dpc⟩ hpid rfl hpos hnoNull hashes.zeroBytes_agree hexec
  refine ⟨s₄, ?_, ?_, ?_, hi⟩
  · show (do let s' ← execInitialize d s₀ tx a; pure (s', [])) = _
    rw [hexec]; rfl
  · -- the world is `initWorld params`
    have hcfg : (toWorld d rent s₄).state.config = params.cfg := by
      rw [← p7]
      exact InitParams.cfg_eq (by rw [p5]; exact toPubkey_fromPubkey _)
    have hbal : (toWorld d rent s₄).balances = (Spec.initWorld params).balances := by
      funext x
      show (s₄ (fromPubkey x)).lamports.val = _
      rw [hlam]
      simp only [Spec.initWorld, Function.update_apply, hs₀, genesisFor]
      by_cases hxp : x = params.pool
      · have : fromPubkey x = d.poolAddress := by
          rw [hxp, deployment_pool dep, fromPubkey_toPubkey]
        rw [if_pos this, if_pos hxp]; exact (deployment_rentExemptMin dep).symm
      have hxp' : fromPubkey x ≠ d.poolAddress :=
        fun e => hxp (by rw [deployment_pool dep, ← e, toPubkey_fromPubkey])
      by_cases hxc : x = params.configAccount
      · have : fromPubkey x = d.configAddress := by
          rw [hxc, deployment_configAccount dep, fromPubkey_toPubkey]
        rw [if_neg hxp', if_pos this, if_neg hxp, if_pos hxc]
        exact (deployment_configRent dep).symm
      have hxc' : fromPubkey x ≠ d.configAddress :=
        fun e => hxc (by rw [deployment_configAccount dep, ← e, toPubkey_fromPubkey])
      by_cases hxt : x = params.treeAccount
      · have : fromPubkey x = d.treeAddress := by
          rw [hxt, deployment_treeAccount dep, fromPubkey_toPubkey]
        rw [if_neg hxp', if_neg hxc', if_pos this, if_neg hxp, if_neg hxc, if_pos hxt]
        exact (deployment_treeRent dep).symm
      have hxt' : fromPubkey x ≠ d.treeAddress :=
        fun e => hxt (by rw [deployment_treeAccount dep, ← e, toPubkey_fromPubkey])
      rw [if_neg hxp', if_neg hxc', if_neg hxt', if_neg hxp, if_neg hxc, if_neg hxt,
        toPubkey_fromPubkey]
      show (BitVec.ofNat 64 (params.balances x)).toNat = params.balances x
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (params.balances_fit x)
    rw [heq]
    show Spec.World.mk (Spec.State.mk Spec.initTree ∅ params'.pool params'.nullifierAddr
        (toWorld d rent s₄).state.config params'.treeAccount params'.configAccount)
        (toWorld d rent s₄).balances params'.rentExemptMin params'.nullifierRent =
      Spec.World.mk (Spec.State.mk Spec.initTree ∅ params.pool params.nullifierAddr
        params.cfg params.treeAccount params.configAccount)
        (Spec.initWorld params).balances params.rentExemptMin params.nullifierRent
    rw [hcfg, hbal, deployment_pool pdep, deployment_nullifierAddr pdep,
      deployment_rentExemptMin pdep, deployment_nullifierRent pdep, deployment_treeAccount pdep,
      deployment_configAccount pdep, deployment_pool dep, deployment_nullifierAddr dep,
      deployment_rentExemptMin dep, deployment_nullifierRent dep, deployment_treeAccount dep,
      deployment_configAccount dep]
  · -- every account the program's or plain
    intro k
    by_cases hkc : k = d.configAddress
    · left; subst hkc
      simp only [hs₄, setOD_same]
      refine ⟨?_, rfl⟩
      rw [hs₃, setOD_other _ _ _ (Ne.symm dpc), hs₂, setOD_other _ _ _ (Ne.symm dtc), hs₁, setOD_same]
    by_cases hkp : k = d.poolAddress
    · left; subst hkp
      simp only [hs₄, setOD_other _ _ _ dpc, hs₃, setOD_same]
      refine ⟨?_, rfl⟩
      rw [hs₂, setOD_other _ _ _ (Ne.symm dtp), hs₁, setOD_other _ _ _ dpc, hs₀₂, setOD_same]
    by_cases hkt : k = d.treeAddress
    · left; subst hkt
      simp only [hs₄, setOD_other _ _ _ dtc, hs₃, setOD_other _ _ _ dtp, hs₂, setOD_same]
      refine ⟨?_, rfl⟩
      rw [hs₁, setOD_other _ _ _ dtc, hs₀₂, setOD_other _ _ _ dtp, hs₀₁, setOD_same]
    right
    rw [hs₄, setOD_other _ _ _ hkc, hs₃, setOD_other _ _ _ hkp, hs₂, setOD_other _ _ _ hkt, hs₁,
      setOD_other _ _ _ hkc, hs₀₂, setOD_other _ _ _ hkp, hs₀₁, setOD_other _ _ _ hkt]
    exact ⟨rfl, rfl⟩

end
end Connection

namespace Connection

/-! ## Outside actions -/

/-- Two states whose accounts have the same owners and data map to the same spec state. -/
theorem toWorld_state_congr {d : Deployment} {rent : Nat → U64} {s s' : State}
    (h : ∀ k, (s' k).owner = (s k).owner ∧ (s' k).data = (s k).data) :
    (toWorld d rent s').state = (toWorld d rent s).state := by
  have hd : ∀ k, (s' k).data = (s k).data := fun k => (h k).2
  have hn : nullifierAccountsOf d s' = nullifierAccountsOf d s := by
    ext x
    rw [mem_nullifierAccountsOf, mem_nullifierAccountsOf]
    simp only [PrivacyCash.Model.Deployment.IsNullifierAccount, (h _).1, (h _).2]
  simp only [toWorld, PrivacyCash.Model.State.treeAccount, PrivacyCash.Model.State.configAccount, hd, hn]

/-- In a well-formed state, an account the program owns with one of its account types is one of
    the spec's program accounts. -/
theorem programAccount_of_owned {d : Deployment} {rent : Nat → U64} {s : State} {k : Pubkey}
    (wf : WellFormed d s) (ho : (s k).owner = d.programId) (hd : (s k).data.isProgramData = true) :
    (toWorld d rent s).state.IsProgramAccount (toPubkey k) := by
  cases hk : (s k).data with
  | empty => rw [hk] at hd; cases hd
  | foreign => rw [hk] at hd; cases hd
  | treeAccount t =>
    have := (wf.tree k t ⟨ho, hk⟩).1
    exact Or.inr (Or.inr (Or.inl (by rw [this]; rfl)))
  | treeToken p =>
    have := (wf.pool k p ⟨ho, hk⟩).1
    exact Or.inl (by rw [this]; rfl)
  | globalConfig c =>
    have := (wf.config k c ⟨ho, hk⟩).1
    exact Or.inr (Or.inr (Or.inr (by rw [this]; rfl)))
  | nullifier b =>
    refine Or.inr (Or.inl ?_)
    show toPubkey k ∈ nullifierAccountsOf d s
    rw [mem_nullifierAccountsOf, fromPubkey_toPubkey]
    exact ⟨ho, b, hk⟩

/-- **Outside actions can do every balance change the spec allows.** From a well-formed tidy
    state, for allowed new balances `b` (the config unchanged), an outside action reaches exactly
    the spec's world with these balances, and stays tidy. -/
theorem env_complete {d : Deployment} {rent : Nat → U64} {s : State}
    (wf : WellFormed d s) (tidy : Tidy d s) (b : Spec.UpdatedValuesBetweenTransacts)
    (hb : b.Allowed (toWorld d rent s)) (hcfg : b.config = (toWorld d rent s).state.config) :
    ∃ s', EnvStep d.programId s s' ∧ toWorld d rent s' = (toWorld d rent s).withUpdatedValues b ∧
      Tidy d s' := by
  let s' : State := fun k => { s k with lamports := ⟨BitVec.ofNat 64 (b.balances (toPubkey k))⟩ }
  have hlam : ∀ x, (s' (fromPubkey x)).lamports.val = b.balances x := by
    intro x
    show (BitVec.ofNat 64 (b.balances (toPubkey (fromPubkey x)))).toNat = _
    rw [BitVec.toNat_ofNat, toPubkey_fromPubkey]
    exact Nat.mod_eq_of_lt (hb.balancesFit x)
  have hod : ∀ k, (s' k).owner = (s k).owner ∧ (s' k).data = (s k).data := fun _ => ⟨rfl, rfl⟩
  refine ⟨s', fun k => ⟨fun ho => ⟨ho, rfl, ?_⟩, fun ho => ?_⟩, ?_, fun k => ?_⟩
  · -- the program's accounts only gain
    have hd : (s k).data.isProgramData = true := by
      rcases tidy k with ⟨-, h⟩ | ⟨h, -⟩
      · exact h
      · exact absurd (h.symm.trans ho) (Ne.symm wf.programNotSystem)
    have hg := hb.programAccountsGain _ (programAccount_of_owned (rent := rent) wf ho hd)
    have := hlam (toPubkey k)
    rw [fromPubkey_toPubkey] at this
    rw [this]
    have hg' : s.lamports (fromPubkey (toPubkey k)) ≤ b.balances (toPubkey k) := hg
    rw [fromPubkey_toPubkey] at hg'
    exact hg'
  · -- the other accounts are plain
    show (s k).data.isProgramData = false
    rcases tidy k with ⟨h, -⟩ | ⟨-, h⟩
    · exact absurd h ho
    · rw [h]; rfl
  · -- the world
    have hst := toWorld_state_congr (d := d) (rent := rent) hod
    show Spec.World.mk _ _ _ _ = Spec.World.mk _ _ _ _
    congr 1
    · show (toWorld d rent s').state = { (toWorld d rent s).state with config := b.config }
      rw [hst, hcfg]
    · funext x; exact hlam x
  · rw [(hod k).1, (hod k).2]; exact tidy k

end Connection

namespace Connection

/-! ## Admin instructions -/

/-- No admin changes change nothing. -/
theorem reach_nil {c₁ c₂ : Spec.config} (h : Spec.ReachableByAdminChanges [] c₁ c₂) :
    c₁ = c₂ := by
  have key : ∀ chs c₁ c₂, Spec.ReachableByAdminChanges chs c₁ c₂ → chs = [] → c₁ = c₂ := by
    intro chs c₁ c₂ hr
    induction hr with
    | noChange => intro _; rfl
    | extend ch' _ _ _ => intro heq; simp at heq
  exact key _ _ _ h rfl

/-- One admin change that reaches `c₂` from `c₁` is accepted on `c₁` with result `c₂`. -/
theorem reach_single {ch : Spec.AdminChange} {c₁ c₂ : Spec.config}
    (h : Spec.ReachableByAdminChanges [ch] c₁ c₂) : ch.apply c₁ = .accepted c₂ := by
  have key : ∀ chs c₁ c₂, Spec.ReachableByAdminChanges chs c₁ c₂ → chs = [ch] →
      ch.apply c₁ = .accepted c₂ := by
    intro chs c₁ c₂ hr
    induction hr with
    | noChange => intro h; cases h
    | extend ch' hr ha _ =>
      intro heq
      rename_i chs₀ _ _ _
      have hl := congrArg List.length heq
      simp only [List.length_append, List.length_singleton, Nat.add_eq_right] at hl
      rw [List.length_eq_zero_iff] at hl
      subst hl
      simp only [List.nil_append, List.cons.injEq, and_true] at heq
      subst heq
      rw [reach_nil hr]
      exact ha
  exact key _ _ _ h rfl

theorem signers_roundtrip (l : List Spec.Pubkey) : (l.map fromPubkey).map toPubkey = l := by
  simp [List.map_map, Function.comp_def, toPubkey_fromPubkey]

/-- The deposit limit of the admin change as the code's argument. -/
def limitArg (l : ℕ) : U64 := ⟨BitVec.ofNat 64 l⟩

theorem limitArg_val {l : ℕ} (h : l < 2 ^ 64) : (limitArg l).val = l := by
  show (BitVec.ofNat 64 l).toNat = l
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

/-- A fee setting of the admin change as the code's argument. -/
def rateArg (r : ℕ) : U16 := ⟨BitVec.ofNat 16 r⟩

theorem rateArg_val {r : ℕ} (h : r ≤ 10000) : (rateArg r).val = r := by
  show (BitVec.ofNat 16 r).toNat = r
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)

/-- The code's instruction for a spec admin change, on state `s`: `update_deposit_limit` on the
    tree, or `update_global_config` on the config, by the authority stored there. -/
def adminIx (d : Deployment) (s : State) : Spec.AdminAction → Instruction
  | .depositLimit l => .updateDepositLimit ⟨d.treeAddress, (s.treeAccount d.treeAddress).authority⟩ (limitArg l)
  | .feeSettings dr wr m => .updateGlobalConfig ⟨d.configAddress, (s.configAccount d.configAddress).authority⟩
      (some (rateArg dr)) (some (rateArg wr)) (some (rateArg m))

end Connection

namespace Connection

/-- `update_global_config` with three settings, each at most 10000, returns. -/
theorem ugc_complete (c : zkcash_core.admin.GlobalConfig) {dr wr m : U16}
    (hd : dr.val ≤ 10000) (hw : wr.val ≤ 10000) (hm : m.val ≤ 10000) :
    zkcash_core.admin.update_global_config c (some dr) (some wr) (some m) =
      ok (.Ok (), { c with deposit_fee_rate := dr, withdrawal_fee_rate := wr, fee_error_margin := m }) := by
  have hmax : (zkcash_core.admin.MAX_BASIS_POINTS).val = 10000 := by
    simp [zkcash_core.admin.MAX_BASIS_POINTS]
  have h1 : dr ≤ zkcash_core.admin.MAX_BASIS_POINTS := by rw [UScalar.le_equiv, hmax]; exact hd
  have h2 : wr ≤ zkcash_core.admin.MAX_BASIS_POINTS := by rw [UScalar.le_equiv, hmax]; exact hw
  have h3 : m ≤ zkcash_core.admin.MAX_BASIS_POINTS := by rw [UScalar.le_equiv, hmax]; exact hm
  unfold zkcash_core.admin.update_global_config
  simp only [if_pos h1, if_pos h2, if_pos h3]

section
variable [Spec.PoseidonHashes]

omit [Spec.PoseidonHashes] in
/-- **The admin instructions can do every admin change the spec allows.** From a well-formed tidy
    initialized state, the code's instruction for an admin change the spec accepts (`adminIx`),
    signed by the change's signers, is accepted, is recorded as that change, and leaves the spec's
    world with the new config and the same balances. -/
theorem admin_complete {d : Deployment} {rent : Nat → U64} {s : State}
    (wf : WellFormed d s) (tidy : Tidy d s) (hi : Initialized d s) (ch : Spec.AdminChange)
    (c' : Spec.config) (happly : ch.apply (toWorld d rent s).state.config = .accepted c') :
    ∃ s', step d s (txWith rent (ch.signers.map fromPubkey)) (adminIx d s ch.action) = .ok (s', []) ∧
      adminChangesOf d [⟨s, .program (txWith rent (ch.signers.map fromPubkey)) (adminIx d s ch.action) [], s'⟩] = [ch] ∧
      toWorld d rent s' = (toWorld d rent s).withUpdatedValues ⟨(toWorld d rent s).balances, c', []⟩ ∧
      Tidy d s' ∧ Initialized d s' := by
  obtain ⟨⟨t, ht⟩, ⟨p, hp⟩, ⟨cfg, hc⟩⟩ := hi
  have htAt : s.treeAccount d.treeAddress = t := by simp only [PrivacyCash.Model.State.treeAccount, ht.2]
  have hcAt : s.configAccount d.configAddress = cfg := by simp only [PrivacyCash.Model.State.configAccount, hc.2]
  set tx := txWith rent (ch.signers.map fromPubkey) with htx
  -- the world after a step that only rewrote one account's data
  have finish : ∀ s' : State, ∀ ix : Instruction, (∀ k, (s' k).lamports = (s k).lamports) →
      step d s tx ix = .ok (s', []) → adminChangesOf d [⟨s, .program tx ix [], s'⟩] = [ch] →
      toWorld d rent s' = (toWorld d rent s).withUpdatedValues
        (recordChanges (toWorld d rent s') (adminChangesOf d [⟨s, .program tx ix [], s'⟩])) →
      (recordChanges (toWorld d rent s') (adminChangesOf d [⟨s, .program tx ix [], s'⟩])).Allowed (toWorld d rent s) →
      toWorld d rent s' = (toWorld d rent s).withUpdatedValues ⟨(toWorld d rent s).balances, c', []⟩ := by
    intro s' ix hlam _ hrec hw ha
    have hreach := ha.config
    rw [hrec] at hreach
    have hc' : (toWorld d rent s').state.config = c' := by
      have := reach_single hreach
      rw [happly] at this
      exact (Spec.AdminResult.accepted.inj this).symm
    have hbal : (toWorld d rent s').balances = (toWorld d rent s).balances := by
      funext x; show (s' (fromPubkey x)).lamports.val = (s (fromPubkey x)).lamports.val; rw [hlam]
    rw [hw]
    show (toWorld d rent s).withUpdatedValues ⟨(toWorld d rent s').balances,
      (toWorld d rent s').state.config, _⟩ = _
    rw [hbal, hc']; rfl
  obtain ⟨signers, act⟩ := ch
  cases act with
  | depositLimit l =>
    simp only [Spec.AdminChange.apply] at happly
    split_ifs at happly with hcond
    obtain ⟨hsig, hl⟩ := hcond
    set a : UpdateDepositLimitAccounts := ⟨d.treeAddress, t.authority⟩ with ha
    have hsig' : t.authority ∈ tx.signers := by
      have : (toWorld d rent s).state.config.limitAuthority = toPubkey t.authority := by
        simp only [toWorld, toConfig, htAt]
      rw [this] at hsig
      exact List.mem_map.mpr ⟨_, hsig, fromPubkey_toPubkey _⟩
    have hv : UpdateDepositLimitAccountsValid d.toAddresses s tx.toTxContext a t :=
      ⟨⟨ht, by rw [(wf.tree _ _ ht).2.2]; rfl, rfl⟩, hsig'⟩
    set s' := s.set d.treeAddress { s d.treeAddress with
      data := .treeAccount { t with max_deposit_amount := limitArg l } } with hs'
    have hexec : execUpdateDepositLimit d s tx a (limitArg l) = .ok s' := by
      unfold execUpdateDepositLimit
      rw [show a.treeAccount = d.treeAddress from rfl, ht.2]
      simp only
      rw [if_neg (not_not.mpr hv)]
      simp [zkcash_core.admin.update_deposit_limit, ofResult, Option.ofResult, hs']
      rfl
    have hix : adminIx d s (.depositLimit l) = .updateDepositLimit a (limitArg l) := by
      simp only [adminIx, htAt, ha]
    have hstep : step d s tx (.updateDepositLimit a (limitArg l)) = .ok (s', []) := by
      show (do let s' ← execUpdateDepositLimit d s tx a (limitArg l); pure (s', [])) = _
      rw [hexec]; rfl
    have hrec : adminChangesOf d [⟨s, .program tx (.updateDepositLimit a (limitArg l)) [], s'⟩] =
        [⟨signers, .depositLimit l⟩] := by
      simp only [adminChangesOf, toMappedStepKind, List.filterMap_cons, List.filterMap_nil, htx,
        txWith, signers_roundtrip, limitArg_val hl]
    obtain ⟨hi', hw, hal⟩ := udl_between (rent := rent) wf ⟨⟨t, ht⟩, ⟨p, hp⟩, ⟨cfg, hc⟩⟩ hexec
    rw [hix]
    refine ⟨s', hstep, hrec, finish s' _ (fun k => set_data_lamports k) hstep hrec hw hal, ?_, hi'⟩
    intro k
    by_cases hk : k = d.treeAddress
    · subst hk; left; rw [hs', State.set_same]; exact ⟨ht.1, rfl⟩
    · rw [hs', State.set_other _ _ hk]; exact tidy k
  | feeSettings dr wr m =>
    simp only [Spec.AdminChange.apply] at happly
    split_ifs at happly with hcond
    obtain ⟨hsig, hdr, hwr, hm⟩ := hcond
    set a : UpdateGlobalConfigAccounts := ⟨d.configAddress, cfg.authority⟩ with ha
    have hsig' : cfg.authority ∈ tx.signers := by
      have : (toWorld d rent s).state.config.authority = toPubkey cfg.authority := by
        simp only [toWorld, toConfig, hcAt]
      rw [this] at hsig
      exact List.mem_map.mpr ⟨_, hsig, fromPubkey_toPubkey _⟩
    have hv : UpdateGlobalConfigAccountsValid d.toAddresses s tx.toTxContext a cfg :=
      ⟨⟨hc, by rw [(wf.config _ _ hc).2.2.2.2]; rfl, rfl⟩, hsig'⟩
    set cfg' : zkcash_core.admin.GlobalConfig := { cfg with deposit_fee_rate := rateArg dr, withdrawal_fee_rate := rateArg wr, fee_error_margin := rateArg m } with hcfg'
    set s' := s.set d.configAddress { s d.configAddress with data := .globalConfig cfg' } with hs'
    have hexec : execUpdateGlobalConfig d s tx a (some (rateArg dr)) (some (rateArg wr))
        (some (rateArg m)) = .ok s' := by
      unfold execUpdateGlobalConfig
      rw [show a.globalConfig = d.configAddress from rfl, hc.2]
      simp only
      rw [if_neg (not_not.mpr hv), ugc_complete cfg (by rw [rateArg_val hdr]; exact hdr)
        (by rw [rateArg_val hwr]; exact hwr) (by rw [rateArg_val hm]; exact hm)]
      simp [ofResult, Option.ofResult, hs']
      rfl
    have hix : adminIx d s (.feeSettings dr wr m) =
        .updateGlobalConfig a (some (rateArg dr)) (some (rateArg wr)) (some (rateArg m)) := by
      simp only [adminIx, hcAt, ha]
    have hstep : step d s tx (.updateGlobalConfig a (some (rateArg dr)) (some (rateArg wr))
        (some (rateArg m))) = .ok (s', []) := by
      unfold step; simp only; rw [hexec]; rfl
    have hrec : adminChangesOf d [⟨s, .program tx (.updateGlobalConfig a (some (rateArg dr)) (some (rateArg wr))
        (some (rateArg m))) [], s'⟩] = [⟨signers, .feeSettings dr wr m⟩] := by
      simp only [adminChangesOf, toMappedStepKind, List.filterMap_cons, List.filterMap_nil, htx,
        txWith, signers_roundtrip, Option.getD_some, rateArg_val hdr,
        rateArg_val hwr, rateArg_val hm]
    obtain ⟨hi', hw, hal⟩ := ugc_between (rent := rent) wf ⟨⟨t, ht⟩, ⟨p, hp⟩, ⟨cfg, hc⟩⟩ hexec
    rw [hix]
    refine ⟨s', hstep, hrec, finish s' _ (fun k => set_data_lamports k) hstep hrec hw hal, ?_, hi'⟩
    intro k
    by_cases hk : k = d.configAddress
    · subst hk; left; rw [hs', State.set_same]; exact ⟨hc.1, rfl⟩
    · rw [hs', State.set_other _ _ hk]; exact tidy k

end
end Connection

namespace Connection

/-! ## Spec transactions are code transactions -/

theorem toArray?_some_length {n : Usize} {bs : Spec.Bytes} {arr : Std.Array U8 n}
    (h : toArray? n bs = some arr) : bs.length = n.val := by
  unfold toArray? at h
  split at h
  · assumption
  · cases h

theorem toBytes_bytesToArray {n : Usize} {bs : Spec.Bytes} (h : bs.length = n.val) :
    toBytes (bytesToArray n bs).val = bs := by
  unfold bytesToArray toArray?
  rw [dif_pos h]
  simp [toBytes, List.map_map, Function.comp_def]

/-- Canonical spec bytes, as a code array, are the field element they encode. -/
theorem bytesToArray_canonical {bs : Spec.Bytes} {x : Spec.F}
    (h : Spec.canonicalEncoding bs x) :
    toBytes (bytesToArray 32#usize bs).val = bs ∧ toF (bytesToArray 32#usize bs) = x := by
  have hl : bs.length = (32#usize : Usize).val := h.1
  have e := toBytes_bytesToArray hl
  refine ⟨e, ?_⟩
  rw [← e] at h
  exact ((canonicalEncoding_iff _ x).mp h).2

theorem i64_ofInt_val {z : ℤ} (h1 : -2^63 < z) (h2 : z < 2^63) :
    (⟨BitVec.ofInt 64 z⟩ : I64).val = z := by
  show (BitVec.ofInt 64 z).toInt = z
  rw [BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem u64_ofNat_val {n : ℕ} (h : n < 2^64) : (⟨BitVec.ofNat 64 n⟩ : U64).val = n := by
  show (BitVec.ofNat 64 n).toNat = n
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

end Connection

namespace Connection

section
variable [Spec.PoseidonHashes] [Spec.Sha]

omit [Spec.PoseidonHashes] [Spec.Sha] in
/-- **Every spec transaction is a code transaction**: `toInputs` maps `fromSpecTransact` back to it,
    when its bytes have the lengths and encodings the spec's preconditions require. -/
theorem toInputs_fromSpec (d : Deployment) (hu : Usize.max = 2^64 - 1) (inputs : Spec.TxInputs)
    (hcan : ∀ i, Spec.canonicalEncoding (inputs.pubInputBytes i)
      (Spec.Groth16.toVector inputs.pubInputs i))
    (hA : inputs.π.A.length = 64) (hB : inputs.π.B.length = 128) (hC : inputs.π.C.length = 64)
    (hrange : Spec.amountsInRange inputs.extAmt inputs.f) (hout : Spec.encOutsFit inputs)
    (hmint : inputs.mintAddr = toPubkey zkcash_core.transact.SOL_ADDRESS) :
    toInputs ⟨⟨inputs.signers.map fromPubkey⟩, fromSpecAccounts d inputs, ⟨fromSpecProofOrZero inputs,
      ⟨BitVec.ofInt 64 inputs.extAmt⟩, ⟨BitVec.ofNat 64 inputs.f⟩, toSlice inputs.encOut0,
      toSlice inputs.encOut1⟩⟩ = inputs := by
  have hp : ∀ i : Fin 7, toBytes ((publicInputs (fromSpecProofOrZero inputs))[i.val]!).val =
      inputs.pubInputBytes i ∧
      toF ((publicInputs (fromSpecProofOrZero inputs))[i.val]!) = Spec.Groth16.toVector inputs.pubInputs i := by
    intro i
    have := bytesToArray_canonical (hcan i)
    fin_cases i <;> simpa [publicInputs, fromSpecProofOrZero] using this
  obtain ⟨-, h0⟩ := hp 0; obtain ⟨-, h1⟩ := hp 1; obtain ⟨-, h2⟩ := hp 2; obtain ⟨-, h3⟩ := hp 3
  obtain ⟨-, h4⟩ := hp 4; obtain ⟨-, h5⟩ := hp 5; obtain ⟨-, h6⟩ := hp 6
  obtain ⟨r1, r2, r3⟩ := hrange
  obtain ⟨o1, o2⟩ := hout
  rcases inputs with ⟨R, pubAmt, extDataHash, k0, k1, outC0, outC1, extAmt, f, s, signers, A, t,
    encOut0, encOut1, ⟨πA, πB, πC⟩, mintAddr, pib⟩
  simp only [publicInputs, fromSpecProofOrZero] at h0 h1 h2 h3 h4 h5 h6
  simp only at o1 o2 r1 r2 r3
  simp only [toInputs, Spec.TxInputs.mk.injEq]
  refine ⟨h0, h1, h2, h3, h4, h5, h6, i64_ofInt_val r1 r2, u64_ofNat_val r3,
    toPubkey_fromPubkey _, signers_roundtrip _, toPubkey_fromPubkey _, toPubkey_fromPubkey _,
    toBytes_toSlice _ (by rw [hu]; omega), toBytes_toSlice _ (by rw [hu]; omega), ?_,
    hmint.symm, ?_⟩
  · simp only [fromSpecProofOrZero]
    rw [toBytes_bytesToArray hA, toBytes_bytesToArray hB, toBytes_bytesToArray hC]
  · funext i
    exact (hp i).1

end
end Connection

namespace Connection

/-- `transact` keeps every account the program's or plain: it creates two nullifier accounts and
    rewrites the tree's data. -/
theorem tidy_transact {d : Deployment} {s s' : State} {tx : TxEnv} {a : TransactAccounts}
    {proof : zkcash_core.transact.Proof} {ext : I64} {fee : U64} {out1 out2 : Slice U8}
    {em : List CommitmentData} (tidy : Tidy d s)
    (h : step d s tx (.transact a proof ext fee out1 out2) = .ok (s', em)) : Tidy d s' := by
  have hx : execTransact d s tx a proof ext fee out1 out2 = .ok (s', em) := h
  obtain ⟨tree, tt, config, mb, s₁, env', tree', ap, hvalid, -, hs₁, -, hs', -⟩ := execTransact_ok hx
  obtain ⟨sA, hA1, hA2⟩ := Option.bind_eq_some_iff.mp hs₁
  obtain ⟨oA, dA, kA⟩ := initAccount_ownerData hA1
  obtain ⟨o1, d1, k1⟩ := initAccount_ownerData hA2
  -- owners and data after the two inits
  have h₁ : ∀ k, ((s₁ k).owner = d.programId ∧ (s₁ k).data.isProgramData = true) ∨
      ((s₁ k).owner = systemProgram ∧ (s₁ k).data = .empty) := by
    intro k
    by_cases e1 : k = a.nullifier1
    · subst e1; left; rw [o1, d1]; exact ⟨rfl, rfl⟩
    rw [(k1 k e1).1, (k1 k e1).2]
    by_cases e0 : k = a.nullifier0
    · subst e0; left; rw [oA, dA]; exact ⟨rfl, rfl⟩
    rw [(kA k e0).1, (kA k e0).2]
    exact tidy k
  intro k
  rw [hs']
  by_cases ht : k = a.treeAccount
  · subst ht
    simp only [State.set_same]
    left
    refine ⟨?_, rfl⟩
    show (s₁ a.treeAccount).owner = d.programId
    rcases h₁ a.treeAccount with ⟨ho, -⟩ | ⟨ho, hd⟩
    · exact ho
    · exfalso
      have hT := hvalid.treeAccount.1
      by_cases e1 : a.treeAccount = a.nullifier1
      · rw [e1, o1] at ho; exact (hvalid.treeAccount.1.1 ▸ ho : _) |> fun _ => by
          rw [e1] at hd; rw [d1] at hd; cases hd
      by_cases e0 : a.treeAccount = a.nullifier0
      · rw [(k1 _ e1).2, e0, dA] at hd; cases hd
      rw [(k1 _ e1).2, (kA _ e0).2, hT.2] at hd; cases hd
  · rw [State.set_other _ _ ht]
    exact h₁ k

end Connection

namespace Connection

section
variable [Spec.PoseidonHashes] [Spec.Sha] {G1 G2 GT : Type} [AddCommGroup G1] [Inhabited G2]
  [Module Spec.F G1] [CommGroup GT]

omit [Spec.PoseidonHashes] [Spec.Sha] [Module Spec.F G1] [Inhabited G2] in
/-- The proof bytes of a valid spec proof have the points' lengths. -/
theorem proofBytes_lengths {d : Deployment} (C : AltBn128Contracts d.crypto.altBn128 G1 G2 GT)
    (πb : Spec.Groth16.ProofBytes) (π : @Spec.Groth16.Proof (syscallGroups C))
    (h : @Spec.Groth16.ProofBytes.decode? (syscallGroups C) πb = some π) :
    πb.A.length = 64 ∧ πb.B.length = 128 ∧ πb.C.length = 64 := by
  unfold Spec.Groth16.ProofBytes.decode? at h
  split at h
  · rename_i A B Cp hA hB hC
    have hA' : (toArray? 64#usize πb.A).bind C.decodeG1 = some A := hA
    have hB' : (toArray? 128#usize πb.B).bind C.decodeG2 = some B := hB
    have hC' : (toArray? 64#usize πb.C).bind C.decodeG1 = some Cp := hC
    obtain ⟨x, hx, -⟩ := Option.bind_eq_some_iff.mp hA'
    obtain ⟨y, hy, -⟩ := Option.bind_eq_some_iff.mp hB'
    obtain ⟨z, hz, -⟩ := Option.bind_eq_some_iff.mp hC'
    exact ⟨toArray?_some_length hx, toArray?_some_length hy, toArray?_some_length hz⟩
  · cases h

omit [Spec.PoseidonHashes] [Spec.Sha] in
/-- Bytes of the right length convert. -/
theorem toArray?_of_length {n : Usize} {bs : Spec.Bytes} (h : bs.length = n.val) :
    toArray? n bs = some (bytesToArray n bs) := by
  obtain ⟨a, ha⟩ : ∃ a, toArray? n bs = some a := by
    unfold toArray?; rw [dif_pos h]; exact ⟨_, rfl⟩
  simp [bytesToArray, ha]

omit [Spec.PoseidonHashes] in
/-- Under the spec's preconditions, `fromSpecProof?` gives a proof: `fromSpecProofOrZero`. -/
theorem fromSpecProof?_eq_some {d : Deployment} (C : AltBn128Contracts d.crypto.altBn128 G1 G2 GT)
    {inputs : Spec.TxInputs} {w : Spec.World}
    (hpre : withSyscallSpec C in Spec.transactPreconditions inputs w) :
    fromSpecProof? inputs = some (fromSpecProofOrZero inputs) := by
  withSyscallSpec C
  obtain ⟨π, hdec, -⟩ := hpre.validZKP
  obtain ⟨lA, lB, lC⟩ := proofBytes_lengths C _ π hdec
  have hl : ∀ i, (inputs.pubInputBytes i).length = (32#usize : Usize).val :=
    fun i => (hpre.canonicalInputs i).1
  simp only [fromSpecProof?, toArray?_of_length (n := 64#usize) lA, toArray?_of_length (n := 128#usize) lB,
    toArray?_of_length (n := 64#usize) lC,
    toArray?_of_length (hl 0), toArray?_of_length (hl 1), toArray?_of_length (hl 2),
    toArray?_of_length (hl 3), toArray?_of_length (hl 4), toArray?_of_length (hl 5),
    toArray?_of_length (hl 6), Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  rfl

/-- **One spec transaction inside a run.** From a tidy state a code run from genesis reached,
    a transaction the spec allows (not of findings L1 or A0, and without an address collision) is
    accepted as `fromSpecTransact`, and leads to exactly the spec's `transactEffects`. -/
theorem transact_run_step {d : Deployment} {rent : Nat → U64} {s₀ s : State}
    {events : List Event} (hpid : d.programId ≠ systemProgram)
    (C : AltBn128Contracts d.crypto.altBn128 G1 G2 GT) (laws : PairingLaws C.e)
    (hashes : HashesAgree d) (crypto : CryptoSucceeds d.crypto C) (runtime : RuntimeFacts rent)
    (hgen : Genesis d.programId s₀) (hrun : Run d s₀ events s) (tidy : Tidy d s)
    (hi : Initialized d s) (inputs : Spec.TxInputs)
    (hpre : withSyscallSpec C in
      Spec.transactPreconditions inputs (toWorld d rent s))
    (notL1 : inputs.extAmt ≠ 0) (notA0 : inputs.π.A ≠ List.replicate 64 0)
    (nocol : ¬ AddressCollision d {fromSpecProofOrZero inputs}) :
    ∃ s' em, step d s (txWith rent (inputs.signers.map fromPubkey)) (fromSpecTransact d inputs) =
        .ok (s', em) ∧
      (withSyscallSpec C in
       toWorld d rent s' = Spec.transactEffects inputs (toWorld d rent s)) ∧ Tidy d s' := by
  withSyscallSpec C
  set tx := txWith rent (inputs.signers.map fromPubkey) with htx
  set a := fromSpecAccounts d inputs with ha
  set proof := fromSpecProofOrZero inputs with hproof
  set ext : I64 := ⟨BitVec.ofInt 64 inputs.extAmt⟩ with hext
  set fee : U64 := ⟨BitVec.ofNat 64 inputs.f⟩ with hfee
  have wf := wf_reachable hgen hrun hpid hashes
  obtain ⟨π, hdec, -⟩ := hpre.validZKP
  obtain ⟨lA, lB, lC⟩ := proofBytes_lengths C _ π hdec
  have hinputs : toInputs ⟨⟨tx.signers⟩, a, ⟨proof, ext, fee, toSlice inputs.encOut0,
      toSlice inputs.encOut1⟩⟩ = inputs :=
    toInputs_fromSpec d runtime.usize64 inputs hpre.canonicalInputs lA lB lC hpre.amountRange
      hpre.encOutLength hpre.solMint
  -- the signer is a plain account, and none of the program's
  have hsNot := hpre.signerNotPoolNotNullifiers
  have hsP : ¬ (toWorld d rent s).state.IsProgramAccount (toPubkey a.signer) := by
    have e : toPubkey a.signer = inputs.s := toPubkey_fromPubkey inputs.s
    rw [e]; exact hsNot.1
  have signerPlain : SignerIsPlain s a := by
    rcases tidy a.signer with ⟨ho, hd⟩ | ⟨ho, hd⟩
    · exact absurd (programAccount_of_owned (rent := rent) wf ho hd) hsP
    · exact ⟨ho, by rw [hd]; rfl⟩
  have hA0 : proof.proof_a.val ≠ List.replicate 64 0#u8 := by
    intro e
    apply notA0
    rw [← toBytes_bytesToArray (n := 64#usize) lA]
    show toBytes proof.proof_a.val = _
    rw [e]; simp [toBytes]
  have hL1 : ext.val ≠ 0 := by
    rw [i64_ofInt_val hpre.amountRange.1 hpre.amountRange.2.1]; exact notL1
  have hallows : Spec.transactPreconditions (toInputs ⟨⟨tx.signers⟩, a, ⟨proof, ext, fee,
      toSlice inputs.encOut0, toSlice inputs.encOut1⟩⟩) (toWorld d rent s) := by
    rw [hinputs]; exact hpre
  obtain ⟨s', em, hstep, hw⟩ := step_ok_of_match (transact_complete_square_pf ⟨_, _, hgen, hrun⟩ hpid C
    laws hashes crypto runtime (fun seeds => tidy (d.pda seeds))
    (transactDistinct_of_noCollision (Set.mem_singleton _) nocol)
    (show SameRent rent tx.minimumBalance from rfl) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ signerPlain
    hi hL1 hA0 hallows)
  rw [hinputs] at hw
  exact ⟨s', em, hstep, hw, tidy_transact tidy hstep⟩

end
end Connection

namespace Connection

/-! ## Code runs and views, piece by piece -/

/-- A single program step as a `CodeRun`. -/
theorem CodeRun.single {d : Deployment} {s s' : State} {tx : TxEnv} {ix : Instruction}
    {em : List CommitmentData} (h : step d s tx ix = .ok (s', em)) (hr : tx.RentPositive) :
    CodeRun d s [⟨s, .program tx ix em, s'⟩] s' := .program h hr (.nil _)

/-- A single outside action as a `CodeRun`. -/
theorem CodeRun.singleEnv {d : Deployment} {s s' : State} (h : EnvStep d.programId s s') :
    CodeRun d s [⟨s, .env, s'⟩] s' := .env h (.nil _)

section
variable [Spec.PoseidonHashes] [Spec.Sha]

/-- **A list of admin changes the spec allows, as admin instructions.** From a well-formed tidy
    initialized state reached from genesis, admin changes `chs` that take the spec's config to
    `c₂` are a sequence of accepted admin instructions: none is `initialize` or `transact`, their
    admin changes are exactly `chs`, and the world gets the config `c₂` with the same balances. -/
theorem admin_chain {d : Deployment} {rent : Nat → U64} {s₀ : State}
    (hpid : d.programId ≠ systemProgram) (hashes : HashesAgree d) (hpos : ∀ n, 0 < (rent n).val)
    {chs : List Spec.AdminChange} {c₁ c₂ : Spec.config}
    (hr : Spec.ReachableByAdminChanges chs c₁ c₂) :
    ∀ {s : State} {pre : List Event}, Genesis d.programId s₀ → Run d s₀ pre s → Tidy d s →
      Initialized d s → (toWorld d rent s).state.config = c₁ →
      ∃ steps s', CodeRun d s steps s' ∧ Tidy d s' ∧ Initialized d s' ∧
        toWorld d rent s' = (toWorld d rent s).withUpdatedValues ⟨(toWorld d rent s).balances, c₂, []⟩ ∧
        (∀ x ∈ steps, x.isTransact = false ∧ x.isInitialize = false) ∧
        adminChangesOf d steps = chs := by
  induction hr with
  | noChange c =>
    intro s pre _ _ tidy hi hc
    refine ⟨[], s, .nil _, tidy, hi, ?_, by simp, rfl⟩
    rw [← hc]; rfl
  | @extend chs c₁ c₂ c₃ ch hr' ha ih =>
    intro s pre hgen hrun tidy hi hc
    obtain ⟨steps, s₂, hp, tidy₂, hi₂, hw₂, hno, hadm⟩ := ih hgen hrun tidy hi hc
    have hrun₂ : Run d s₀ (pre ++ eventsOf steps) s₂ := hrun.append hp.toRun
    have wf₂ := wf_reachable hgen hrun₂ hpid hashes
    have hc₂ : (toWorld d rent s₂).state.config = c₂ := by rw [hw₂]; rfl
    rw [← hc₂] at ha
    obtain ⟨s₃, hstep, hrec, hw₃, tidy₃, hi₃⟩ := admin_complete (rent := rent) wf₂ tidy₂ hi₂ ch c₃ ha
    have hp₃ := CodeRun.single hstep (txWith_rentPositive hpos _)
    refine ⟨steps ++ _, s₃, hp.append hp₃, tidy₃, hi₃, ?_, ?_, ?_⟩
    · rw [hw₃, hw₂]; rfl
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hno x hx
      · rw [List.mem_singleton.mp hx]
        cases ch with
        | mk sg act => cases act <;> exact ⟨rfl, rfl⟩
    · rw [adminChanges_append, hadm, hrec]

end
end Connection

namespace Connection

section
variable [Spec.PoseidonHashes] [Spec.Sha] {G1 G2 GT : Type} [AddCommGroup G1] [Inhabited G2]
  [Module Spec.F G1] [CommGroup GT]

omit [Spec.PoseidonHashes] in
/-- The spec transaction of `fromSpecTransact` is the spec transaction it came from. -/
theorem toTxInputs_fromSpec {d : Deployment} {rent : Nat → U64} {s : State}
    (C : AltBn128Contracts d.crypto.altBn128 G1 G2 GT) (h64 : Usize.max = 2^64 - 1)
    (inputs : Spec.TxInputs) (before after : State)
    (hpre : withSyscallSpec C in
      Spec.transactPreconditions inputs (toWorld d rent s)) (em : List CommitmentData) :
    toTxInputs [⟨before, .program (txWith rent (inputs.signers.map fromPubkey)) (fromSpecTransact d inputs) em, after⟩] =
      [inputs] := by
  withSyscallSpec C
  obtain ⟨π, hdec, -⟩ := hpre.validZKP
  obtain ⟨lA, lB, lC⟩ := proofBytes_lengths C _ π hdec
  show [toInputs ⟨⟨inputs.signers.map fromPubkey⟩, _, ⟨_, _, _, _, _⟩⟩] = _
  rw [toInputs_fromSpec d h64 inputs hpre.canonicalInputs lA lB lC hpre.amountRange
    hpre.encOutLength hpre.solMint]

/-- **Completeness over runs (proof).** Every spec run of this deployment, without transactions of
    findings L1 and A0 and without address collisions, is the spec run of a code run from
    genesis, which the walk maps onto `r`'s data by index. -/
theorem run_complete_pf {d : Deployment} {rent : Nat → U64}
    (hpid : d.programId ≠ systemProgram)
    (C : AltBn128Contracts d.crypto.altBn128 G1 G2 GT) (laws : PairingLaws C.e)
    (hashes : HashesAgree d) (crypto : CryptoSucceeds d.crypto C) (runtime : RuntimeFacts rent)
    (hdist : d.treeAddress ≠ d.poolAddress ∧ d.treeAddress ≠ d.configAddress ∧ d.poolAddress ≠ d.configAddress)
    (params : Spec.InitParams)
    (r : withSyscallSpec C in
      Spec.Run (Spec.initWorld params))
    (dep : params.deploymentData = toDeploymentData d rent)
    (notL1 : withSyscallSpec C in
      ∀ j (h : j < r.txs.length), r.txs[j].extAmt ≠ 0)
    (notA0 : withSyscallSpec C in
      ∀ j (h : j < r.txs.length), r.txs[j].π.A ≠ List.replicate 64 0)
    (nocol : withSyscallSpec C in
      ∀ j (h : j < r.txs.length), ¬ AddressCollision d {fromSpecProofOrZero r.txs[j]}) :
    withSyscallSpec C in
    ∃ sGenesis steps s, Genesis d.programId sGenesis ∧ CodeRun d sGenesis steps s ∧
      MapsToSpecRun d rent steps s params ∧ r.txs = toTxInputs steps ∧
      (∀ j ≤ r.txs.length, r.ws j = worldAfterTransacts d rent (Spec.initWorld params) steps j) ∧
      (∀ j < r.txs.length, r.updatedValues j = ⟨(worldBeforeTransact d rent steps s j).balances,
        (worldBeforeTransact d rent steps s j).state.config, adminChangesBefore d steps j⟩) ∧
      (∀ x ∈ steps, x.isInitialize = true → Initialized d x.after) := by
  withSyscallSpec C
  set s₀ := genesisFor d rent params.balances with hs₀
  obtain ⟨hgen, s₁, hinit, hw₁, tidy₁, hi₁⟩ := init_complete hpid hashes runtime.rentPositive hdist dep
  have hp₁ := CodeRun.single hinit (txWith_rentPositive runtime.rentPositive _)
  -- the invariant, for the first `k` transactions: the code run so far is mapped onto `r`'s first
  -- `k` transactions
  have key : ∀ k, k ≤ r.txs.length → ∃ steps s, CodeRun d s₀ steps s ∧ Tidy d s ∧
      Initialized d s ∧ toWorld d rent s = r.ws k ∧ toTxInputs steps = r.txs.take k ∧
      MapsToSpecRun d rent steps s params ∧ (List.filter RunStep.isTransact steps).length = k ∧
      adminChangesBefore d steps k = [] ∧
      (∀ j ≤ k, worldAfterTransacts d rent (Spec.initWorld params) steps j = r.ws j) ∧
      (∀ j < k, r.updatedValues j = ⟨(worldBeforeTransact d rent steps s j).balances,
        (worldBeforeTransact d rent steps s j).state.config, adminChangesBefore d steps j⟩) ∧
      (∀ x ∈ steps, x.isInitialize = true → Initialized d x.after) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨_, s₁, hp₁, tidy₁, hi₁, by rw [hw₁, r.start], rfl, ⟨dep, rfl, ?_, ?_, ?_, ⟨[], ⟨s₀, .program (txWith rent (List.map fromPubkey params.signers)) (.initialize (initAccounts d (fromPubkey params.initializer))) [], s₁⟩, [], rfl, by simp, rfl, by simp⟩⟩, rfl, rfl,
        ?_, fun j hj => absurd hj (Nat.not_lt_zero _), fun x hx _ => by
          obtain rfl := List.mem_singleton.mp hx; exact hi₁⟩
      · intro st hst txEnv a em he
        obtain rfl := List.mem_singleton.mp hst
        simp only [Event.program.injEq, Instruction.initialize.injEq] at he
        obtain ⟨rfl, rfl, -⟩ := he
        refine ⟨dep, ?_, ?_, by rw [hw₁]; rfl,
          startWorldOf_eq dep (by rw [hw₁]) (fun x hp hc ht => ?_), hw₁ ▸ AllowedChange.refl d rent s₁⟩
        · show params.initializer = toPubkey (fromPubkey params.initializer)
          rw [toPubkey_fromPubkey]
        · show params.signers = (List.map fromPubkey params.signers).map toPubkey
          rw [signers_roundtrip]
        · rw [hw₁]
          simp only [Spec.initWorld]
          rw [Function.update_of_ne hp, Function.update_of_ne hc, Function.update_of_ne ht]
      · intro st hst txEnv a p e f o1 o2 em he
        obtain rfl := List.mem_singleton.mp hst
        simp at he
      · intro j hj
        obtain rfl : j = 0 := by simpa [RunStep.isTransact] using hj
        show AllowedChange (Spec.initWorld params) [] (toWorld d rent s₁)
        have h := AllowedChange.refl d rent s₁
        rw [hw₁] at h ⊢
        exact h
      · intro j hj
        obtain rfl : j = 0 := by omega
        exact r.start.symm
    | succ k ih =>
      intro hk
      have hk' : k < r.txs.length := by omega
      obtain ⟨steps, s, hp, tidy, hi, hw, hrt, hmap, hlenT, hadm0, hworlds, hchanges, hinitd⟩ := ih (by omega)
      have hrun : Run d s₀ (eventsOf steps) s := hp.toRun
      -- the admin changes
      have hc : (toWorld d rent s).state.config = (r.ws k).state.config := by rw [hw]
      obtain ⟨stA, sA, hpA, tidyA, hiA, hwA, hnoA, hadmA⟩ :=
        admin_chain (rent := rent) hpid hashes runtime.rentPositive (r.allowed k hk').config hgen hrun tidy hi hc
      have hrunA : Run d s₀ (eventsOf steps ++ eventsOf stA) sA := hrun.append hpA.toRun
      have wfA := wf_reachable hgen hrunA hpid hashes
      -- the balances
      set b : Spec.UpdatedValuesBetweenTransacts :=
        ⟨(r.updatedValues k).balances, (r.updatedValues k).config, []⟩ with hb
      have hwA' : toWorld d rent sA = (r.ws k).withUpdatedValues
          ⟨(r.ws k).balances, (r.updatedValues k).config, []⟩ := by rw [hwA, hw]
      have hbA : b.Allowed (toWorld d rent sA) := by
        refine ⟨fun x hx => ?_, (r.allowed k hk').balancesFit, ?_⟩
        · rw [hwA'] at hx ⊢
          exact (r.allowed k hk').programAccountsGain x hx
        · rw [hwA']; exact .noChange _
      obtain ⟨sE, henv, hwE, tidyE⟩ := env_complete (rent := rent) wfA tidyA b hbA (by rw [hwA']; rfl)
      have hpE := CodeRun.singleEnv henv
      have hrunE : Run d s₀ (eventsOf steps ++ eventsOf stA ++ [.env]) sE :=
        hrunA.append (.env henv (.nil _))
      have hiE : Initialized d sE := env_initialized henv hiA
      have hwE' : toWorld d rent sE = (r.ws k).withUpdatedValues (r.updatedValues k) := by
        rw [hwE, hwA']; rfl
      -- the transaction
      have hpre := (r.step k hk').1
      rw [← hwE'] at hpre
      obtain ⟨s', em, hstep, hw', tidy'⟩ := transact_run_step hpid C laws hashes crypto runtime hgen
        hrunE tidyE hiE r.txs[k] hpre (notL1 k hk') (notA0 k hk') (nocol k hk')
      have hp' := CodeRun.single hstep (txWith_rentPositive runtime.rentPositive _)
      have hws : toWorld d rent s' = r.ws (k+1) := by
        rw [hw', hwE']; exact (agrees_eq (r.step k hk').2).symm
      -- the stretch before the transaction: the admin instructions and the outside action
      have hmore : ∀ x ∈ stA ++ [⟨sA, .env, sE⟩], x.isTransact = false ∧ x.isInitialize = false := by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hnoA x hx
        · rw [List.mem_singleton.mp hx]; exact ⟨rfl, rfl⟩
      have hm : ∀ x ∈ stA ++ [⟨sA, .env, sE⟩], x.isTransact = false := fun x hx => (hmore x hx).1
      have hadmMore : adminChangesOf d (stA ++ [⟨sA, .env, sE⟩]) = (r.updatedValues k).adminChanges := by
        rw [adminChanges_append, hadmA]
        simp [adminChangesOf, toMappedStepKind]
      have hchange : AllowedChange (toWorld d rent s) (adminChangesOf d (stA ++ [⟨sA, .env, sE⟩]))
          (toWorld d rent sE) := by
        rw [hadmMore, hw, hwE']
        exact ⟨r.allowed k hk', rfl⟩
      have h1 := hmap.append_others hmore hchange
      -- the transaction's square
      have hsq : ∀ txEnv a proof ext fee out1 out2 em',
          Event.program (txWith rent (r.txs[k].signers.map fromPubkey)) (fromSpecTransact d r.txs[k]) em =
            .program txEnv (.transact a proof ext fee out1 out2) em' →
          Spec.transact (toInputs ⟨txEnv.toTxContext, a, ⟨proof, ext, fee, out1, out2⟩⟩)
            (toWorld d rent sE) (toWorld d rent s') := by
        intro txEnv a proof ext fee out1 out2 em' he
        have hst := toTxInputs_fromSpec (s := sE) C runtime.usize64 r.txs[k] sE s' hpre em
        simp only [Event.program.injEq] at he
        obtain ⟨rfl, hix, -⟩ := he
        rw [hix] at hst
        simp only [toTxInputs, List.filterMap_cons, List.filterMap_nil, List.cons.injEq, and_true] at hst
        rw [hst, hwE', hws]
        exact r.step k hk'
      have h2 := h1.snoc_transact (x := ⟨sE, .program (txWith rent (r.txs[k].signers.map fromPubkey))
        (fromSpecTransact d r.txs[k]) em, s'⟩) rfl rfl hsq
      have hT1 := filter_isTransact_append_others steps _ hm
      have hTx : (⟨sE, .program (txWith rent (r.txs[k].signers.map fromPubkey))
          (fromSpecTransact d r.txs[k]) em, s'⟩ : RunStep).isTransact := rfl
      obtain ⟨hadmLt, hadmLast⟩ := adminChangesBefore_append_others d steps _ hm
      have hrtA : toTxInputs stA = [] := List.eq_nil_of_length_eq_zero (by
        rw [toTxInputs_length, List.length_eq_zero_iff]
        exact List.filter_eq_nil_iff.mpr (fun x hx => by simp [(hnoA x hx).1]))
      refine ⟨steps ++ (stA ++ [⟨sA, .env, sE⟩]) ++ [_], s', (hp.append (hpA.append hpE)).append hp',
        tidy', ?_, hws, ?_, h2, ?_, ?_, ?_, ?_, ?_⟩
      · exact transact_initialized (wf_reachable hgen hrunE hpid hashes) hiE hstep
      · -- the spec transactions
        rw [toTxInputs_append, toTxInputs_append, toTxInputs_append, hrt, hrtA]
        rw [show toTxInputs [⟨sA, Event.env, sE⟩] = [] from rfl,
          toTxInputs_fromSpec (s := sE) C runtime.usize64 r.txs[k] sE s' hpre em]
        rw [List.take_add_one, List.getElem?_eq_getElem hk']
        simp
      · rw [filter_isTransact_snoc, hT1, if_pos hTx, List.length_append, hlenT]; rfl
      · have := adminChangesBefore_snoc_transact_new d (steps ++ (stA ++ [⟨sA, .env, sE⟩])) _ hTx
        rwa [hT1, hlenT] at this
      · intro j hj
        rcases Nat.lt_or_ge j (k + 1) with hj' | hj'
        · rw [specWorld_snoc d rent params _ _ j (by rw [hT1, hlenT]; omega),
            specWorld_append_others d rent params steps _ hm]
          exact hworlds j (by omega)
        · obtain rfl : j = k + 1 := by omega
          have := specWorld_snoc_new d rent params (steps ++ (stA ++ [⟨sA, .env, sE⟩])) _ hTx
          rw [hT1, hlenT] at this
          rw [this]; exact hws
      · intro j hj
        rcases Nat.lt_or_ge j k with hj' | hj'
        · rw [stretchEnd_snoc_lt d rent _ _ sE s' j (by rw [hT1, hlenT]; exact hj'),
            stretchEnd_append_others_lt d rent steps _ s sE hm j (by rw [hlenT]; exact hj'),
            adminChangesBefore_snoc_transact d _ _ hTx j (by rw [hT1, hlenT]; omega),
            hadmLt j (by rw [hlenT]; exact hj')]
          exact hchanges j hj'
        · obtain rfl : j = k := by omega
          have e1 := stretchEnd_snoc_transact d rent (steps ++ (stA ++ [⟨sA, .env, sE⟩])) _ s' hTx
          rw [hT1, hlenT] at e1
          have e2 := adminChangesBefore_snoc_transact d (steps ++ (stA ++ [⟨sA, .env, sE⟩])) _ hTx j
            (by rw [hT1, hlenT])
          rw [hlenT] at hadmLast
          rw [e1, e2, hadmLast, hadm0, List.nil_append, hadmMore]
          show _ = (⟨(toWorld d rent sE).balances, (toWorld d rent sE).state.config, _⟩ :
            Spec.UpdatedValuesBetweenTransacts)
          rw [hwE']; rfl
      · -- the only `initialize` instruction is the first step
        intro x hx hxi
        rcases List.mem_append.mp hx with hx | hx
        · rcases List.mem_append.mp hx with hx | hx
          · exact hinitd x hx hxi
          · rw [(hmore x hx).2] at hxi; cases hxi
        · rw [List.mem_singleton.mp hx] at hxi
          simp [RunStep.isInitialize, fromSpecTransact] at hxi
  -- the end
  obtain ⟨steps, s, hp, -, -, -, hrt, hmap, -, -, hworlds, hchanges, hinitd⟩ :=
    key r.txs.length le_rfl
  have htxs : r.txs = toTxInputs steps := (hrt.trans (List.take_length)).symm
  exact ⟨s₀, steps, s, hgen, hp, hmap, htxs, fun j hj => (hworlds j hj).symm,
    fun j hj => hchanges j hj, hinitd⟩

/-- `run_complete_pf` with the exclusions as `run_complete_except_L1_A0` states them: over the
    run's transactions, and no address collision (`AddressCollision`); and its conclusion as
    `run_complete_except_L1_A0` states it: the code run, split at `initialize`, cut and mapped, is
    `r`, the spec's `transact` holds at each of its `transact` instructions, and every other step
    is allowed. -/
theorem run_complete_of {d : Deployment} {rent : Nat → U64} {params : Spec.InitParams}
    (hpid : d.programId ≠ systemProgram)
    (C : AltBn128Contracts d.crypto.altBn128 G1 G2 GT) (laws : PairingLaws C.e)
    (hashes : HashesAgree d) (crypto : CryptoSucceeds d.crypto C) (runtime : RuntimeFacts rent)
    (r : SpecRun C params) (dep : params.deploymentData = toDeploymentData d rent)
    (notL1 : ∀ tx ∈ r.txs, tx.extAmt ≠ 0) (notA0 : ∀ tx ∈ r.txs, tx.π.A ≠ List.replicate 64 0)
    (hc : ¬ AddressCollision d {proof | ∃ tx ∈ r.txs, fromSpecProof? tx = some proof}) :
    withSyscallSpec C in
    ∃ (s₀ : State) (steps : List RunStep) (sₙ : State) (preInit : List RunStep) (init : RunStep)
       (run : List RunStep),
       Genesis d.programId s₀ ∧ CodeRun d s₀ steps sₙ
       ∧ steps = preInit ++ init :: run
       ∧ (∀ step ∈ preInit, step.event = .env)
       ∧ InitializeStarts d rent init params
       ∧ let split := splitAtTransacts run
         split.specTxs? = some r.txs
         ∧ (∀ j ≤ r.txs.length, split.specWorlds? d rent params j = some (r.ws j))
         ∧ (∀ j < r.txs.length,
             split.specUpdatedValues? d rent params j = some (r.updatedValues j))
         ∧ (∀ t ∈ split.transacts, TransactHolds d rent t.tx t.before t.after)
         ∧ (∀ step ∈ split.others, step.AllowedBetweenTransacts d rent) := by
  withSyscallSpec C
  obtain ⟨s₀, steps, s, hgen, hp, hmap, htxs, hws, huv, hinitd⟩ := run_complete_pf hpid C laws hashes
    crypto runtime
    (singleton_pdas_distinct_of _ _ _ (distinct_of_noCollision (fun h => hc (Or.inl h))))
    params r dep (fun _ hj => notL1 _ (List.getElem_mem hj)) (fun _ hj => notA0 _ (List.getElem_mem hj))
    (fun _ hj h => hc (by
      have heq := fromSpecProof?_eq_some C (r.step _ hj).1
      rcases h with h | ⟨p, rfl, h⟩
      exacts [Or.inl h, Or.inr ⟨_, ⟨_, List.getElem_mem hj, heq⟩, h⟩]))
  obtain ⟨preInit, init, run, hs, hpre, hinit, -⟩ := hmap.split
  obtain ⟨hT, hW, hU, hBA⟩ := walkData_eq (d := d) (rent := rent) (params := params) s hs hpre hinit
  have htx : r.txs = (splitAtTransacts run).specTxs := htxs.trans hT
  -- right after `initialize` the state is well-formed and initialized, so every map succeeds
  -- and every step other than a `transact` instruction is allowed
  have hp' := hp
  rw [hs] at hp'
  obtain ⟨hpref, hev, hrest⟩ := CodeRun.split hp'
  have hupto : CodeRun d s₀ (preInit ++ [init]) init.after := hpref.append (.cons hev (.nil _))
  have wfi := wf_reachable hgen hupto.toRun hpid hashes
  have hii := hinitd init (by rw [hs]; simp) hinit
  have hall := others_allowed (rent := rent) hpid hashes hrest wfi hii
  obtain ⟨hTm, hOm, hAm⟩ := run_maps rent hpid hashes hrest wfi hii
  have hcorrect := splitAtTransacts_correct_of run
  refine ⟨s₀, steps, s, preInit, init, run, hgen, hp, hs, hpre,
    hmap.initializeStarts hs hinit (toWorld?_of_initialized rent wfi hii),
    by rw [SplitRun.specTxs?_of (fun t ht => (hTm t ht).1), htx],
    fun j hj => by
      rw [SplitRun.specWorlds?_of params (fun t ht => (hTm t ht).2.2) j,
        (hws j hj).trans (hW j (htx ▸ hj))],
    fun j hj => by
      rw [SplitRun.specUpdatedValues?_of params
        (fun seg hseg => ⟨(hTm seg.transact (List.mem_map_of_mem hseg)).2.1, hAm seg hseg⟩)
        (fun t ht => (hTm t ht).2.2) j, (huv j hj).trans (hU j (htx ▸ hj))],
    fun t ht => ?_,
    fun x hx => by
      unfold RunStep.AllowedBetweenTransacts
      rw [hOm x hx]
      exact hall x (hcorrect.1 ▸ SplitRun.mem_join_of_mem_others hx) (hcorrect.2 x hx)⟩
  obtain ⟨hT1, hT2, hT3⟩ := hTm t ht
  unfold TransactHolds HoldsMapped
  rw [hT1, hT2, hT3]
  -- the segment's `transact` instruction: the spec run's transaction `j` is its square
  obtain ⟨seg, hseg, rfl⟩ := List.mem_map.mp ht
  obtain ⟨j, hjc⟩ := List.mem_iff_getElem?.mp hseg
  have hjlt : j < (splitAtTransacts run).segments.length := (List.getElem?_eq_some_iff.mp hjc).1
  have hlen : r.txs.length = (splitAtTransacts run).segments.length := by
    rw [htx]; simp [SplitRun.specTxs, SplitRun.transacts]
  have hj : j < r.txs.length := by omega
  obtain ⟨hbef, haft⟩ := hBA j seg hjc
  have hbetween := hmap.betweenTransacts j (by rw [← toTxInputs_length, ← htxs]; exact hj.le)
  have hin : r.txs[j] = toInputs seg.transact.tx := by
    have := congrArg (·[j]?) htx
    simp [SplitRun.specTxs, SplitRun.transacts, hjc, List.getElem?_eq_getElem hj] at this
    exact this
  have h := r.step j hj
  rw [hws j hj.le, huv j hj, hws (j + 1) hj, hin, haft, ← hbetween.2, hbef] at h
  exact h

end
end Connection
