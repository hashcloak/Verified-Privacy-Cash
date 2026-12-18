import Connection.Proofs.ExampleDeployment
open Aeneas Aeneas.Std Result PrivacyCash.Model

/-! # The example deployment's genesis and `initialize` (not for review)

Genesis holds two plain accounts: the user `pk 1` and the admin `adminKey` (`pk 2`), 10000
lamports each. Rent is an account's size plus one lamport, so the pool's, the tree's, the
config's and the nullifier accounts' rents all differ. The admin initializes the pool
(`ex_init_ok`). Also the helpers every example instruction uses: Anchor's `init`
(`init_step`), `initialize` and `transact` from their parts, and `ProgramOrPlain`. -/

namespace Connection.Example
open zkcash_core
attribute [local instance] poseidon specSha

theorem initLoop_complete (iter : core.ops.range.Range Usize)
    (a : Std.Array (Std.Array U8 32#usize) 26#usize) (z : Std.Array (Std.Array U8 32#usize) 41#usize)
    (hk : iter.start.val ≤ 26) (hend : iter.end.val = 26) :
    merkle_tree.initialize_loop iter a z ⦃ _ => True ⦄ := by
  unfold merkle_tree.initialize_loop
  apply loop.spec_decr_nat
    (fun x : (core.ops.range.Range Usize) × (Std.Array (Std.Array U8 32#usize) 26#usize) => 26 - x.1.start.val)
    (fun x => x.1.start.val ≤ 26 ∧ x.1.end.val = 26)
  · rintro ⟨it, a⟩ ⟨hk, hend⟩
    dsimp only at hk hend ⊢
    unfold merkle_tree.initialize_loop.body
    step*
    all_goals (
      have ho : o = some i := ‹_›
      have hlt : it.start.val < it.end.val := by
        by_contra hc; rw [if_neg hc] at o_post; rw [o_post.1] at ho; cases ho
      rw [if_pos hlt] at o_post
      obtain ⟨hoo, hs1⟩ := o_post
      rw [hoo] at ho; cases ho)
    · simp; omega
    · simp; omega
    · refine ⟨by omega, by rw [o_post1]; exact hend, by omega⟩
  · exact ⟨hk, hend⟩

theorem ex_admin_initialize (tk0 : admin.TreeTokenAccount) (c0 : admin.GlobalConfig) (auth : Pubkey) (b1 b2 b3 : U8) :
    admin.initialize exHasher zeroTree tk0 c0 auth b1 b2 b3 ⦃ r => r.1 = .Ok () ∧
      r.2.1.root_history.val[0]! = enc (zNat 26) ∧ r.2.1.next_index = 0#u64 ∧ r.2.1.bump = b1 ∧
      r.2.1.max_deposit_amount = admin.DEFAULT_MAX_DEPOSIT_AMOUNT ∧ r.2.2.1.bump = b2 ∧
      r.2.2.2.bump = b3 ⦄ := by
  unfold admin.initialize admin.init_tree merkle_tree.initialize
  step*
  have hx : x.val = 26 := by rw [x_post]; simp [admin.MERKLE_TREE_HEIGHT]
  bstep (rfl : exHasher.zero_bytes = ok exZ)
  step with initLoop_complete { start := 0#usize, «end» := x } _ _ (by simp) (by simpa using hx)
  step*
  rename_i hroot _ _ _
  rw [x_post, Std.Array.set_val_eq, getElem!_pos _ _ (by simp)]
  simp only [List.getElem_set]
  rw [hroot]
  have := exZ_get (i := 26) (by omega)
  rw [getElem!_pos _ _ (by simp)] at this
  simpa [hx] using this

/-! ## Rent, genesis, the signers -/

/-- The example's rent: an account of `n` bytes needs `n + 1` lamports (sizes up to 10000). -/
def rent : Nat → U64 := fun n => ⟨BitVec.ofNat 64 (min n 10000 + 1)⟩

theorem rent_val (n : ℕ) : (rent n).val = min n 10000 + 1 := by
  simp only [rent, UScalar.val]
  exact Nat.mod_eq_of_lt (by omega)

/-- The runtime facts for the example rent, on a 64-bit `usize` (not provable in Lean: `Usize.max`
    depends on the platform running Lean). -/
theorem exRuntime (h64 : Usize.max = 2 ^ 64 - 1) : RuntimeFacts rent :=
  ⟨h64, fun n => by rw [rent_val]; omega⟩

def exS0 : State := fun k =>
  if k = pk 1#u8 ∨ k = adminKey then { lamports := 10000#u64, owner := systemProgram, data := .empty }
  else Account.default

/-- A user's Solana transactions: signed by `pk 1`. -/
def txEnv : TxEnv := { signers := [pk 1#u8], minimumBalance := some rent }
/-- The admin's Solana transactions: signed by `adminKey`. -/
def adminEnv : TxEnv := { signers := [adminKey], minimumBalance := some rent }

/-- The example transactions' rent is positive (core-model's `Run` requires it). -/
theorem exTx_rentPositive : txEnv.RentPositive := by
  intro mb h n
  simp only [txEnv, Option.some.injEq] at h
  subst h; rw [rent_val]; omega

theorem adminTx_rentPositive : adminEnv.RentPositive := by
  intro mb h n
  simp only [adminEnv, Option.some.injEq] at h
  subst h; rw [rent_val]; omega

def exInitA : InitializeAccounts :=
  { treeAccount := deployment.pda merkleTreeSeeds, treeTokenAccount := deployment.pda treeTokenSeeds,
    globalConfig := deployment.pda globalConfigSeeds, authority := adminKey,
    systemProgram := systemProgram }

theorem exGenesis : Genesis deployment.programId exS0 := by
  intro k; unfold exS0; split <;> decide

/-- The example program is not the System Program. -/
theorem exProgramNotSystem : ProgramNotSystem deployment := by unfold ProgramNotSystem deployment; decide +kernel

/-- Anchor's `init` succeeds on an empty address, paid by a system account that can pay. -/
theorem initAccount_some {pid : Pubkey} {s : State} {mb : Nat → U64} {payer key : Pubkey}
    {space : Nat} {data : AccountData} (hzero : (s key).lamports.val = 0)
    (ho : (s payer).owner = systemProgram) (hd : (s payer).data.isEmpty)
    (hle : (mb space).val ≤ (s payer).lamports.val) (hne : payer ≠ key)
    (hfit : (mb space).val ≤ U64.max) :
    ∃ s', s.initAccount pid mb payer key space data = some s' := by
  unfold State.initAccount
  simp only [hzero, if_true]
  unfold State.systemTransfer systemTransferBalances
  rw [if_pos ⟨ho, hd, hle⟩]
  simp only
  rw [if_pos (by simp only [State.balances, setBalance, if_neg (Ne.symm hne), hzero]; omega)]
  exact ⟨_, rfl⟩


def treeA : Pubkey := deployment.pda merkleTreeSeeds
def tokenA : Pubkey := deployment.pda treeTokenSeeds
def configA : Pubkey := deployment.pda globalConfigSeeds

theorem addr_facts : treeA ≠ pk 1#u8 ∧ tokenA ≠ pk 1#u8 ∧ configA ≠ pk 1#u8 ∧ treeA ≠ tokenA ∧ treeA ≠ configA ∧
    tokenA ≠ configA ∧ treeA ≠ systemProgram ∧ treeA ≠ adminKey ∧ tokenA ≠ adminKey ∧
    configA ≠ adminKey ∧ pk 1#u8 ≠ adminKey := by
  unfold treeA tokenA configA
  decide +kernel

theorem exb {ε α β : Type} (a : α) (f : α → Except ε β) : (Except.ok a >>= f) = f a := rfl

/-- Anchor's `init` with the example rent, on an empty address: what it does to every account. -/
theorem init_step {s : State} {pid payer key : Pubkey} {space : Nat} {data : AccountData}
    (hzero : (s key).lamports.val = 0) (ho : (s payer).owner = systemProgram)
    (hd : (s payer).data.isEmpty) (hle : (rent space).val ≤ (s payer).lamports.val)
    (hne : payer ≠ key) :
    ∃ s', s.initAccount pid rent payer key space data = some s' ∧
      (s' payer).owner = (s payer).owner ∧ (s' payer).data = (s payer).data ∧
      (s' payer).lamports.val = (s payer).lamports.val - (rent space).val ∧
      (s' key).owner = pid ∧ (s' key).data = data ∧ (s' key).lamports.val = (rent space).val ∧
      (∀ k, k ≠ payer → k ≠ key → s' k = s k) ∧
      (fun k => (s' k).lamports.val) =
        moveN (fun k => (s k).lamports.val) payer key (rent space).val := by
  obtain ⟨s', h⟩ := initAccount_some (pid := pid) (mb := rent) (space := space) (data := data) hzero
    ho hd hle hne (by scalar_tac)
  obtain ⟨-, -, -, hl, hok, hdk, hk⟩ := initAccount_empty hzero h
  refine ⟨s', h, (hk payer hne).1, (hk payer hne).2, ?_, hok, hdk, ?_, fun k h1 h2 => ?_,
    by rw [hl]⟩
  · rw [show (s' payer).lamports.val = _ from congrFun hl payer]
    simp only [moveN, Function.update_of_ne hne, Function.update_self]
  · rw [show (s' key).lamports.val = _ from congrFun hl key]
    simp only [moveN, Function.update_self, Function.update_of_ne (Ne.symm hne), hzero]
    omega
  · have hlk : (s' k).lamports.val = (s k).lamports.val := by
      rw [show (s' k).lamports.val = _ from congrFun hl k, moveN_other _ _ h1 h2]
    obtain ⟨e1, e2⟩ := hk k h2
    have hlk' : (s' k).lamports = (s k).lamports := UScalar.eq_of_val_eq hlk
    cases hs : s' k; cases hs' : s k
    rw [hs] at e1 e2 hlk'; rw [hs'] at e1 e2 hlk'
    simp only at e1 e2 hlk'
    rw [e1, e2, hlk']

theorem set_data_lamports (s : State) (key : Pubkey) (dt : AccountData) :
    (fun k => ((s.set key { s key with data := dt }) k).lamports.val) = fun k => (s k).lamports.val := by
  funext k; by_cases h : k = key
  · subst h; simp
  · simp [State.set, h]

/-- `initialize` succeeds when each of its parts does. -/
theorem execInitialize_ok_of {d : Deployment} {s : State} {tx : TxEnv} {a : InitializeAccounts}
    {mb : Nat → U64} {s₁ : State} {tree : merkle_tree.MerkleTreeAccount}
    {token : admin.TreeTokenAccount} {config : admin.GlobalConfig}
    (hv : InitializeAccountsValid d.toAddresses s tx.toTxContext a)
    (hmb : tx.minimumBalance = some mb)
    (hinit : ((s.initAccount d.programId mb a.authority a.treeAccount treeAccountSpace
        (.treeAccount zeroTree)).bind
      (·.initAccount d.programId mb a.authority a.treeTokenAccount treeTokenAccountSpace
        (.treeToken ⟨Std.Array.repeat 32#usize 0#u8, 0#u8⟩))).bind
      (·.initAccount d.programId mb a.authority a.globalConfig globalConfigSpace
        (.globalConfig ⟨Std.Array.repeat 32#usize 0#u8, 0#u16, 0#u16, 0#u16, 0#u8⟩)) = some s₁)
    (hadm : admin.check_admin a.authority d.adminPubkey = ok (.Ok ()))
    (hres : admin.initialize d.crypto.hasher zeroTree ⟨Std.Array.repeat 32#usize 0#u8, 0#u8⟩
        ⟨Std.Array.repeat 32#usize 0#u8, 0#u16, 0#u16, 0#u16, 0#u8⟩ a.authority
        (d.canonicalBump merkleTreeSeeds) (d.canonicalBump treeTokenSeeds)
        (d.canonicalBump globalConfigSeeds) = ok (.Ok (), tree, token, config))
    (hTL : TL [a.treeAccount, a.treeTokenAccount, a.globalConfig, a.authority, a.systemProgram]
        (fun k => (s₁ k).lamports.val)
      = TL [a.treeAccount, a.treeTokenAccount, a.globalConfig, a.authority, a.systemProgram]
        (fun k => (s k).lamports.val)) :
    execInitialize d s tx a = .ok (((s₁.set a.treeAccount { s₁ a.treeAccount with data := .treeAccount tree }).set
        a.treeTokenAccount { (s₁.set a.treeAccount { s₁ a.treeAccount with data := .treeAccount tree })
          a.treeTokenAccount with data := .treeToken token }).set a.globalConfig
        { ((s₁.set a.treeAccount { s₁ a.treeAccount with data := .treeAccount tree }).set
          a.treeTokenAccount { (s₁.set a.treeAccount { s₁ a.treeAccount with data := .treeAccount tree })
            a.treeTokenAccount with data := .treeToken token }) a.globalConfig with
          data := .globalConfig config }) := by
  unfold execInitialize
  rw [if_neg (not_not.mpr hv)]
  split
  · rename_i h; rw [hmb] at h; cases h
  rename_i mb' h; rw [hmb] at h; cases h
  split
  · rename_i h; rw [hinit] at h; cases h
  rename_i s₁' h; rw [hinit] at h; cases h
  rw [show ofResult (admin.check_admin a.authority d.adminPubkey) = .ok (.Ok ()) by
    simp [ofResult, hadm, Option.ofResult], exb]
  rw [show ofResult (admin.initialize d.crypto.hasher zeroTree ⟨Std.Array.repeat 32#usize 0#u8, 0#u8⟩
        ⟨Std.Array.repeat 32#usize 0#u8, 0#u16, 0#u16, 0#u16, 0#u8⟩ a.authority
        (d.canonicalBump merkleTreeSeeds) (d.canonicalBump treeTokenSeeds)
        (d.canonicalBump globalConfigSeeds)) = .ok (.Ok (), tree, token, config) by
    simp [ofResult, hres, Option.ofResult], exb]
  unfold checkBalanced
  have hbal := totalLamports_eq (((s₁.set a.treeAccount { s₁ a.treeAccount with data := .treeAccount tree }).set
        a.treeTokenAccount { (s₁.set a.treeAccount { s₁ a.treeAccount with data := .treeAccount tree })
          a.treeTokenAccount with data := .treeToken token }).set a.globalConfig
        { ((s₁.set a.treeAccount { s₁ a.treeAccount with data := .treeAccount tree }).set
          a.treeTokenAccount { (s₁.set a.treeAccount { s₁ a.treeAccount with data := .treeAccount tree })
            a.treeTokenAccount with data := .treeToken token }) a.globalConfig with
          data := .globalConfig config }) [a.treeAccount, a.treeTokenAccount, a.globalConfig, a.authority, a.systemProgram]
  rw [set_data_lamports, set_data_lamports, set_data_lamports, hTL, ← totalLamports_eq] at hbal
  have hbal' := (Nat.cast_inj (R := ℤ)).mp hbal
  simp only [hbal']
  rfl


theorem acct_eq (x : Account) (l : U64) (o : Pubkey) (d : AccountData) (hl : x.lamports.val = l.val)
    (ho : x.owner = o) (hd : x.data = d) : x = ⟨l, o, d⟩ := by
  cases x; simp only at hl ho hd; rw [UScalar.eq_of_val_eq hl, ho, hd]

/-- The admin check passes for the admin key. -/
theorem check_admin_ok : admin.check_admin adminKey (some adminKey) = ok (.Ok ()) := by
  simp [admin.check_admin, core.array.equality.PartialEqArray.eq, adminKey, pk, List.allM,
    Std.Array.make]

/-- **`initialize` succeeds** on the example genesis, with this state afterwards. -/
theorem ex_init_ok : ∃ (s₁ : State) (tree : merkle_tree.MerkleTreeAccount)
    (token : admin.TreeTokenAccount) (config : admin.GlobalConfig),
    execInitialize deployment exS0 adminEnv exInitA = .ok s₁ ∧
    s₁ treeA = ⟨4137#u64, deployment.programId, .treeAccount tree⟩ ∧
    s₁ tokenA = ⟨42#u64, deployment.programId, .treeToken token⟩ ∧
    s₁ configA = ⟨49#u64, deployment.programId, .globalConfig config⟩ ∧
    s₁ adminKey = ⟨5772#u64, systemProgram, .empty⟩ ∧
    (∀ k, k ≠ treeA → k ≠ tokenA → k ≠ configA → k ≠ adminKey → s₁ k = exS0 k) ∧
    TreeShape tree ∧ (∀ j : Fin 100, Canonical tree.root_history.val[j.val]!) ∧
    (∀ j : Fin 26, Canonical tree.subtrees.val[j.val]!) ∧ tree.root_history.val[0]! = enc (zNat 26) ∧
    tree.next_index = 0#u64 ∧ tree.bump = 255#u8 ∧
    tree.max_deposit_amount = admin.DEFAULT_MAX_DEPOSIT_AMOUNT ∧ token.bump = 255#u8 ∧
    config.bump = 255#u8 ∧ config.deposit_fee_rate.val = 0 ∧ config.withdrawal_fee_rate.val = 25 ∧
    config.fee_error_margin.val = 500 := by
  obtain ⟨-, -, -, h4, h5, h6, -, h1, h2, h3, -⟩ := addr_facts
  have hvalid : InitializeAccountsValid deployment.toAddresses exS0 adminEnv.toTxContext exInitA := by
    refine ⟨⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, by simp [exInitA, adminEnv], rfl⟩ <;>
      (unfold Initializable exInitA; decide +kernel)
  obtain ⟨sA, hA, oA, dA, lA, oAk, dAk, lAk, kA, mA⟩ := init_step (pid := deployment.programId)
    (space := treeAccountSpace) (data := .treeAccount zeroTree) (s := exS0)
    (payer := exInitA.authority) (key := exInitA.treeAccount)
    (by unfold exS0 exInitA; decide +kernel) (by unfold exS0 exInitA; decide +kernel)
    (by unfold exS0 exInitA; decide +kernel) (by unfold exS0 exInitA; decide +kernel) h1.symm
  have lA' : (sA exInitA.authority).lamports.val = 5863 := by
    rw [lA]; unfold exS0 exInitA; decide +kernel
  obtain ⟨sB, hB, oB, dB, lB, oBk, dBk, lBk, kB, mB⟩ := init_step (pid := deployment.programId)
    (space := treeTokenAccountSpace) (data := .treeToken ⟨Std.Array.repeat 32#usize 0#u8, 0#u8⟩)
    (s := sA) (payer := exInitA.authority) (key := exInitA.treeTokenAccount)
    (by rw [kA exInitA.treeTokenAccount h2 (Ne.symm h4)]; unfold exS0 exInitA; decide +kernel)
    (by rw [oA]; unfold exS0 exInitA; decide +kernel)
    (by rw [dA]; unfold exS0 exInitA; decide +kernel) (by rw [lA', rent_val]; unfold treeTokenAccountSpace; omega) h2.symm
  have lB' : (sB exInitA.authority).lamports.val = 5821 := by
    rw [lB, lA', rent_val]; unfold treeTokenAccountSpace; omega
  obtain ⟨sC, hC, oC, dC, lC, oCk, dCk, lCk, kC, mC⟩ := init_step (pid := deployment.programId)
    (space := globalConfigSpace)
    (data := .globalConfig ⟨Std.Array.repeat 32#usize 0#u8, 0#u16, 0#u16, 0#u16, 0#u8⟩)
    (s := sB) (payer := exInitA.authority) (key := exInitA.globalConfig)
    (by rw [kB exInitA.globalConfig h3 (Ne.symm h6), kA exInitA.globalConfig h3 (Ne.symm h5)]; unfold exS0 exInitA; decide +kernel)
    (by rw [oB, oA]; unfold exS0 exInitA; decide +kernel)
    (by rw [dB, dA]; unfold exS0 exInitA; decide +kernel) (by rw [lB', rent_val]; unfold globalConfigSpace; omega) h3.symm
  obtain ⟨⟨r, tree, token, config⟩, hres, hr, hT0, hTn, hTb, hTm, hkb, hcb⟩ := (WP.spec_equiv_exists _ _).mp
    (ex_admin_initialize ⟨Std.Array.repeat 32#usize 0#u8, 0#u8⟩
      ⟨Std.Array.repeat 32#usize 0#u8, 0#u16, 0#u16, 0#u16, 0#u8⟩ exInitA.authority
      (deployment.canonicalBump merkleTreeSeeds) (deployment.canonicalBump treeTokenSeeds)
      (deployment.canonicalBump globalConfigSeeds))
  simp only at hr; subst hr
  obtain ⟨hshape, hdr, hwr, hmr, hroots, hsubs, -, -, -⟩ :=
    adminInitialize_ok exHashesAgree.zeroBytes_canonical zeroTree_history zeroTree_subtrees hres
  set K := [exInitA.treeAccount, exInitA.treeTokenAccount, exInitA.globalConfig,
      exInitA.authority, exInitA.systemProgram] with hK
  have t3 : TL K (fun k => (sC k).lamports.val) = TL K (fun k => (sB k).lamports.val) := by
    rw [mC]; exact TL_moveN (by simp [hK]) (by simp [hK]) _ (by rw [lB', rent_val]; unfold globalConfigSpace; omega)
  have t2 : TL K (fun k => (sB k).lamports.val) = TL K (fun k => (sA k).lamports.val) := by
    rw [mB]; exact TL_moveN (by simp [hK]) (by simp [hK]) _ (by rw [lA', rent_val]; unfold treeTokenAccountSpace; omega)
  have t1 : TL K (fun k => (sA k).lamports.val) = TL K (fun k => (exS0 k).lamports.val) := by
    rw [mA]; exact TL_moveN (by simp [hK]) (by simp [hK]) _
      (by unfold exS0 exInitA; decide +kernel)
  have hTL : TL K (fun k => (sC k).lamports.val) = TL K (fun k => (exS0 k).lamports.val) := by
    rw [t3, t2, t1]
  have n1 : treeA ≠ exInitA.treeTokenAccount := h4
  have n2 : treeA ≠ exInitA.globalConfig := h5
  have n3 : tokenA ≠ exInitA.globalConfig := h6
  have n4 : tokenA ≠ exInitA.treeAccount := Ne.symm h4
  have n5 : configA ≠ exInitA.treeAccount := Ne.symm h5
  have n6 : configA ≠ exInitA.treeTokenAccount := Ne.symm h6
  have n7 : adminKey ≠ exInitA.treeAccount := Ne.symm h1
  have n8 : adminKey ≠ exInitA.treeTokenAccount := Ne.symm h2
  have n9 : adminKey ≠ exInitA.globalConfig := Ne.symm h3
  have m1 : exInitA.treeTokenAccount ≠ exInitA.treeAccount := Ne.symm h4
  have m2 : exInitA.globalConfig ≠ exInitA.treeTokenAccount := Ne.symm h6
  have m3 : exInitA.globalConfig ≠ exInitA.treeAccount := Ne.symm h5
  have p1 : treeA = exInitA.treeAccount := rfl
  have p2 : tokenA = exInitA.treeTokenAccount := rfl
  have p3 : configA = exInitA.globalConfig := rfl
  refine ⟨_, tree, token, config,
    execInitialize_ok_of hvalid rfl (by rw [hA, Option.bind_some, hB, Option.bind_some, hC])
      check_admin_ok hres hTL,
    ?_, ?_, ?_, ?_, ?_, hshape, hroots.2, hsubs, hT0, hTn, hTb, hTm, hkb, hcb, hdr, hwr, hmr⟩
  · -- the tree account
    simp only [State.set, if_neg n2, if_neg n1, if_pos p1]
    rw [kC exInitA.treeAccount h1 h5, kB exInitA.treeAccount h1 h4]
    exact acct_eq _ _ _ _ (by rw [lAk]; rfl) oAk rfl
  · -- the pool
    simp only [State.set, if_neg n3, if_pos p2, if_neg m1]
    rw [kC exInitA.treeTokenAccount h2 h6]
    exact acct_eq _ _ _ _ (by rw [lBk]; rfl) oBk rfl
  · -- the config
    simp only [State.set, if_pos p3, if_neg m2, if_neg m3]
    exact acct_eq _ _ _ _ (by rw [lCk]; rfl) oCk rfl
  · -- the authority
    simp only [State.set, if_neg n9, if_neg n8, if_neg n7]
    have hl : (sC exInitA.authority).lamports.val = 5772 := by
      rw [lC, lB', rent_val]; unfold globalConfigSpace; omega
    have ho : (sC exInitA.authority).owner = systemProgram :=
      (oC.trans (oB.trans oA)).trans (by unfold exS0 exInitA; decide +kernel)
    have hd : (sC exInitA.authority).data = .empty :=
      (dC.trans (dB.trans dA)).trans (by unfold exS0 exInitA; decide +kernel)
    exact acct_eq _ _ _ _ (hl.trans (by simp)) ho hd
  · intro k e1 e2 e3 e4
    have f1 : k ≠ exInitA.treeAccount := e1
    have f2 : k ≠ exInitA.treeTokenAccount := e2
    have f3 : k ≠ exInitA.globalConfig := e3
    simp only [State.set, if_neg f1, if_neg f2, if_neg f3]
    rw [kC k e4 e3, kB k e4 e2, kA k e4 e1]


theorem withBalances_set_lamports (s : State) (b : Pubkey → U64) (key : Pubkey) (dt : AccountData) :
    (fun k => (((s.withBalances b).set key { (s.withBalances b) key with data := dt }) k).lamports.val)
      = fun k => (b k).val := by
  funext k; by_cases h : k = key
  · subst h; simp [State.withBalances]
  · simp [State.set, h, State.withBalances]

/-- `transact` succeeds when each of its parts does. -/
theorem execTransact_ok_of {d : Deployment} {s : State} {tx : TxEnv} {a : TransactAccounts}
    {proof : transact.Proof} {ext : I64} {fee : U64} {out1 out2 : Slice U8}
    {tree : merkle_tree.MerkleTreeAccount} {tt : admin.TreeTokenAccount} {config : admin.GlobalConfig}
    {mb : Nat → U64} {s₁ : State} {ap : transact.Appended} {env' : SolEnv}
    {tree' : merkle_tree.MerkleTreeAccount}
    (htd : (s a.treeAccount).data = .treeAccount tree) (hpd : (s a.treeTokenAccount).data = .treeToken tt)
    (hcd : (s a.globalConfig).data = .globalConfig config)
    (hv : TransactAccountsValid d.toAddresses s tx.toTxContext a proof.input_nullifiers.val[0]!
      proof.input_nullifiers.val[1]! tree tt config)
    (hmb : tx.minimumBalance = some mb)
    (hinit : (s.initAccount d.programId mb a.signer a.nullifier0 nullifierAccountSpace (.nullifier 0#u8)).bind
        (·.initAccount d.programId mb a.signer a.nullifier1 nullifierAccountSpace (.nullifier 0#u8)) = some s₁)
    (hh : transact.transact d.crypto.hasher arkFr d.crypto.sha256 d.crypto.proofVerifier solRuntime
        { accounts := s₁, balances := s₁.balances, signer := a.signer,
          treeToken := a.treeTokenAccount, recipient := a.recipient,
          feeRecipient := a.feeRecipientAccount, rentExemptMinimum := some (mb treeTokenAccountSpace) }
        tree config proof ext fee a.recipient a.feeRecipientAccount out1 out2 = ok (.Ok ap, env', tree'))
    (hTL : TL [a.treeAccount, a.nullifier0, a.nullifier1, a.nullifier2, a.nullifier3, a.treeTokenAccount,
          a.globalConfig, a.recipient, a.feeRecipientAccount, a.signer, a.systemProgram]
        (fun k => (env'.balances k).val)
      = TL [a.treeAccount, a.nullifier0, a.nullifier1, a.nullifier2, a.nullifier3, a.treeTokenAccount,
          a.globalConfig, a.recipient, a.feeRecipientAccount, a.signer, a.systemProgram]
        (fun k => (s k).lamports.val)) :
    ∃ events, execTransact d s tx a proof ext fee out1 out2 = .ok ((s₁.withBalances env'.balances).set
      a.treeAccount { (s₁.withBalances env'.balances) a.treeAccount with data := .treeAccount tree' }, events) := by
  unfold execTransact
  split
  rotate_left
  · rename_i hn; exact (hn _ _ _ htd hpd hcd).elim
  rename_i tree0 tt0 config0 e1 e2 e3
  rw [htd] at e1; rw [hpd] at e2; rw [hcd] at e3
  cases e1; cases e2; cases e3
  rw [if_neg (not_not.mpr hv)]
  split
  · rename_i h; rw [hmb] at h; cases h
  rename_i mb' h; rw [hmb] at h; cases h
  split
  · rename_i h; rw [hinit] at h; cases h
  rename_i s₁' h; rw [hinit] at h; cases h
  dsimp only
  rw [show ofResult (transact.transact d.crypto.hasher arkFr d.crypto.sha256 d.crypto.proofVerifier solRuntime
        { accounts := s₁, balances := s₁.balances, signer := a.signer,
          treeToken := a.treeTokenAccount, recipient := a.recipient,
          feeRecipient := a.feeRecipientAccount, rentExemptMinimum := some (mb treeTokenAccountSpace) }
        tree config proof ext fee a.recipient a.feeRecipientAccount out1 out2) = .ok (.Ok ap, env', tree') by
    simp [ofResult, hh, Option.ofResult], exb]
  unfold checkBalanced
  have hbal := totalLamports_eq ((s₁.withBalances env'.balances).set a.treeAccount
    { (s₁.withBalances env'.balances) a.treeAccount with data := .treeAccount tree' })
    [a.treeAccount, a.nullifier0, a.nullifier1, a.nullifier2, a.nullifier3, a.treeTokenAccount,
      a.globalConfig, a.recipient, a.feeRecipientAccount, a.signer, a.systemProgram]
  rw [withBalances_set_lamports, hTL, ← totalLamports_eq] at hbal
  have hbal' := (Nat.cast_inj (R := ℤ)).mp hbal
  simp only [hbal']
  exact ⟨_, rfl⟩



/-- `TransactAssumptions.distinctNullifiers` for one proof whose two input nullifiers differ
    (whether or not it verifies). -/
theorem distinctNullifiers_of_ne {d : Deployment} {proof : zkcash_core.transact.Proof}
    (h : proof.input_nullifiers.val[0]! ≠ proof.input_nullifiers.val[1]!) :
    Groth16Sound d.crypto NullifiersDiffer {proof} :=
  fun p hp _ => by rw [Set.mem_singleton_iff] at hp; subst hp; exact h


/-- The example's three fixed addresses differ (the example derivation tells their seeds apart by
    length). -/
theorem ex_fixed_addresses : DistinctAddresses deployment.toAddresses
    {deployment.pdaInput merkleTreeSeeds, deployment.pdaInput treeTokenSeeds, deployment.pdaInput globalConfigSeeds} := by
  intro x hx y hy hxy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first | rfl | (exfalso; revert hxy; unfold deployment; decide +kernel)

/-- Every account of `exS0` is an untouched system account. -/
theorem exS0_plain (k : Pubkey) : (exS0 k).owner = systemProgram ∧ (exS0 k).data = .empty := by
  unfold exS0; split_ifs <;> exact ⟨rfl, rfl⟩


/-! ## Only the program's accounts and untouched system accounts -/

/-- `ProgramOrPlain d s`: every account is the program's (with one of its account types) or an
    untouched system account. Stronger than `PdasOnlyByProgram`; the example states satisfy it. -/
def ProgramOrPlain (d : Deployment) (s : State) : Prop :=
  ∀ k, ((s k).owner = d.programId ∧ (s k).data.isProgramData = true) ∨
    ((s k).owner = systemProgram ∧ (s k).data = .empty)

/-- An accepted `transact` keeps `ProgramOrPlain`: it only creates two nullifier accounts and
    rewrites the tree. -/
theorem programOrPlain_transact {d : Deployment} {s s' : State} {tx : TxEnv} {a : TransactAccounts}
    {proof : transact.Proof} {ext : I64} {fee : U64} {out1 out2 : Slice U8}
    {events : List CommitmentData} (h : ProgramOrPlain d s)
    (hx : execTransact d s tx a proof ext fee out1 out2 = .ok (s', events)) :
    ProgramOrPlain d s' := by
  obtain ⟨tree, tt, config, mb, s₁, env', tree', ap, hvalid, hmb, hs₁, hhandler, hs', -⟩ := execTransact_ok hx
  obtain ⟨sA, hA1, hA2⟩ := Option.bind_eq_some_iff.mp hs₁
  obtain ⟨o0, d0, k0⟩ := initAccount_ownerData hA1
  obtain ⟨o1, d1, k1⟩ := initAccount_ownerData hA2
  have hs'k : ∀ k, (s' k).owner = (s₁ k).owner ∧
      (s' k).data = (if k = a.treeAccount then .treeAccount tree' else (s₁ k).data) := by
    intro k; rw [hs']
    by_cases hk : k = a.treeAccount
    · subst hk; simp [State.set, State.withBalances]
    · simp [State.set, hk, State.withBalances]
  have hown : ∀ k, (s k).owner = d.programId → (s₁ k).owner = d.programId := by
    intro k hk
    by_cases h1 : k = a.nullifier1
    · rw [h1]; exact o1
    rw [(k1 k h1).1]
    by_cases h0 : k = a.nullifier0
    · rw [h0]; exact o0
    rw [(k0 k h0).1]; exact hk
  intro k
  obtain ⟨e1, e2⟩ := hs'k k
  by_cases ht : k = a.treeAccount
  · left; rw [e1, e2, if_pos ht]
    exact ⟨hown k (ht ▸ hvalid.treeAccount.1.1), rfl⟩
  rw [e1, e2, if_neg ht]
  by_cases h1 : k = a.nullifier1
  · left; rw [h1]; exact ⟨o1, by rw [d1]; rfl⟩
  rw [(k1 k h1).1, (k1 k h1).2]
  by_cases h0 : k = a.nullifier0
  · left; rw [h0]; exact ⟨o0, by rw [d0]; rfl⟩
  rw [(k0 k h0).1, (k0 k h0).2]; exact h k

/-- The state after the example's `initialize` satisfies `ProgramOrPlain`. -/
theorem ex_init_programOrPlain {s₁ : State}
    (h1 : step deployment exS0 adminEnv (.initialize exInitA) = .ok (s₁, [])) :
    ProgramOrPlain deployment s₁ := by
  obtain ⟨s₁', tree, token, config, hinit, hT, hK, hC, hP, hO, -⟩ := ex_init_ok
  have hinitStep : step deployment exS0 adminEnv (.initialize exInitA) = .ok (s₁', []) := by
    show (do let s' ← execInitialize deployment exS0 adminEnv exInitA; pure (s', [])) = _
    rw [hinit]; rfl
  obtain rfl : s₁ = s₁' := (Prod.mk.inj (Except.ok.inj (h1.symm.trans hinitStep))).1
  intro k
  by_cases h1 : k = treeA
  · subst h1; rw [hT]; exact Or.inl ⟨rfl, rfl⟩
  by_cases h2 : k = tokenA
  · subst h2; rw [hK]; exact Or.inl ⟨rfl, rfl⟩
  by_cases h3 : k = configA
  · subst h3; rw [hC]; exact Or.inl ⟨rfl, rfl⟩
  by_cases h4 : k = adminKey
  · subst h4; rw [hP]; exact Or.inr ⟨rfl, rfl⟩
  rw [hO k h1 h2 h3 h4]; exact Or.inr (exS0_plain k)

end Connection.Example
