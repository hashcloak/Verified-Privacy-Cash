import Connection.Proofs.ExampleInit
import Connection.Proofs.StepComplete
open Aeneas Aeneas.Std Result PrivacyCash.Model

/-! # The example `transact` instructions, from any state (not for review)

A deposit and a withdrawal by the user `pk 1`, each with any root, public amount, input
nullifiers, output commitments and payees, from any state that has the facts the instruction
needs; afterwards, the state account by account. The example code run
(`Proofs/WitnessRun.lean`) and the completeness examples (`Proofs/ExampleComplete.lean`) use them. -/

namespace Connection.Example
open zkcash_core
attribute [local instance] poseidon specSha

/-! ## The instructions' accounts and proof bytes -/

/-- The accounts of an example `transact` instruction with input nullifiers `n0`, `n1`, paying
    `rec` and the fee recipient `feeRec`. -/
def txAccounts (n0 n1 : Std.Array U8 32#usize) (rec feeRec : Pubkey) : TransactAccounts :=
  { treeAccount := treeA, nullifier0 := deployment.pda (nullifier0Seeds n0),
    nullifier1 := deployment.pda (nullifier1Seeds n1),
    nullifier2 := deployment.pda (nullifier0Seeds n1),
    nullifier3 := deployment.pda (nullifier1Seeds n0), treeTokenAccount := tokenA,
    globalConfig := configA, recipient := rec, feeRecipientAccount := feeRec, signer := pk 1#u8,
    systemProgram := systemProgram }

/-- The proof bytes of an example `transact` instruction: the key's `alpha` as `proof_a`, then the
    root, the public amount, the external data hash, the input nullifiers and the output
    commitments. -/
def txProof (root pubAmt eh n0 n1 c0 c1 : Std.Array U8 32#usize) : transact.Proof :=
  { proof_a := verifying_key.VERIFYING_KEY.vk_alpha_g1, proof_b := Std.Array.repeat 128#usize 0#u8,
    proof_c := zeros64, root := root, public_amount := pubAmt, ext_data_hash := eh,
    input_nullifiers := Std.Array.make 2#usize [n0, n1] (by simp),
    output_commitments := Std.Array.make 2#usize [c0, c1] (by simp) }

/-- The addresses an example instruction with accounts `a` needs distinct. -/
structure StepAddrs (a : TransactAccounts) : Prop where
  nf0 : a.nullifier0 ≠ treeA ∧ a.nullifier0 ≠ tokenA ∧ a.nullifier0 ≠ configA ∧
    a.nullifier0 ≠ pk 1#u8
  nf1 : a.nullifier1 ≠ treeA ∧ a.nullifier1 ≠ tokenA ∧ a.nullifier1 ≠ configA ∧
    a.nullifier1 ≠ pk 1#u8
  nf01 : a.nullifier0 ≠ a.nullifier1
  recip : a.recipient ≠ treeA ∧ a.recipient ≠ tokenA ∧ a.recipient ≠ configA ∧
    a.recipient ≠ pk 1#u8 ∧ a.recipient ≠ a.nullifier0 ∧ a.recipient ≠ a.nullifier1
  fee : a.feeRecipientAccount ≠ treeA ∧ a.feeRecipientAccount ≠ tokenA ∧
    a.feeRecipientAccount ≠ configA ∧ a.feeRecipientAccount ≠ pk 1#u8 ∧
    a.feeRecipientAccount ≠ a.nullifier0 ∧ a.feeRecipientAccount ≠ a.nullifier1
  recFee : a.recipient ≠ a.feeRecipientAccount

/-- The public inputs and the root an example instruction sends are canonical. -/
structure StepCanonical (root pubAmt n0 n1 c0 c1 : Std.Array U8 32#usize) : Prop where
  root : Canonical root
  pubAmt : Canonical pubAmt
  n0 : Canonical n0
  n1 : Canonical n1
  c0 : Canonical c0
  c1 : Canonical c1

/-! ## The external data hash -/

/-- The external data of an example instruction paying `rec` and `feeRec`, with no encrypted
    outputs, serialized as the spec does. -/
def extDataOf (rec feeRec : Pubkey) (ext : I64) (fee : U64) : Spec.Bytes :=
  Spec.PubkeyToBytes (toPubkey rec) ++ Spec.i64LE ext.val ++ Spec.vecU8 [] ++ Spec.vecU8 [] ++
    Spec.u64LE fee.val ++ Spec.PubkeyToBytes (toPubkey feeRec) ++
    Spec.PubkeyToBytes (toPubkey CodeModel.SOL_ADDRESS)

/-- The external data hash an example instruction sends: its external data's, with the example's
    SHA-256 (the sum of the bytes). Irreducible: elaboration would otherwise compute it whenever it
    compares two closed example instructions. -/
@[irreducible] def extHashOf (rec feeRec : Pubkey) (ext : I64) (fee : U64) : Std.Array U8 32#usize :=
  enc (byteSum (extDataOf rec feeRec ext fee))

theorem byteSum_le (l : Spec.Bytes) : byteSum l ≤ 255 * l.length := by
  induction l with
  | nil => simp [byteSum]
  | cons b l ih =>
    simp only [byteSum, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    have := b.isLt
    omega

theorem extDataOf_length (rec feeRec : Pubkey) (ext : I64) (fee : U64) :
    (extDataOf rec feeRec ext fee).length = 120 := by
  simp [extDataOf, Spec.PubkeyToBytes, Spec.natToBytesLE, Spec.i64LE, Spec.u64LE, Spec.vecU8,
    Spec.u32LE]

theorem extHash_lt (rec feeRec : Pubkey) (ext : I64) (fee : U64) :
    byteSum (extDataOf rec feeRec ext fee) < bn254ScalarModulus := by
  have := byteSum_le (extDataOf rec feeRec ext fee)
  rw [extDataOf_length] at this
  unfold bn254ScalarModulus; omega

theorem canonical_extHashOf (rec feeRec : Pubkey) (ext : I64) (fee : U64) :
    Canonical (extHashOf rec feeRec ext fee) := by
  unfold extHashOf; exact canonical_enc (extHash_lt rec feeRec ext fee)

/-- **An example instruction's external data hash is bound to its external data.** -/
theorem extBound (ctx : TxContext) (n0 n1 : Std.Array U8 32#usize) (rec feeRec : Pubkey)
    (root pubAmt c0 c1 : Std.Array U8 32#usize) (ext : I64) (fee : U64) :
    Spec.externalDataBound (toInputs ⟨ctx, txAccounts n0 n1 rec feeRec,
      ⟨txProof root pubAmt (extHashOf rec feeRec ext fee) n0 n1 c0 c1, ext, fee, emptySlice,
        emptySlice⟩⟩) := by
  unfold Spec.externalDataBound
  rw [ex_extDataHash]
  show _ = toF (extHashOf rec feeRec ext fee)
  have hs : Spec.serealizeExternalData (toInputs ⟨ctx, txAccounts n0 n1 rec feeRec,
      ⟨txProof root pubAmt (extHashOf rec feeRec ext fee) n0 n1 c0 c1, ext, fee, emptySlice,
        emptySlice⟩⟩) = extDataOf rec feeRec ext fee := rfl
  rw [hs, extHashOf, toF_enc (extHash_lt rec feeRec ext fee),
    Nat.mod_eq_of_lt ((extHash_lt rec feeRec ext fee).trans p_lt)]

theorem tokenA_ne_signer : tokenA ≠ pk 1#u8 := by unfold tokenA; decide +kernel

theorem rent_nullifier : (rent nullifierAccountSpace).val = 10 := by
  rw [rent_val]; rfl
theorem rent_pool : (rent treeTokenAccountSpace).val = 42 := by
  rw [rent_val]; rfl

unseal verifying_key.VERIFYING_KEY in
theorem alpha_ne_zeros : verifying_key.VERIFYING_KEY.vk_alpha_g1.val ≠ List.replicate 64 0#u8 := by
  decide +kernel

/-! ## A deposit -/

/-- Anchor's `init` with the example rent, on an address holding any lamports (possibly none,
    possibly more than the rent): the payer pays what the address is missing of the rent
    (nothing if it holds the rent already), and the account becomes the program's. -/
theorem init_step_funded {s : State} {pid payer key : Pubkey} {space : Nat} {data : AccountData}
    (ho : (s payer).owner = systemProgram)
    (hd : (s payer).data.isEmpty)
    (hle : (rent space).val - (s key).lamports.val ≤ (s payer).lamports.val) (hne : payer ≠ key) :
    ∃ s', s.initAccount pid rent payer key space data = some s' ∧
      (s' payer).owner = (s payer).owner ∧ (s' payer).data = (s payer).data ∧
      (s' payer).lamports.val = (s payer).lamports.val - ((rent space).val - (s key).lamports.val) ∧
      (s' key).owner = pid ∧ (s' key).data = data ∧
      (s' key).lamports.val = (s key).lamports.val + ((rent space).val - (s key).lamports.val) ∧
      (∀ k, k ≠ payer → k ≠ key → s' k = s k) ∧
      (fun k => (s' k).lamports.val) =
        moveN (fun k => (s k).lamports.val) payer key ((rent space).val - (s key).lamports.val) := by
  have hpos : 0 < (rent space).val := by rw [rent_val]; omega
  obtain ⟨s', h⟩ := Connection.initAccount_some (pid := pid) (data := data) hne ho hd hle hpos
  obtain ⟨top, -, -, -, htop, hlam, hown, hdat, hoth⟩ := initAccount_spec hne h
  rw [htop hpos] at hlam
  refine ⟨s', h, (hoth payer hne).1, (hoth payer hne).2, ?_, hown, hdat, ?_, fun k h1 h2 => ?_, hlam⟩
  · rw [show (s' payer).lamports.val = _ from congrFun hlam payer]
    simp only [moveN, Function.update_of_ne hne, Function.update_self]
  · rw [show (s' key).lamports.val = _ from congrFun hlam key]
    simp only [moveN, Function.update_self, Function.update_of_ne (Ne.symm hne)]
  · have hlk : (s' k).lamports.val = (s k).lamports.val := by
      rw [show (s' k).lamports.val = _ from congrFun hlam k, moveN_other _ _ h1 h2]
    obtain ⟨e1, e2⟩ := hoth k h2
    exact acct_eq _ _ _ _ hlk e1 e2

/-- The deposit's spec preconditions, from the handler's view after the two nullifier `init`s:
    it deposits `amt` lamports and pays the fee `fee < amt` from the pool, which holds `n ≥ 42`
    lamports before; the fee recipient holds `fb`. -/
theorem depositPre {root pubAmt n0 n1 c0 c1 : Std.Array U8 32#usize} {rec feeRec : Pubkey}
    (haddr : StepAddrs (txAccounts n0 n1 rec feeRec)) (hcan : StepCanonical root pubAmt n0 n1 c0 c1)
    (hne : toF n0 ≠ toF n1) {ext : I64} {fee : U64} {amt : ℕ} (hext : ext.val = amt)
    (hamt : fee.val < amt) (hamt' : amt < 2 ^ 63)
    (hpa : toF pubAmt = ((amt - fee.val : ℕ) : Spec.F)) (s₂ : State)
    (tree : merkle_tree.MerkleTreeAccount) (config : admin.GlobalConfig)
    (hroot : toF root ∈ Set.range (toTree tree).history) (hr0 : toF root ≠ 0)
    (hTn : tree.next_index.val ≤ 2 ^ 26 - 2) (hTm : amt ≤ tree.max_deposit_amount.val)
    (hdr : config.deposit_fee_rate.val = 0) {n : ℕ} (hn : n + amt < 2 ^ 64) (hn42 : 42 ≤ n)
    (hsigB : amt ≤ (s₂ (pk 1#u8)).lamports.val) (hpoolB : (s₂ tokenA).lamports.val = n)
    {fb : ℕ} (hfb : fb + fee.val < 2 ^ 64) (hfeeB : (s₂ feeRec).lamports.val = fb) :
    HandlerPre Unit Unit Unit txEnv.signers exCrypto contracts (txAccounts n0 n1 rec feeRec) s₂
      (rent treeTokenAccountSpace) tree config ∅ (handlerAddr (txAccounts n0 n1 rec feeRec))
      (txProof root pubAmt (extHashOf rec feeRec ext fee) n0 n1 c0 c1) ext fee emptySlice
      emptySlice := by
  unfold HandlerPre
  set a := txAccounts n0 n1 rec feeRec with ha
  set proof := txProof root pubAmt (extHashOf rec feeRec ext fee) n0 n1 c0 c1 with hproof
  set v := rent treeTokenAccountSpace with hv
  obtain ⟨⟨a01, a02, a03, a04⟩, ⟨a11, a12, a13, a14⟩, a0n1, -, ⟨-, f2, -, f4, -⟩, -⟩ := haddr
  replace f2 : feeRec ≠ tokenA := f2
  replace f4 : feeRec ≠ pk 1#u8 := f4
  obtain ⟨t1, -, c1', -⟩ := addr_facts
  have hfacts := handlerAddr_facts txEnv.signers a proof ext fee emptySlice emptySlice s₂ v
    tree config ∅ a0n1 a02 a12 (Ne.symm a04) (Ne.symm a14) (Ne.symm tokenA_ne_signer) a01 a03
    a11 a13 (Ne.symm t1) (Ne.symm c1') rfl
  have hdec := decode_toInputs (signers := txEnv.signers) contracts proof a ext fee emptySlice
    emptySlice ex_alpha_decodes rfl ex_zeros_decodes
  have hk0 : proof.input_nullifiers.val[0]! = n0 := rfl
  have hk1 : proof.input_nullifiers.val[1]! = n1 := rfl
  have he : (toInputs ⟨⟨txEnv.signers⟩, a, ⟨proof, ext, fee, emptySlice, emptySlice⟩⟩).extAmt =
      amt := hext
  have hf : (toInputs ⟨⟨txEnv.signers⟩, a, ⟨proof, ext, fee, emptySlice,
      emptySlice⟩⟩).f = fee.val := rfl
  have hpool : (handlerWorld a s₂ v tree config ∅ (handlerAddr a)).state.pool =
      toPubkey tokenA := rfl
  have hnr : (handlerWorld a s₂ v tree config ∅ (handlerAddr a)).nullifierRent = 0 := rfl
  have hA : (toInputs ⟨⟨txEnv.signers⟩, a, ⟨proof, ext, fee, emptySlice,
      emptySlice⟩⟩).A = toPubkey rec := rfl
  have hs : (toInputs ⟨⟨txEnv.signers⟩, a, ⟨proof, ext, fee, emptySlice,
      emptySlice⟩⟩).s = toPubkey (pk 1#u8) := rfl
  have hto : (toInputs ⟨⟨txEnv.signers⟩, a, ⟨proof, ext, fee, emptySlice,
      emptySlice⟩⟩).t = toPubkey feeRec := rfl
  have hpb : (handlerWorld a s₂ v tree config ∅ (handlerAddr a)).balances (toPubkey tokenA) =
      n := by
    show (s₂ (fromPubkey (toPubkey tokenA))).lamports.val = n
    rw [fromPubkey_toPubkey, hpoolB]
  have hfp : toPubkey feeRec ≠ toPubkey tokenA := fun e => f2 (toPubkey_inj e)
  have hsp : toPubkey (pk 1#u8) ≠ toPubkey tokenA :=
    fun e => tokenA_ne_signer (toPubkey_inj e).symm
  have hsf : toPubkey (pk 1#u8) ≠ toPubkey feeRec := fun e => f4 (toPubkey_inj e).symm
  have hamt0 : 0 < amt := by omega
  refine @Spec.transactPreconditions.mk _ (syscallGroups contracts)
    (inferInstanceAs (AddCommGroup Unit)) (inferInstanceAs (Module Spec.F Unit))
    (inferInstanceAs (CommGroup Unit)) (syscallPairing contracts) (programDeployment contracts) _ _
    ?_ ?_ ?_ ?_ ⟨_, hdec, rfl⟩ ?_ ?_ hfacts.1 ?_ ?_ ?_ ?_ hfacts.2 ?_ ?_ ?_ ?_ ?_ ?_
    (by unfold Spec.mintIsSol; rfl)
  · show Spec.rootBytesKnown (toTree tree) (toBytes root.val)
    rw [rootBytesKnown_iff]
    exact ⟨hcan.root, hroot, hr0⟩
  · exact extBound _ n0 n1 rec feeRec root pubAmt c0 c1 ext _
  · unfold Spec.feeSufficient; rw [he, hf]; simp [handlerWorld, toConfig, hdr, hamt0]
  · unfold Spec.pubAmtConsistent; rw [he, hf]
    refine ⟨fun _ => by omega, ?_⟩
    show toF pubAmt = _; rw [hpa, Nat.cast_sub hamt.le]; push_cast; ring
  · simp [Spec.nullifiersFresh, Spec.State.spent, handlerWorld]
  · show toF _ ≠ toF _
    rw [hk0, hk1]; exact hne
  · intro _; rw [he]; show (amt : ℤ) ≤ (tree.max_deposit_amount.val : ℤ)
    exact_mod_cast hTm
  · unfold Spec.poolSolvent; rw [he, hf]
    refine ⟨fun h => by omega, fun _ => ?_⟩
    have hpb' : (handlerWorld a s₂ v tree config ∅ (handlerAddr a)).poolBalance = n := hpb
    rw [hpb']
    show (n : ℤ) + amt ≥ fee.val + (v.val : ℤ)
    rw [show v.val = 42 from rent_pool]
    omega
  · unfold Spec.signerSolvent; rw [he]
    simp only [Spec.World.nullifierTopUp, show (handlerWorld a s₂ v tree config ∅
      (handlerAddr a)).nullifierRent = 0 from rfl, Nat.zero_sub]
    show (s₂ (fromPubkey (toPubkey a.signer))).lamports.val ≥ 0 + 0 + _
    rw [fromPubkey_toPubkey]; show (s₂ (pk 1#u8)).lamports.val ≥ _
    simp only [Nat.cast_pos, hamt0, if_true, Int.natAbs_natCast]; omega
  · exact List.mem_map_of_mem (f := toPubkey) (List.mem_singleton.mpr rfl)
  · show tree.next_index.val ≤ 2 ^ 26 - 2; exact hTn
  · unfold Spec.amountsInRange; rw [he, hf]; omega
  · simp [Spec.encOutsFit, toInputs, emptySlice, toBytes]
  · exact ⟨fun h => by rw [he] at h; omega, fun _ e => f2 (toPubkey_inj e)⟩
  · intro i
    show Spec.canonicalEncoding (toBytes ((publicInputs _)[i.val]!).val) _
    rw [canonicalEncoding_iff]
    fin_cases i
    · exact ⟨hcan.root, rfl⟩
    · exact ⟨hcan.pubAmt, rfl⟩
    · exact ⟨canonical_extHashOf rec feeRec ext _, rfl⟩
    · exact ⟨hcan.n0, rfl⟩
    · exact ⟨hcan.n1, rfl⟩
    · exact ⟨hcan.c0, rfl⟩
    · exact ⟨hcan.c1, rfl⟩
  · refine ⟨fun k hk => ?_, fun _ => ?_⟩
    · -- the pool and the fee recipient are credited
      rw [balanceDelta_noRent _ _ hnr] at hk ⊢
      rw [he, hf, hpool, hA, hs, hto] at hk ⊢
      by_cases hkp : k = toPubkey tokenA
      · subst hkp
        rw [hpb]
        simp only [Ne.symm hfp, Ne.symm hsp, false_and, if_false, if_true]
        split_ifs <;> push_cast <;> omega
      by_cases hkf : k = toPubkey feeRec
      · subst hkf
        have hb : (handlerWorld a s₂ v tree config ∅ (handlerAddr a)).balances
            (toPubkey feeRec) = fb := by
          show (s₂ (fromPubkey (toPubkey feeRec))).lamports.val = fb
          rw [fromPubkey_toPubkey, hfeeB]
        rw [hb]
        simp only [hfp, Ne.symm hsf, false_and, if_false, if_true]
        split_ifs <;> push_cast <;> omega
      · exfalso
        simp only [hkp, hkf, if_false] at hk
        split_ifs at hk <;> omega
    · show ((handlerWorld a s₂ v tree config ∅ (handlerAddr a)).balances (toPubkey tokenA) :
        ℤ) + _ < _
      rw [he, hpb]; push_cast; omega

/-- **A deposit is accepted by `step`**: a deposit of `amt` lamports by `pk 1` with a fee
    `fee < amt` to `feeRec`, with input nullifiers `n0`, `n1` and output commitments `c0`, `c1`,
    from a state where the program holds the tree (which has room and the root `root`), the pool
    (`pl ≥ 42` lamports) and the config, the signer holds `sb` lamports, the fee recipient `fb`,
    the first nullifier address `l0` (any amount: it may have been paid into from outside, even
    the whole rent of 10 or more), and the other nullifier accounts are untouched. Afterwards the
    pool holds `pl + amt - fee`, the signer `sb - (10 - l0) - 10 - amt` (what the two nullifier
    addresses miss of their rent, and the deposit), the fee recipient `fb + fee`, the first new
    nullifier account `l0 + (10 - l0)` lamports, the tree is `tree'` (the two commitments
    appended), and every account but these and the two new nullifier accounts is unchanged. -/
theorem deposit_step {root pubAmt n0 n1 c0 c1 : Std.Array U8 32#usize} {rec feeRec : Pubkey}
    (haddr : StepAddrs (txAccounts n0 n1 rec feeRec)) (hcan : StepCanonical root pubAmt n0 n1 c0 c1)
    (hne : toF n0 ≠ toF n1) {ext : I64} {fee : U64} {amt : ℕ} (hext : ext.val = amt)
    (hamt : fee.val < amt) (hamt' : amt < 2 ^ 63)
    (hpa : toF pubAmt = ((amt - fee.val : ℕ) : Spec.F)) (s : State)
    (tree : merkle_tree.MerkleTreeAccount) (token : admin.TreeTokenAccount)
    (config : admin.GlobalConfig) (lt lc pl pl' sb sb' l0 fb fb' : U64)
    (hpl : pl.val + amt < 2 ^ 64) (hpl42 : 42 ≤ pl.val) (hpl' : pl'.val = pl.val + amt - fee.val)
    (hsb : (10 - l0.val) + 10 + amt ≤ sb.val)
    (hsb' : sb'.val = sb.val - (10 - l0.val) - 10 - amt)
    (hfb : fb.val + fee.val < 2 ^ 64) (hfb' : fb'.val = fb.val + fee.val)
    (hT : s treeA = ⟨lt, deployment.programId, .treeAccount tree⟩)
    (hK : s tokenA = ⟨pl, deployment.programId, .treeToken token⟩)
    (hC : s configA = ⟨lc, deployment.programId, .globalConfig config⟩)
    (hP : s (pk 1#u8) = ⟨sb, systemProgram, .empty⟩)
    (hFR : s feeRec = ⟨fb, systemProgram, .empty⟩)
    (h0 : s (txAccounts n0 n1 rec feeRec).nullifier0 = ⟨l0, systemProgram, .empty⟩)
    (h1 : s (txAccounts n0 n1 rec feeRec).nullifier1 = Account.default)
    (h2 : s (txAccounts n0 n1 rec feeRec).nullifier2 = Account.default)
    (h3 : s (txAccounts n0 n1 rec feeRec).nullifier3 = Account.default)
    (hshape : TreeShape tree) (hroots : ∀ j : Fin 100, Canonical tree.root_history.val[j.val]!)
    (hsubs : ∀ j : Fin 26, Canonical tree.subtrees.val[j.val]!)
    (hroot : toF root ∈ Set.range (toTree tree).history) (hr0 : toF root ≠ 0)
    (hTn : tree.next_index.val ≤ 2 ^ 26 - 2) (hTb : tree.bump = 255#u8)
    (hTm : amt ≤ tree.max_deposit_amount.val) (hkb : token.bump = 255#u8)
    (hcb : config.bump = 255#u8) (hdr : config.deposit_fee_rate.val = 0)
    (hwr : config.withdrawal_fee_rate.val ≤ 10000) (hmr : config.fee_error_margin.val ≤ 10000) :
    ∃ s' events tree', step deployment s txEnv (.transact (txAccounts n0 n1 rec feeRec)
        (txProof root pubAmt (extHashOf rec feeRec ext fee) n0 n1 c0 c1) ext fee emptySlice
        emptySlice) = .ok (s', events) ∧
      s' treeA = ⟨lt, deployment.programId, .treeAccount tree'⟩ ∧
      s' tokenA = ⟨pl', deployment.programId, .treeToken token⟩ ∧
      s' (pk 1#u8) = ⟨sb', systemProgram, .empty⟩ ∧
      s' feeRec = ⟨fb', systemProgram, .empty⟩ ∧
      ((s' (txAccounts n0 n1 rec feeRec).nullifier0).lamports.val = l0.val + (10 - l0.val) ∧
        (s' (txAccounts n0 n1 rec feeRec).nullifier0).owner = deployment.programId ∧
        (s' (txAccounts n0 n1 rec feeRec).nullifier0).data = .nullifier 0#u8) ∧
      (∀ k, k ≠ treeA → k ≠ tokenA → k ≠ pk 1#u8 → k ≠ (txAccounts n0 n1 rec feeRec).nullifier0 →
        k ≠ (txAccounts n0 n1 rec feeRec).nullifier1 → k ≠ feeRec → s' k = s k) ∧
      (∃ p1 p2 t1, merkle_tree.append exHasher c0 tree = ok (.Ok p1, t1) ∧
        merkle_tree.append exHasher c1 t1 = ok (.Ok p2, tree')) := by
  set a := txAccounts n0 n1 rec feeRec with ha
  set proof := txProof root pubAmt (extHashOf rec feeRec ext fee) n0 n1 c0 c1 with hproof
  have haddr' := haddr
  obtain ⟨⟨a01, a02, a03, a04⟩, ⟨a11, a12, a13, a14⟩, a0n1, -, ⟨f1, f2, f3, f4, f5, f6⟩, -⟩ :=
    haddr'
  replace f1 : feeRec ≠ treeA := f1
  replace f2 : feeRec ≠ tokenA := f2
  replace f4 : feeRec ≠ pk 1#u8 := f4
  obtain ⟨g1, -, g3, g4, g5, g6, -⟩ := addr_facts
  have hTP := tokenA_ne_signer
  have hPs : s a.signer = ⟨sb, systemProgram, .empty⟩ := hP
  have hl0' : (s a.nullifier0).lamports.val = l0.val := by rw [h0]
  -- the two nullifier inits, paid by the signer: the first address may already hold `l0`
  obtain ⟨sA, hA, oA, dA, lA, nA, ndA, nlA, kA, mA⟩ := init_step_funded
    (pid := deployment.programId) (space := nullifierAccountSpace) (data := .nullifier 0#u8) (s := s)
    (payer := a.signer) (key := a.nullifier0) (by rw [hPs]) (by rw [hPs]; rfl)
    (by rw [hPs, hl0', rent_nullifier]; show 10 - l0.val ≤ sb.val; omega) (Ne.symm a04)
  have z1 : (sA a.nullifier1).lamports.val = 0 := by
    rw [kA a.nullifier1 a14 (Ne.symm a0n1), h1]; rfl
  have lA' : (sA a.signer).lamports.val = sb.val - (10 - l0.val) := by
    rw [lA, hPs, hl0', rent_nullifier]
  obtain ⟨sB, hB, oB, dB, lB, -, -, -, kB, mB⟩ := init_step (pid := deployment.programId)
    (space := nullifierAccountSpace) (data := .nullifier 0#u8) (s := sA) (payer := a.signer)
    (key := a.nullifier1) z1 (by rw [oA, hPs]) (by rw [dA, hPs]; rfl)
    (by rw [lA', rent_nullifier]; omega) (Ne.symm a14)
  have lB' : (sB a.signer).lamports.val = sb.val - (10 - l0.val) - 10 := by
    rw [lB, lA', rent_nullifier]
  have hsB : ∀ k, k ≠ pk 1#u8 → k ≠ a.nullifier0 → k ≠ a.nullifier1 → sB k = s k :=
    fun k e1 e2 e3 => (kB k e1 e3).trans (kA k e1 e2)
  have hpoolB : (sB tokenA).lamports.val = pl.val := by
    rw [hsB tokenA hTP (Ne.symm a02) (Ne.symm a12), hK]
  have hfeeB : (sB feeRec).lamports.val = fb.val := by rw [hsB feeRec f4 f5 f6, hFR]
  -- the handler
  obtain ⟨ap, env', tree', hh⟩ := handler_ok_exists deployment contracts exLaws exHashesAgree
    exPoseidonSucceeds exSha256Succeeds exSyscalls exKey a sB (rent treeTokenAccountSpace) tree
    config ∅ (handlerAddr a) proof ext fee emptySlice emptySlice hshape hroots hsubs (by omega)
    (by omega) (by omega) ⟨by rw [oB, oA, hPs], by rw [dB, dA, hPs]; rfl⟩ exFit
    (by rw [hext]; omega) alpha_ne_zeros
    (depositPre haddr hcan hne hext hamt hamt' hpa sB tree config hroot hr0 hTn hTm hdr hpl hpl42
      (by show amt ≤ (sB a.signer).lamports.val; rw [lB']; omega) hpoolB hfb hfeeB)
  -- lamports are conserved
  have hok := handler_ok exCrypto exCrypto.sha256 _ _ _ _ _ _ _ _ _ _ _ _ _ hh
  obtain ⟨v', -, hdep, -, -⟩ := hok.rent
  have hpos : ext.val > 0 := by rw [hext]; omega
  have hab : ext.val.natAbs = amt := by rw [hext]; rfl
  have he : (fun k => (env'.balances k).val) = payN (moveN (fun k => (sB k).lamports.val)
      a.signer a.treeTokenAccount ext.val.natAbs) a.treeTokenAccount
      a.feeRecipientAccount fee.val := (hdep hpos).2.2.2.2
  set K := [a.treeAccount, a.nullifier0, a.nullifier1, a.nullifier2, a.nullifier3,
    a.treeTokenAccount, a.globalConfig, a.recipient, a.feeRecipientAccount, a.signer,
    a.systemProgram] with hK'
  have hafter : fee.val ≤ moveN (fun k => (sB k).lamports.val) a.signer a.treeTokenAccount
      ext.val.natAbs a.treeTokenAccount := by
    show fee.val ≤ moveN (fun k => (sB k).lamports.val) (pk 1#u8) tokenA ext.val.natAbs tokenA
    simp only [moveN, Function.update_self, Function.update_of_ne hTP, hpoolB]
    omega
  have hTL : TL K (fun k => (env'.balances k).val) = TL K (fun k => (s k).lamports.val) := by
    rw [he, TL_payN (by simp [hK']) (by simp [hK']) _ hafter,
      if_neg (show a.feeRecipientAccount ≠ a.treeTokenAccount from f2), add_zero,
      TL_moveN (by simp [hK']) (by simp [hK']) _
        (by show _ ≤ (sB a.signer).lamports.val; rw [lB', hab]; omega),
      mB, TL_moveN (by simp [hK']) (by simp [hK']) _
        (by show (rent nullifierAccountSpace).val ≤ (sA a.signer).lamports.val
            rw [lA', rent_nullifier]; omega),
      mA, TL_moveN (by simp [hK']) (by simp [hK']) _
        (by show (rent nullifierAccountSpace).val - (s a.nullifier0).lamports.val ≤
              (s a.signer).lamports.val
            rw [hPs, hl0', rent_nullifier]; show _ ≤ sb.val; omega)]
  -- the account checks
  have hv : TransactAccountsValid deployment.toAddresses s txEnv.toTxContext a
      proof.input_nullifiers.val[0]! proof.input_nullifiers.val[1]! tree token config := by
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨⟨?_, ?_⟩, ?_⟩,
      ⟨⟨?_, ?_⟩, ?_⟩, by simp [ha, txAccounts, txEnv], rfl⟩
    · show (s treeA).owner = _; rw [hT]
    · show (s treeA).data = _; rw [hT]
    · rw [hTb]; rfl
    · show Initializable s a.nullifier0; unfold Initializable; rw [h0]; exact ⟨rfl, rfl⟩
    · show Initializable s a.nullifier1; unfold Initializable; rw [h1]; exact ⟨rfl, rfl⟩
    · show IsSystemAccount s a.nullifier2; unfold IsSystemAccount; rw [h2]; rfl
    · show IsSystemAccount s a.nullifier3; unfold IsSystemAccount; rw [h3]; rfl
    · show (s tokenA).owner = _; rw [hK]
    · show (s tokenA).data = _; rw [hK]
    · rw [hkb]; rfl
    · show (s configA).owner = _; rw [hC]
    · show (s configA).data = _; rw [hC]
    · rw [hcb]; rfl
  obtain ⟨events, hex⟩ := execTransact_ok_of (by show (s treeA).data = _; rw [hT])
    (by show (s tokenA).data = _; rw [hK]) (by show (s configA).data = _; rw [hC]) hv rfl
    (by rw [hA, Option.bind_some, hB]) hh hTL
  rw [show a.treeAccount = treeA from rfl] at hex
  -- the state after the deposit, account by account
  have hEB : ∀ k, (env'.balances k).val = payN (moveN (fun k => (sB k).lamports.val) (pk 1#u8)
      tokenA amt) tokenA feeRec fee.val k := by
    intro k
    have := congrFun he k
    rw [hab] at this
    exact this
  have hEo : ∀ k, k ≠ tokenA → k ≠ pk 1#u8 → k ≠ feeRec →
      (env'.balances k).val = (sB k).lamports.val := fun k e1 e2 e3 => by
    rw [hEB]; simp only [payN, moveN, Function.update_of_ne e1, Function.update_of_ne e2,
      Function.update_of_ne e3]
  refine ⟨_, events, tree', hex, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_, hok.appends⟩
  · simp only [State.set_same, State.withBalances]
    rw [hsB treeA g1 (Ne.symm a01) (Ne.symm a11), hT]
    refine acct_eq _ _ _ _ ?_ rfl rfl
    rw [hEo treeA g4 g1 (Ne.symm f1), hsB treeA g1 (Ne.symm a01) (Ne.symm a11), hT]
  · rw [State.set_other _ _ (Ne.symm g4)]
    simp only [State.withBalances]
    rw [hsB tokenA hTP (Ne.symm a02) (Ne.symm a12), hK]
    refine acct_eq _ _ _ _ ?_ rfl rfl
    rw [hEB]
    simp only [payN, moveN, Function.update_of_ne (Ne.symm f2), Function.update_self,
      Function.update_of_ne hTP, hpoolB]
    omega
  · rw [State.set_other _ _ (Ne.symm g1)]
    simp only [State.withBalances]
    refine acct_eq _ _ _ _ ?_ (by show (sB a.signer).owner = _; rw [oB, oA, hPs])
      (by show (sB a.signer).data = _; rw [dB, dA, hPs])
    rw [hEB]
    simp only [payN, moveN, Function.update_of_ne (Ne.symm f4), Function.update_of_ne (Ne.symm hTP),
      Function.update_self]
    show (sB a.signer).lamports.val - amt = sb'.val
    rw [lB', hsb']
  · rw [State.set_other _ _ f1]
    simp only [State.withBalances]
    rw [hsB feeRec f4 f5 f6, hFR]
    refine acct_eq _ _ _ _ ?_ rfl rfl
    rw [hEB]
    simp only [payN, Function.update_self]
    rw [moveN_other _ _ f4 f2, hfeeB, hfb']
  · rw [State.set_other _ _ a01]
    show (env'.balances a.nullifier0).val = _
    rw [hEo a.nullifier0 a02 a04 (Ne.symm f5), kB a.nullifier0 a04 a0n1, nlA, hl0',
      rent_nullifier]
  · rw [State.set_other _ _ a01]
    show (sB a.nullifier0).owner = _
    rw [kB a.nullifier0 a04 a0n1, nA]
  · rw [State.set_other _ _ a01]
    show (sB a.nullifier0).data = _
    rw [kB a.nullifier0 a04 a0n1, ndA]
  · intro k e1 e2 e4 e5 e6 e7
    rw [State.set_other _ _ e1]
    simp only [State.withBalances]
    rw [hsB k e4 e5 e6]
    refine acct_eq _ _ _ _ ?_ rfl rfl
    rw [hEo k e2 e4 e7, hsB k e4 e5 e6]

/-! ## A withdrawal -/

/-- The fee check, on the code's config: the fee is at least the withdrawal fee rate of the
    payout, minus the fee error margin. -/
def WithdrawalFeeOk (config : admin.GlobalConfig) (payout fee : ℕ) : Prop :=
  payout * config.withdrawal_fee_rate.val / 10000 * (10000 - config.fee_error_margin.val) / 10000
    ≤ fee

/-- The withdrawal's spec preconditions, from the handler's view after the two nullifier `init`s:
    it pays out `|ext|` and the fee, `t` in all, from a pool holding `pl` lamports, at least `t`
    above its rent; the recipient and the fee recipient hold nothing. -/
theorem withdrawalPre {root pubAmt n0 n1 c0 c1 : Std.Array U8 32#usize} {rec feeRec : Pubkey}
    (haddr : StepAddrs (txAccounts n0 n1 rec feeRec)) (hcan : StepCanonical root pubAmt n0 n1 c0 c1)
    (hne : toF n0 ≠ toF n1) {ext : I64} {fee : U64} {t : ℕ} (hneg : ext.val < 0)
    (ht : ext.val.natAbs + fee.val = t) (ht' : t < 2 ^ 63) (hpa : toF pubAmt = -(t : Spec.F))
    (sB : State) (tree : merkle_tree.MerkleTreeAccount) (config : admin.GlobalConfig)
    (hroot : toF root ∈ Set.range (toTree tree).history) (hr0 : toF root ≠ 0)
    (hTn : tree.next_index.val ≤ 2 ^ 26 - 2)
    (hfee : WithdrawalFeeOk config ext.val.natAbs fee.val)
    {pl : ℕ} (hpl : t + 42 ≤ pl) (hpoolB : (sB tokenA).lamports.val = pl)
    (hrecB : (sB rec).lamports.val = 0) (hfeeB : (sB feeRec).lamports.val = 0) :
    HandlerPre Unit Unit Unit txEnv.signers exCrypto contracts (txAccounts n0 n1 rec feeRec) sB
      (rent treeTokenAccountSpace) tree config ∅ (handlerAddr (txAccounts n0 n1 rec feeRec))
      (txProof root pubAmt (extHashOf rec feeRec ext fee) n0 n1 c0 c1) ext fee emptySlice
      emptySlice := by
  unfold HandlerPre
  set a := txAccounts n0 n1 rec feeRec with ha
  set proof := txProof root pubAmt (extHashOf rec feeRec ext fee) n0 n1 c0 c1 with hproof
  set v := rent treeTokenAccountSpace with hv
  obtain ⟨⟨w0t, w0P, w0c, w01⟩, ⟨w1t, w1P, w1c, w11⟩, w0n1, ⟨-, h3P, -⟩, ⟨-, h4P, -⟩, hrf⟩ :=
    haddr
  obtain ⟨tP, -, cP, -⟩ := addr_facts
  have hfacts := handlerAddr_facts txEnv.signers a proof ext fee emptySlice emptySlice sB v tree
    config ∅ w0n1 w0P w1P (Ne.symm w01) (Ne.symm w11) (Ne.symm tokenA_ne_signer) w0t w0c w1t w1c
    (Ne.symm tP) (Ne.symm cP) rfl
  have hdec := decode_toInputs (signers := txEnv.signers) contracts proof a ext fee emptySlice
    emptySlice ex_alpha_decodes rfl ex_zeros_decodes
  have hk0 : proof.input_nullifiers.val[0]! = n0 := rfl
  have hk1 : proof.input_nullifiers.val[1]! = n1 := rfl
  have he : (toInputs ⟨⟨txEnv.signers⟩, a, ⟨proof, ext, fee, emptySlice,
      emptySlice⟩⟩).extAmt = ext.val := rfl
  have hf : (toInputs ⟨⟨txEnv.signers⟩, a, ⟨proof, ext, fee, emptySlice,
      emptySlice⟩⟩).f = fee.val := rfl
  have hpool : (handlerWorld a sB v tree config ∅ (handlerAddr a)).state.pool =
      toPubkey tokenA := rfl
  have hnr : (handlerWorld a sB v tree config ∅ (handlerAddr a)).nullifierRent = 0 := rfl
  have hA : (toInputs ⟨⟨txEnv.signers⟩, a, ⟨proof, ext, fee, emptySlice,
      emptySlice⟩⟩).A = toPubkey rec := rfl
  have hs : (toInputs ⟨⟨txEnv.signers⟩, a, ⟨proof, ext, fee, emptySlice,
      emptySlice⟩⟩).s = toPubkey (pk 1#u8) := rfl
  have hto : (toInputs ⟨⟨txEnv.signers⟩, a, ⟨proof, ext, fee, emptySlice,
      emptySlice⟩⟩).t = toPubkey feeRec := rfl
  have hpb : (handlerWorld a sB v tree config ∅ (handlerAddr a)).balances (toPubkey tokenA) =
      pl := by
    show (sB (fromPubkey (toPubkey tokenA))).lamports.val = pl
    rw [fromPubkey_toPubkey, hpoolB]
  have h3p : toPubkey rec ≠ toPubkey tokenA := fun e => h3P (toPubkey_inj e)
  have h4p : toPubkey feeRec ≠ toPubkey tokenA := fun e => h4P (toPubkey_inj e)
  have hrf' : toPubkey rec ≠ toPubkey feeRec := fun e => hrf (toPubkey_inj e)
  refine @Spec.transactPreconditions.mk _ (syscallGroups contracts)
    (inferInstanceAs (AddCommGroup Unit)) (inferInstanceAs (Module Spec.F Unit))
    (inferInstanceAs (CommGroup Unit)) (syscallPairing contracts) (programDeployment contracts) _ _
    ?_ ?_ ?_ ?_ ⟨_, hdec, rfl⟩ ?_ ?_ hfacts.1 ?_ ?_ ?_ ?_ hfacts.2 ?_ ?_ ?_ ?_ ?_ ?_
    (by unfold Spec.mintIsSol; rfl)
  · show Spec.rootBytesKnown (toTree tree) (toBytes root.val)
    rw [rootBytesKnown_iff]
    exact ⟨hcan.root, hroot, hr0⟩
  · exact extBound _ n0 n1 rec feeRec root pubAmt c0 c1 ext _
  · unfold Spec.feeSufficient; rw [he, hf]
    simp only [handlerWorld, toConfig, show ¬ (ext.val > 0) by omega, if_false]
    exact hfee
  · unfold Spec.pubAmtConsistent; rw [he, hf]
    refine ⟨fun h => by omega, ?_⟩
    show toF pubAmt = _
    rw [hpa]
    have h1 : (ext.val : ℤ) - fee.val = -(t : ℤ) := by omega
    have h2 : ((ext.val : ℤ) : Spec.F) - (fee.val : Spec.F) =
        (((ext.val : ℤ) - fee.val : ℤ) : Spec.F) := by push_cast; ring
    rw [h2, h1]; push_cast; ring
  · simp [Spec.nullifiersFresh, Spec.State.spent, handlerWorld]
  · show toF _ ≠ toF _
    rw [hk0, hk1]; exact hne
  · intro h; rw [he] at h; omega
  · unfold Spec.poolSolvent; rw [he, hf]
    refine ⟨fun _ => ?_, fun h => by omega⟩
    have hpb' : (handlerWorld a sB v tree config ∅ (handlerAddr a)).poolBalance = pl := hpb
    rw [hpb']
    show (pl : ℤ) ≥ |ext.val| + fee.val + (v.val : ℤ)
    rw [show v.val = 42 from rent_pool, abs_of_neg hneg]
    omega
  · unfold Spec.signerSolvent; rw [he]
    simp [handlerWorld, Spec.World.nullifierTopUp, show ¬ (0 < ext.val) by omega]
  · exact List.mem_map_of_mem (f := toPubkey) (List.mem_singleton.mpr rfl)
  · show tree.next_index.val ≤ 2 ^ 26 - 2; exact hTn
  · unfold Spec.amountsInRange; rw [he, hf]; omega
  · simp [Spec.encOutsFit, toInputs, emptySlice, toBytes]
  · exact ⟨fun _ e => h3P (toPubkey_inj e), fun _ e => h4P (toPubkey_inj e)⟩
  · intro i
    show Spec.canonicalEncoding (toBytes ((publicInputs _)[i.val]!).val) _
    rw [canonicalEncoding_iff]
    fin_cases i
    · exact ⟨hcan.root, rfl⟩
    · exact ⟨hcan.pubAmt, rfl⟩
    · exact ⟨canonical_extHashOf rec feeRec ext _, rfl⟩
    · exact ⟨hcan.n0, rfl⟩
    · exact ⟨hcan.n1, rfl⟩
    · exact ⟨hcan.c0, rfl⟩
    · exact ⟨hcan.c1, rfl⟩
  · refine ⟨fun k hk => ?_, fun h => by rw [he] at h; omega⟩
    -- only the recipient and the fee recipient are credited, and they hold nothing
    rw [balanceDelta_noRent _ _ hnr] at hk ⊢
    rw [he, hf, hpool, hA, hs, hto] at hk ⊢
    by_cases hk3 : k = toPubkey rec
    · subst hk3
      have hb : (handlerWorld a sB v tree config ∅ (handlerAddr a)).balances
          (toPubkey rec) = 0 := by
        show (sB (fromPubkey (toPubkey rec))).lamports.val = 0
        rw [fromPubkey_toPubkey, hrecB]
      rw [hb]
      simp only [h3p, hrf', if_false]
      split_ifs <;> omega
    by_cases hk4 : k = toPubkey feeRec
    · subst hk4
      have hb : (handlerWorld a sB v tree config ∅ (handlerAddr a)).balances
          (toPubkey feeRec) = 0 := by
        show (sB (fromPubkey (toPubkey feeRec))).lamports.val = 0
        rw [fromPubkey_toPubkey, hfeeB]
      rw [hb]
      simp only [h4p, Ne.symm hrf', if_false, if_true]
      split_ifs <;> omega
    · exfalso
      simp only [hk3, hk4, false_and, if_false] at hk
      split_ifs at hk <;> omega

/-- **A withdrawal is accepted by `step`**: a withdrawal by `pk 1` paying `|ext|` to `rec` and
    `fee` to `feeRec`, `t` in all, with input nullifiers `n0`, `n1` and output commitments `c0`,
    `c1`, from a state where the program holds the tree (which has room and the root `root`), the
    pool (`pl ≥ t + 42` lamports) and the config, the fee passes the fee check, the signer holds
    `sb` lamports, and the four nullifier accounts, the recipient and the fee recipient are
    untouched. Afterwards the pool holds `pl - t`, the signer `sb - 20` (two nullifier rents),
    the recipient `|ext|`, the fee recipient `fee`, the tree is `tree'` (the two commitments
    appended), and every account but these and the two new nullifier accounts is unchanged. -/
theorem withdrawal_step {root pubAmt n0 n1 c0 c1 : Std.Array U8 32#usize} {rec feeRec : Pubkey}
    (haddr : StepAddrs (txAccounts n0 n1 rec feeRec)) (hcan : StepCanonical root pubAmt n0 n1 c0 c1)
    (hne : toF n0 ≠ toF n1) {ext : I64} {fee : U64} {t : ℕ} (hneg : ext.val < 0)
    (ht : ext.val.natAbs + fee.val = t) (ht' : t < 2 ^ 63) (hpa : toF pubAmt = -(t : Spec.F))
    (s : State) (tree : merkle_tree.MerkleTreeAccount) (token : admin.TreeTokenAccount)
    (config : admin.GlobalConfig) (lt lc pl pl' sb sb' : U64) (hpl : t + 42 ≤ pl.val)
    (hpl' : pl'.val = pl.val - t) (hsb : 20 ≤ sb.val) (hsb' : sb'.val = sb.val - 20)
    (hT : s treeA = ⟨lt, deployment.programId, .treeAccount tree⟩)
    (hK : s tokenA = ⟨pl, deployment.programId, .treeToken token⟩)
    (hC : s configA = ⟨lc, deployment.programId, .globalConfig config⟩)
    (hP : s (pk 1#u8) = ⟨sb, systemProgram, .empty⟩)
    (h0 : s (txAccounts n0 n1 rec feeRec).nullifier0 = Account.default)
    (h1 : s (txAccounts n0 n1 rec feeRec).nullifier1 = Account.default)
    (h2 : s (txAccounts n0 n1 rec feeRec).nullifier2 = Account.default)
    (h3 : s (txAccounts n0 n1 rec feeRec).nullifier3 = Account.default)
    (hr : s rec = Account.default) (hf : s feeRec = Account.default)
    (hshape : TreeShape tree) (hroots : ∀ j : Fin 100, Canonical tree.root_history.val[j.val]!)
    (hsubs : ∀ j : Fin 26, Canonical tree.subtrees.val[j.val]!)
    (hroot : toF root ∈ Set.range (toTree tree).history) (hr0 : toF root ≠ 0)
    (hTn : tree.next_index.val ≤ 2 ^ 26 - 2) (hTb : tree.bump = 255#u8)
    (hkb : token.bump = 255#u8) (hcb : config.bump = 255#u8)
    (hdr : config.deposit_fee_rate.val ≤ 10000) (hwr : config.withdrawal_fee_rate.val ≤ 10000)
    (hmr : config.fee_error_margin.val ≤ 10000)
    (hfee : WithdrawalFeeOk config ext.val.natAbs fee.val) :
    ∃ s' events tree', step deployment s txEnv (.transact (txAccounts n0 n1 rec feeRec)
        (txProof root pubAmt (extHashOf rec feeRec ext fee) n0 n1 c0 c1) ext fee emptySlice
        emptySlice) = .ok (s', events) ∧
      s' treeA = ⟨lt, deployment.programId, .treeAccount tree'⟩ ∧
      s' tokenA = ⟨pl', deployment.programId, .treeToken token⟩ ∧
      s' (pk 1#u8) = ⟨sb', systemProgram, .empty⟩ ∧
      ((s' rec).lamports.val = ext.val.natAbs ∧ (s' rec).owner = systemProgram ∧
        (s' rec).data = .empty) ∧
      ((s' feeRec).lamports.val = fee.val ∧ (s' feeRec).owner = systemProgram ∧
        (s' feeRec).data = .empty) ∧
      (∀ k, k ≠ treeA → k ≠ tokenA → k ≠ pk 1#u8 → k ≠ (txAccounts n0 n1 rec feeRec).nullifier0 →
        k ≠ (txAccounts n0 n1 rec feeRec).nullifier1 → k ≠ rec → k ≠ feeRec → s' k = s k) ∧
      (∃ p1 p2 t1, merkle_tree.append exHasher c0 tree = ok (.Ok p1, t1) ∧
        merkle_tree.append exHasher c1 t1 = ok (.Ok p2, tree')) := by
  set a := txAccounts n0 n1 rec feeRec with ha
  set proof := txProof root pubAmt (extHashOf rec feeRec ext fee) n0 n1 c0 c1 with hproof
  have haddr' := haddr
  obtain ⟨⟨w01, w02, w03, w04⟩, ⟨w11, w12, w13, w14⟩, w0n1, ⟨r1, r2, r3, r4, r5, r6⟩,
    ⟨f1, f2, f3, f4, f5, f6⟩, hrf⟩ := haddr'
  replace r1 : rec ≠ treeA := r1
  replace r2 : rec ≠ tokenA := r2
  replace r4 : rec ≠ pk 1#u8 := r4
  replace f1 : feeRec ≠ treeA := f1
  replace f2 : feeRec ≠ tokenA := f2
  replace f4 : feeRec ≠ pk 1#u8 := f4
  replace hrf : rec ≠ feeRec := hrf
  obtain ⟨g1, -, g3, g4, g5, g6, -⟩ := addr_facts
  have hTP := tokenA_ne_signer
  have hPs : s a.signer = ⟨sb, systemProgram, .empty⟩ := hP
  -- the two nullifier inits, paid by the signer
  obtain ⟨sA, hA, oA, dA, lA, -, -, -, kA, mA⟩ := init_step (pid := deployment.programId)
    (space := nullifierAccountSpace) (data := .nullifier 0#u8) (s := s) (payer := a.signer)
    (key := a.nullifier0) (by rw [h0]; rfl) (by rw [hPs]) (by rw [hPs]; rfl)
    (by rw [hPs, rent_nullifier]; show 10 ≤ sb.val; omega) (Ne.symm w04)
  have z1 : (sA a.nullifier1).lamports.val = 0 := by
    rw [kA a.nullifier1 w14 (Ne.symm w0n1), h1]; rfl
  have lA' : (sA a.signer).lamports.val = sb.val - 10 := by rw [lA, hPs, rent_nullifier]
  obtain ⟨sB, hB, oB, dB, lB, -, -, -, kB, mB⟩ := init_step (pid := deployment.programId)
    (space := nullifierAccountSpace) (data := .nullifier 0#u8) (s := sA) (payer := a.signer)
    (key := a.nullifier1) z1 (by rw [oA, hPs]) (by rw [dA, hPs]; rfl)
    (by rw [lA', rent_nullifier]; omega) (Ne.symm w14)
  have lB' : (sB a.signer).lamports.val = sb.val - 20 := by rw [lB, lA', rent_nullifier]; omega
  have hsB : ∀ k, k ≠ pk 1#u8 → k ≠ a.nullifier0 → k ≠ a.nullifier1 → sB k = s k :=
    fun k e1 e2 e3 => (kB k e1 e3).trans (kA k e1 e2)
  have hpoolB : (sB tokenA).lamports.val = pl.val := by
    rw [hsB tokenA hTP (Ne.symm w02) (Ne.symm w12), hK]
  have hrecB : sB rec = Account.default := by rw [hsB rec r4 r5 r6, hr]
  have hfeeB : sB feeRec = Account.default := by rw [hsB feeRec f4 f5 f6, hf]
  -- the handler
  obtain ⟨ap, env', tree', hh⟩ := handler_ok_exists deployment contracts exLaws exHashesAgree
    exPoseidonSucceeds exSha256Succeeds exSyscalls exKey a sB (rent treeTokenAccountSpace) tree
    config ∅ (handlerAddr a) proof ext fee emptySlice emptySlice hshape hroots hsubs hdr hwr hmr
    ⟨by rw [oB, oA, hPs], by rw [dB, dA, hPs]; rfl⟩ exFit (by omega) alpha_ne_zeros
    (withdrawalPre haddr hcan hne hneg ht ht' hpa sB tree config hroot hr0 hTn hfee hpl hpoolB
      (by rw [hrecB]; rfl) (by rw [hfeeB]; rfl))
  -- lamports are conserved
  have hok := handler_ok exCrypto exCrypto.sha256 _ _ _ _ _ _ _ _ _ _ _ _ _ hh
  obtain ⟨v', -, -, hwd, -⟩ := hok.rent
  have he : (fun k => (env'.balances k).val) = payN (payN (fun k => (sB k).lamports.val)
      a.treeTokenAccount a.recipient ext.val.natAbs) a.treeTokenAccount a.feeRecipientAccount
      fee.val := (hwd hneg).2
  set K := [a.treeAccount, a.nullifier0, a.nullifier1, a.nullifier2, a.nullifier3,
    a.treeTokenAccount, a.globalConfig, a.recipient, a.feeRecipientAccount, a.signer,
    a.systemProgram] with hK'
  have hTL : TL K (fun k => (env'.balances k).val) = TL K (fun k => (s k).lamports.val) := by
    have hafter : fee.val ≤ payN (fun k => (sB k).lamports.val) a.treeTokenAccount a.recipient
        ext.val.natAbs a.treeTokenAccount := by
      show fee.val ≤ payN (fun k => (sB k).lamports.val) tokenA rec ext.val.natAbs tokenA
      simp only [payN, Function.update_of_ne (Ne.symm r2), Function.update_self, hpoolB]
      omega
    rw [he, TL_payN (by simp [hK']) (by simp [hK']) _ hafter,
      if_neg (show a.feeRecipientAccount ≠ a.treeTokenAccount from f2), add_zero,
      TL_payN (by simp [hK']) (by simp [hK']) _
        (by show ext.val.natAbs ≤ (sB tokenA).lamports.val; rw [hpoolB]; omega),
      if_neg (show a.recipient ≠ a.treeTokenAccount from r2), add_zero,
      mB, TL_moveN (by simp [hK']) (by simp [hK']) _
        (by show (rent nullifierAccountSpace).val ≤ (sA a.signer).lamports.val
            rw [lA', rent_nullifier]; omega),
      mA, TL_moveN (by simp [hK']) (by simp [hK']) _
        (by show (rent nullifierAccountSpace).val ≤ (s a.signer).lamports.val
            rw [hPs, rent_nullifier]; show 10 ≤ sb.val; omega)]
  -- the account checks
  have hv : TransactAccountsValid deployment.toAddresses s txEnv.toTxContext a
      proof.input_nullifiers.val[0]! proof.input_nullifiers.val[1]! tree token config := by
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨⟨?_, ?_⟩, ?_⟩,
      ⟨⟨?_, ?_⟩, ?_⟩, by simp [ha, txAccounts, txEnv], rfl⟩
    · show (s treeA).owner = _; rw [hT]
    · show (s treeA).data = _; rw [hT]
    · rw [hTb]; rfl
    · show Initializable s a.nullifier0; unfold Initializable; rw [h0]; exact ⟨rfl, rfl⟩
    · show Initializable s a.nullifier1; unfold Initializable; rw [h1]; exact ⟨rfl, rfl⟩
    · show IsSystemAccount s a.nullifier2; unfold IsSystemAccount; rw [h2]; rfl
    · show IsSystemAccount s a.nullifier3; unfold IsSystemAccount; rw [h3]; rfl
    · show (s tokenA).owner = _; rw [hK]
    · show (s tokenA).data = _; rw [hK]
    · rw [hkb]; rfl
    · show (s configA).owner = _; rw [hC]
    · show (s configA).data = _; rw [hC]
    · rw [hcb]; rfl
  obtain ⟨events, hex⟩ := execTransact_ok_of (by show (s treeA).data = _; rw [hT])
    (by show (s tokenA).data = _; rw [hK]) (by show (s configA).data = _; rw [hC]) hv rfl
    (by rw [hA, Option.bind_some, hB]) hh hTL
  rw [show a.treeAccount = treeA from rfl] at hex
  -- the state after the withdrawal, account by account
  have hEB : ∀ k, (env'.balances k).val = payN (payN (fun k => (sB k).lamports.val) tokenA rec
      ext.val.natAbs) tokenA feeRec fee.val k := fun k => congrFun he k
  have hEo : ∀ k, k ≠ tokenA → k ≠ rec → k ≠ feeRec →
      (env'.balances k).val = (sB k).lamports.val := fun k e1 e2 e3 => by
    rw [hEB]; simp only [payN, Function.update_of_ne e1, Function.update_of_ne e2,
      Function.update_of_ne e3]
  refine ⟨_, events, tree', hex, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, hok.appends⟩
  · simp only [State.set_same, State.withBalances]
    rw [hsB treeA g1 (Ne.symm w01) (Ne.symm w11), hT]
    refine acct_eq _ _ _ _ ?_ rfl rfl
    rw [hEo treeA g4 (Ne.symm r1) (Ne.symm f1), hsB treeA g1 (Ne.symm w01) (Ne.symm w11), hT]
  · rw [State.set_other _ _ (Ne.symm g4)]
    simp only [State.withBalances]
    rw [hsB tokenA hTP (Ne.symm w02) (Ne.symm w12), hK]
    refine acct_eq _ _ _ _ ?_ rfl rfl
    rw [hEB]
    simp only [payN, Function.update_of_ne (Ne.symm f2), Function.update_of_ne (Ne.symm r2),
      Function.update_self, hpoolB]
    omega
  · rw [State.set_other _ _ (Ne.symm g1)]
    simp only [State.withBalances]
    refine acct_eq _ _ _ _ ?_ (by show (sB a.signer).owner = _; rw [oB, oA, hPs])
      (by show (sB a.signer).data = _; rw [dB, dA, hPs])
    rw [hEo (pk 1#u8) (Ne.symm hTP) (Ne.symm r4) (Ne.symm f4)]
    show (sB a.signer).lamports.val = sb'.val
    rw [lB', hsb']
  · rw [State.set_other _ _ r1]
    show (env'.balances rec).val = _
    rw [hEB]
    simp only [payN, Function.update_of_ne hrf, Function.update_of_ne r2, Function.update_self]
    rw [show (sB rec).lamports.val = 0 by rw [hrecB]; rfl]; simp
  · rw [State.set_other _ _ r1]; show (sB rec).owner = _; rw [hrecB]; rfl
  · rw [State.set_other _ _ r1]; show (sB rec).data = _; rw [hrecB]; rfl
  · rw [State.set_other _ _ f1]
    show (env'.balances feeRec).val = _
    rw [hEB]
    simp only [payN, Function.update_self, Function.update_of_ne (Ne.symm hrf),
      Function.update_of_ne f2]
    rw [show (sB feeRec).lamports.val = 0 by rw [hfeeB]; rfl]; simp
  · rw [State.set_other _ _ f1]; show (sB feeRec).owner = _; rw [hfeeB]; rfl
  · rw [State.set_other _ _ f1]; show (sB feeRec).data = _; rw [hfeeB]; rfl
  · intro k e1 e2 e4 e5 e6 e7 e8
    rw [State.set_other _ _ e1]
    simp only [State.withBalances]
    rw [hsB k e4 e5 e6]
    refine acct_eq _ _ _ _ ?_ rfl rfl
    rw [hEo k e2 e7 e8, hsB k e4 e5 e6]

end Connection.Example
