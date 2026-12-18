import Connection.Proofs.StepComplete
import Connection.Proofs.WitnessRun
open Aeneas Aeneas.Std Result PrivacyCash.Model

/-! # Example transactions for completeness of `transact` (not for review)

The statements are restated in `Connection/Findings.lean` (the counterexamples for L1 and A0).
In the state after `initialize`, the code accepts a deposit of 4 lamports with no fee, and the
spec allows the same deposit with `proof_a` the 64 zero bytes (A0) and an internal transfer (L1).
Completeness itself is shown not vacuous after the example code run
(`Proofs/WitnessRun.lean`). -/

namespace Connection.Example
open zkcash_core
attribute [local instance] poseidon specSha

/-- The deposit's proof: two dummy inputs, the notes of commitments 39 and 41. -/
abbrev depP : transact.Proof :=
  txProof (enc (rootNat [])) (enc 4) (extHashOf (pk 3#u8) (pk 4#u8) 4#i64 0#u64) (enc 136)
    (enc 153) (enc 39) (enc 41)
/-- The A0 example's proof: the deposit's, with `proof_a` the 64 zero bytes. -/
abbrev a0Proof : transact.Proof := { depP with proof_a := zeros64 }
/-- The L1 example's proof: the deposit's, with public amount 0. -/
abbrev l1Proof : transact.Proof :=
  txProof (enc (rootNat [])) zeros32 (extHashOf (pk 3#u8) (pk 4#u8) 0#i64 0#u64) (enc 136) (enc 153)
    (enc 39) (enc 41)

/-- The example deposit as sent: 4 lamports, no fee. -/
abbrev depTx : TransactTx := ⟨txEnv.toTxContext, dep1A, ⟨depP, 4#i64, 0#u64, emptySlice, emptySlice⟩⟩
/-- The A0 example as sent: the deposit with `a0Proof`. -/
abbrev a0Tx : TransactTx := ⟨txEnv.toTxContext, dep1A, ⟨a0Proof, 4#i64, 0#u64, emptySlice, emptySlice⟩⟩
/-- The L1 example as sent: an internal transfer (amount 0, fee 0) with `l1Proof`. -/
abbrev l1Tx : TransactTx := ⟨txEnv.toTxContext, dep1A, ⟨l1Proof, 0#i64, 0#u64, emptySlice, emptySlice⟩⟩

/-- The findings' transactions list the right accounts. -/
theorem a0_listed : AccountsListed deployment dep1A a0Proof := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem l1_listed : AccountsListed deployment dep1A l1Proof := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A transfer with no fee credits an account at most the two nullifier top-ups. -/
theorem balanceDelta_le_topUps (I : Spec.TxInputs) (w : Spec.World) (k : Spec.Pubkey)
    (he : I.extAmt = 0) (hf : I.f = 0) :
    Spec.balanceDelta I w k ≤ (w.nullifierTopUp I 0 + w.nullifierTopUp I 1 : ℕ) := by
  unfold Spec.balanceDelta; rw [he, hf]; split_ifs <;> push_cast <;> omega

/-- A transaction's nullifier bytes are its proof's input nullifiers. -/
theorem nullifierBytes_toInputs (tx : TransactTx) :
    (toInputs tx).nullifierBytes 0 = toBytes (tx.args.proof.input_nullifiers.val[0]!).val ∧
    (toInputs tx).nullifierBytes 1 = toBytes (tx.args.proof.input_nullifiers.val[1]!).val :=
  ⟨rfl, rfl⟩

/-- In the state after `initialize`, the hypotheses of completeness hold, and the spec allows the
    example deposit with `proof_a` the 64 zero bytes, and an internal transfer. -/
theorem ex_complete_examples :
    ∃ s₁ : State,
      Run deployment exS0 [.program adminEnv (.initialize exInitA) []] s₁ ∧ Initialized deployment s₁ ∧
      PdasOnlyByProgram deployment s₁ ∧ SignerIsPlain s₁ dep1A ∧
      SpecAllows (d := deployment) contracts rent s₁ a0Tx ∧
      SpecAllows (d := deployment) contracts rent s₁ l1Tx := by
  withSyscallSpec contracts
  obtain ⟨s₁, tree, token, config, hinit, hT, hK, hC, hP, hO, hshape, hroots, hsubs, -, hTn,
    hTb, hTm, hkb, hcb, hdr, hwr, hmr⟩ := ex_init_ok
  have hpid : deployment.programId ≠ systemProgram := by unfold deployment; decide +kernel
  obtain ⟨g1, g2, g3, -, -, -, -, a1, a2, a3, a4⟩ := addr_facts
  have hinitStep : step deployment exS0 adminEnv (.initialize exInitA) = .ok (s₁, []) := by
    show (do let s' ← execInitialize deployment exS0 adminEnv exInitA; pure (s', [])) = _
    rw [hinit]; rfl
  have hrun : Run deployment exS0 [.program adminEnv (.initialize exInitA) []] s₁ :=
    .program hinitStep adminTx_rentPositive (.nil _)
  have hi₁ : Initialized deployment s₁ :=
    ⟨⟨tree, by unfold HoldsTree; rw [show deployment.treeAddress = treeA from rfl, hT]; exact ⟨rfl, rfl⟩⟩,
     ⟨token, by unfold HoldsTreeToken; rw [show deployment.poolAddress = tokenA from rfl, hK]; exact ⟨rfl, rfl⟩⟩,
     ⟨config, by unfold HoldsGlobalConfig; rw [show deployment.configAddress = configA from rfl, hC]; exact ⟨rfl, rfl⟩⟩⟩
  have wf₁ := wf_reachable exGenesis hrun hpid exHashesAgree
  have hP₁ : s₁ (pk 1#u8) = ⟨10000#u64, systemProgram, .empty⟩ := by
    rw [hO _ (Ne.symm g1) (Ne.symm g2) (Ne.symm g3) a4]; unfold exS0; rw [if_pos (Or.inl rfl)]
  have hO₁ : ∀ k ∉ touched₃, s₁ k = Account.default := by
    intro k hk
    simp only [touched₃, List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
    obtain ⟨e1, e2, e3, e4, e5⟩ := hk
    rw [hO k e1 e2 e3 e4, exS0_default e5 e4]
  obtain ⟨fr₄, fr₅, -⟩ := run_addrs
  have fr : ∀ k ∈ [dep1A.nullifier1, dep1A.nullifier2, dep1A.nullifier3, pk 4#u8], k ∉ touched₃ :=
    fun k hk h => fr₅ k hk (List.mem_cons_of_mem _ h)
  -- the deposit is accepted
  obtain ⟨s₂, e₂, -, h2, -⟩ :=
    deposit_step (root := enc (rootNat [])) (pubAmt := enc 4) (c0 := enc 39) (c1 := enc 41)
      addrs_dep1
      ⟨canonical_enc (rootNat_lt (by simp)), canonical_encS (by decide),
        canonical_encS (by decide), canonical_encS (by decide), canonical_encS (by decide),
        canonical_encS (by decide)⟩
      (toF_encS_ne (by decide) (by decide) (by decide)) (ext := 4#i64) (fee := 0#u64) (amt := 4)
      (by simp) (by simp) (by decide) (by rw [toF_encS (by decide)]; norm_num) s₁ tree token config
      4137#u64 49#u64 42#u64 46#u64 10000#u64 9976#u64 0#u64 0#u64 0#u64 (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) hT hK hC hP₁
      (hO₁ _ (fr _ (by simp))) (hO₁ _ fr₄) (hO₁ _ (fr _ (by simp))) (hO₁ _ (fr _ (by simp)))
      (hO₁ _ (fr _ (by simp)))
      hshape hroots hsubs
      (by rw [toF_enc (rootNat_lt (by simp)), ex_init_toTree hinit hT]
          exact rootNat_known [] (by simp))
      (by rw [toF_enc (rootNat_lt (by simp))]; exact rootNat_ne_zero (by simp))
      (by rw [hTn]; decide) hTb (by rw [hTm]; simp [admin.DEFAULT_MAX_DEPOSIT_AMOUNT]) hkb hcb hdr
      (by omega) (by omega)
  have pre₀ :=
    (transact_sound_pf ⟨_, _, exGenesis, hrun⟩ hpid (.program h2 exTx_rentPositive (.nil _))
      contracts exLaws exHashesAgree (txAssumptions_of (by decide +kernel))
      (newAddresses_of addrs_dep1) rfl).1
  refine ⟨s₁, hrun, hi₁, ?_, ?_, ?_, ?_⟩
  · exact fun _ => ex_init_programOrPlain hinitStep _
  · show (s₁ (pk 1#u8)).owner = systemProgram ∧ (s₁ (pk 1#u8)).data.isEmpty
    rw [hP₁]; exact ⟨rfl, rfl⟩
  · -- A0: only the proof check differs from the deposit
    refine specAllows_of contracts wf₁ hi₁ ?_
    obtain ⟨kR, eB, mF, pA, vZ, nN, dN, nA, dL, pS, sS, sSig, sNP, tN, aR, eL, pNR, cI, bF, -⟩ := pre₀
    have hdec := decode_toInputs (signers := txEnv.signers) contracts a0Proof dep1A 4#i64 0#u64
      emptySlice emptySlice ex_zeros_decodes rfl ex_zeros_decodes
    exact @Spec.transactPreconditions.mk _ (syscallGroups contracts) (inferInstanceAs (AddCommGroup Unit))
      (inferInstanceAs (Module Spec.F Unit)) (inferInstanceAs (CommGroup Unit))
      (syscallPairing contracts) (programDeployment contracts) _ _
      kR eB mF pA ⟨_, hdec, rfl⟩
      nN dN nA dL
      pS sS sSig sNP
      tN aR eL pNR cI
      bF (by unfold Spec.mintIsSol; rfl)
  · -- L1: amount 0, fee 0, public amount 0
    refine specAllows_of contracts wf₁ hi₁ ?_
    obtain ⟨kR, eB, mF, pA, vZ, nN, dN, nA, dL, pS, sS, sSig, sNP, tN, aR, eL, pNR, cI, bF, -⟩ := pre₀
    have he : (toInputs l1Tx).extAmt = 0 := by
      simp [toInputs]
    have hf : (toInputs l1Tx).f = 0 := by
      simp [toInputs]
    have hbal : ∀ k, (s₁ k).lamports.val ≤ 10000 := by
      intro k
      by_cases h1 : k = treeA
      · subst h1; rw [hT]; simp
      by_cases h2 : k = tokenA
      · subst h2; rw [hK]; simp
      by_cases h3 : k = configA
      · subst h3; rw [hC]; simp
      by_cases h4 : k = adminKey
      · subst h4; rw [hP]; simp
      rw [hO k h1 h2 h3 h4]; unfold exS0; split_ifs <;> simp [Account.default]
    have ht : ∀ i, (toWorld deployment rent s₁).nullifierTopUp
        (toInputs l1Tx) i ≤ 10 :=
      fun i => (Nat.sub_le _ _).trans (le_of_eq rent_nullifier)
    have hdec := decode_toInputs (signers := txEnv.signers) contracts l1Proof dep1A 0#i64 0#u64
      emptySlice emptySlice ex_alpha_decodes rfl ex_zeros_decodes
    obtain ⟨a0, a1⟩ := newNullifierAccount_toWorld deployment rent s₁ txEnv.signers dep1A l1Proof
      0#i64 0#u64 emptySlice emptySlice
    obtain ⟨b0, b1⟩ := newNullifierAccount_toWorld deployment rent s₁ txEnv.signers dep1A depP
      4#i64 0#u64 emptySlice emptySlice
    have hsolv : Spec.signerSolvent (toWorld deployment rent s₁).balances (toInputs l1Tx).s 4
        ((toWorld deployment rent s₁).nullifierTopUp (toInputs l1Tx) 0 +
          (toWorld deployment rent s₁).nullifierTopUp (toInputs l1Tx) 1) := by
      have hs : (toInputs l1Tx).s = (toInputs depTx).s := rfl
      unfold Spec.World.nullifierTopUp at sS ⊢
      rw [a0, a1, hs]; rw [b0, b1] at sS; exact sS
    have nA' : Spec.nullifierAccountsCreatable (toWorld deployment rent s₁).state
        (toInputs l1Tx) := by
      unfold Spec.nullifierAccountsCreatable at nA ⊢
      rw [a0, a1]; rw [b0, b1] at nA; exact nA
    have sNP' : Spec.signerNotPoolNotNullifiers
        (toInputs l1Tx)
        (toWorld deployment rent s₁).state := by
      unfold Spec.signerNotPoolNotNullifiers at sNP ⊢
      rw [a0, a1]; rw [b0, b1] at sNP; exact sNP
    have k0eq : (toInputs l1Tx).k0 = (toInputs depTx).k0 := rfl
    have k1eq : (toInputs l1Tx).k1 = (toInputs depTx).k1 := rfl
    have nN' : Spec.nullifiersFresh (toWorld deployment rent s₁).state (toInputs l1Tx) := by
      have nb0 : (toInputs l1Tx).nullifierBytes 0 = (toInputs depTx).nullifierBytes 0 := by
        rw [(nullifierBytes_toInputs _).1, (nullifierBytes_toInputs _).1]; rfl
      have nb1 : (toInputs l1Tx).nullifierBytes 1 = (toInputs depTx).nullifierBytes 1 := by
        rw [(nullifierBytes_toInputs _).2, (nullifierBytes_toInputs _).2]; rfl
      unfold Spec.nullifiersFresh at nN ⊢; rw [nb0, nb1]; exact nN
    have dN' : Spec.nullifiersDistinct (toInputs l1Tx).k0 (toInputs l1Tx).k1 := by
      rw [k0eq, k1eq]; exact dN
    refine @Spec.transactPreconditions.mk _ (syscallGroups contracts) (inferInstanceAs (AddCommGroup Unit))
      (inferInstanceAs (Module Spec.F Unit)) (inferInstanceAs (CommGroup Unit))
      (syscallPairing contracts) (programDeployment contracts) _ _
      kR ?_ ?_ ?_ ⟨_, hdec, rfl⟩
      nN' dN' nA' ?_
      ?_ ?_ (List.mem_map_of_mem (f := toPubkey) (List.mem_singleton.mpr rfl)) sNP'
      tN ?_ (by simp [Spec.encOutsFit, toInputs, emptySlice, toBytes]) ?_ ?_ ?_
      (by unfold Spec.mintIsSol; rfl)
    · exact extBound _ (enc 136) (enc 153) (pk 3#u8) (pk 4#u8) _ _ _ _ 0#i64 0#u64
    · unfold Spec.feeSufficient; rw [he, hf]; simp
    · unfold Spec.pubAmtConsistent; rw [he, hf]
      refine ⟨fun h => by omega, ?_⟩
      show toF zeros32 = _; rw [toF_zeros32]; simp
    · intro h; rw [he] at h; omega
    · unfold Spec.poolSolvent; rw [he, hf]
      exact ⟨fun h => by omega, fun h => by omega⟩
    · unfold Spec.signerSolvent at hsolv ⊢
      rw [he]; simp at hsolv ⊢; omega
    · unfold Spec.amountsInRange; rw [he, hf]; norm_num
    · exact ⟨fun h => by rw [he] at h; omega, fun h => by rw [hf] at h; omega⟩
    · intro i
      show Spec.canonicalEncoding (toBytes ((publicInputs _)[i.val]!).val) _
      rw [canonicalEncoding_iff]
      fin_cases i
      · exact ⟨canonical_enc (rootNat_lt (by simp)), rfl⟩
      · exact ⟨canonical_zeros32, rfl⟩
      · exact ⟨canonical_extHashOf (pk 3#u8) (pk 4#u8) 0#i64 0#u64, rfl⟩
      · exact ⟨canonical_encS (by decide), rfl⟩
      · exact ⟨canonical_encS (by decide), rfl⟩
      · exact ⟨canonical_encS (by decide), rfl⟩
      · exact ⟨canonical_encS (by decide), rfl⟩
    · refine ⟨fun k _ => ?_, fun h => by rw [he] at h; omega⟩
      have hb : (toWorld deployment rent s₁).balances k ≤ 10000 := hbal _
      have h0 := ht 0
      have h1 := ht 1
      have := balanceDelta_le_topUps (toInputs l1Tx) (toWorld deployment rent s₁) k he hf
      omega

end Connection.Example
