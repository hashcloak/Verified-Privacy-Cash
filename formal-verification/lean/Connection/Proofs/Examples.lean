import Connection.ConnectionTheorems
import Connection.NonVacuityVocabulary
import Connection.Proofs.ExampleComplete
open Aeneas Aeneas.Std Result PrivacyCash.Model

/-! # The example code runs, as the review files state them (not for review)

The statements of `NonVacuityStatements.lean` and `Findings.lean`, with the hypotheses bundled
(`Hypotheses.lean`) and the claims bundled (`NonVacuityVocabulary.lean`), proved from the example
code runs (`Proofs/Example*.lean`). -/

namespace Connection.Example
open zkcash_core

/-- A code run of one program instruction: `step` accepts it, with positive rent. -/
theorem accepts_of_run_single {d : Deployment} {s s' : State} {txEnv : TxEnv}
    {ix : Instruction} {em : List CommitmentData} (h : Run d s [.program txEnv ix em] s') :
    Accepts d s txEnv ix ∧ txEnv.RentPositive := by
  cases h with
  | program hstep hpos _ => exact ⟨⟨_, _, hstep⟩, hpos⟩

/-- A `transact` instruction of a code run is a code run of one step. -/
theorem run_of_transact_in_run {d : Deployment} {s₀ sₙ : State} {steps : List RunStep}
    {step : RunStep} {t : TransactStep} (hrun : CodeRun d s₀ steps sₙ) (hmem : step ∈ steps)
    (ht : step.asTransact? = some t) :
    Run d t.before [.program (t.tx.env t.sysvarRent) t.tx.instruction t.emitted] t.after := by
  have e := toRunStep_of_asTransact? ht
  obtain ⟨earlier, later, hsplit⟩ := List.append_of_mem hmem
  rw [hsplit] at hrun
  obtain ⟨-, hev, -⟩ := CodeRun.split hrun
  rw [← e] at hev
  exact .program hev.1 hev.2 (.nil _)

/-- The example's `Rent` sysvar, as the runtime gives it to every instruction. -/
abbrev sysvarRent : Option (Nat → U64) := txEnv.minimumBalance

section
attribute [local instance] poseidon specSha

/-- An accepted `transact` instruction meeting `transact_sound`'s hypotheses, with no address
    collision, maps to a spec transaction whose external data is well formed: by
    `transact_sound`, the spec's preconditions hold of it. -/
theorem extDataWellFormed_of_accepts {G1 G2 GT : Type} [AddCommGroup G1] [Module Spec.F G1]
    [Inhabited G2] [CommGroup GT] {d : Deployment} {rent : Nat → U64}
    {C : AltBn128Contracts d.crypto.altBn128 G1 G2 GT} {tx : TransactTx}
    {sr : Option (Nat → U64)} {s : State}
    (ns : ProgramNotSystem d) (laws : PairingLaws C.e) (hashes : HashesAgree d)
    (hyps : TransactSoundHypotheses d rent C tx sr s) (nc : ¬ AddressCollision d {tx.args.proof})
    (acc : Accepts d s (tx.env sr) tx.instruction) :
    ∃ inputs, toInputs? tx = some inputs ∧ Spec.Goals.ExtDataWellFormed inputs := by
  withSyscallSpec C
  obtain ⟨s', em, hs⟩ := acc
  rcases transact_sound ns C laws hashes hyps with h | h
  · unfold TransactSound at h
    rw [hs] at h
    dsimp only at h
    unfold TransactHolds HoldsMapped at h
    split at h
    · next inputs _ _ hin _ _ =>
      exact ⟨inputs, hin, h.1.externalDataBinding, h.1.amountRange, h.1.encOutLength⟩
    · exact h.elim
  · exact absurd h nc

/-- A transaction's external data and public inputs do not name its signer: the same transaction,
    prepared for another signer `k`, has the same well-formed external data and public inputs. -/
theorem withSigner_same {T : Spec.TxInputs} (h : Spec.Goals.ExtDataWellFormed T) (k : Spec.Pubkey) :
    Spec.Goals.ExtDataWellFormed { T with s := k, signers := [k] }
    ∧ ({ T with s := k, signers := [k] } : Spec.TxInputs).pubInputs = T.pubInputs :=
  ⟨h, rfl⟩

/-- The run's first deposit and withdrawal, as sent. -/
abbrev dep1Tx : TransactTx :=
  ⟨txEnv.toTxContext, dep1A, ⟨dep1P, 5#i64, 1#u64, emptySlice, emptySlice⟩⟩
abbrev wd1Tx : TransactTx :=
  ⟨txEnv.toTxContext, wd1A, ⟨wd1P, (-1)#i64, 1#u64, emptySlice, emptySlice⟩⟩

/-- `TransactCompleteHypotheses` for an example `transact` instruction by `pk 1`, in a chain state
    a code run reached. -/
theorem exCompleteHypotheses (h64 : Usize.max = 2 ^ 64 - 1) {s : State} {tx : TransactTx}
    (hreach : Reachable deployment s) (hi : Initialized deployment s)
    (hp : PdasOnlyByProgram deployment s) (hs : SignerIsPlain s tx.accounts)
    (listed : AccountsListed deployment tx.accounts tx.args.proof) :
    TransactCompleteHypotheses deployment rent contracts tx txEnv.minimumBalance s :=
  { crypto := exCryptoSucceeds, runtime := exRuntime h64, pdas := hp, sameRent := rfl,
    signerPlain := hs, initialized := hi, reachable := hreach, accounts := listed }

/-- G3's withdrawal and the deposit for completeness, as sent, list the right accounts. -/
abbrev wd3Tx : TransactTx :=
  ⟨txEnv.toTxContext, wd3A, ⟨wd3P, (-1)#i64, 1#u64, emptySlice, emptySlice⟩⟩
abbrev dep3Tx : TransactTx :=
  ⟨txEnv.toTxContext, dep3A, ⟨dep3P, 3#i64, 1#u64, emptySlice, emptySlice⟩⟩
theorem wd3_listed : AccountsListed deployment wd3A wd3P := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem dep3_listed : AccountsListed deployment dep3A dep3P :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem examples_L1_spec_allows_code_rejects (h64 : Usize.max = 2 ^ 64 - 1) :
    ∃ (d : CodeModel.Deployment) (rent : Nat → U64)
      (C : CodeModel.AltBn128Contracts d.crypto.altBn128 Unit Unit Unit) (tx : TransactTx)
      (sysvarRent : Option (Nat → U64)) (oldState : CodeModel.State),
      ProgramNotSystem d ∧ PairingLaws C.e ∧ HashesAgree d
      ∧ TransactCompleteHypotheses d rent C tx sysvarRent oldState
      ∧ tx.args.extAmount.val = 0
      ∧ tx.args.proof.proof_a.val ≠ List.replicate 64 0#u8
      ∧ SpecAllows C rent oldState tx
      ∧ ¬ Accepts d oldState (tx.env sysvarRent) tx.instruction := by
  obtain ⟨s, hrun, hi, hp, hs, _, pre⟩ := ex_complete_examples
  refine ⟨deployment, rent, contracts, l1Tx, sysvarRent, s, ?_⟩
  have hyp : TransactCompleteHypotheses deployment rent contracts l1Tx sysvarRent s :=
    exCompleteHypotheses h64 ⟨_, _, exGenesis, hrun⟩ hi hp hs l1_listed
  exact ⟨exProgramNotSystem, exLaws, exHashesAgree, hyp, rfl, alpha_ne_zeros, pre,
    fun hacc => accepts_ext_ne_zero hacc rfl⟩

theorem examples_A0_spec_allows_code_rejects (h64 : Usize.max = 2 ^ 64 - 1) :
    ∃ (d : CodeModel.Deployment) (rent : Nat → U64)
      (C : CodeModel.AltBn128Contracts d.crypto.altBn128 Unit Unit Unit) (tx : TransactTx)
      (sysvarRent : Option (Nat → U64)) (oldState : CodeModel.State),
      ProgramNotSystem d ∧ PairingLaws C.e ∧ HashesAgree d
      ∧ TransactCompleteHypotheses d rent C tx sysvarRent oldState
      ∧ tx.args.extAmount.val ≠ 0
      ∧ tx.args.proof.proof_a.val = List.replicate 64 0#u8
      ∧ SpecAllows C rent oldState tx
      ∧ ¬ Accepts d oldState (tx.env sysvarRent) tx.instruction := by
  obtain ⟨s, hrun, hi, hp, hs, pre, _⟩ := ex_complete_examples
  refine ⟨deployment, rent, contracts, a0Tx, sysvarRent, s, ?_⟩
  have hyp : TransactCompleteHypotheses deployment rent contracts a0Tx sysvarRent s :=
    exCompleteHypotheses h64 ⟨_, _, exGenesis, hrun⟩ hi hp hs a0_listed
  have hz : a0Tx.args.proof.proof_a.val = List.replicate 64 0#u8 := by
    simp [zeros64, Std.Array.repeat_val]
  exact ⟨exProgramNotSystem, exLaws, exHashesAgree, hyp, by simp, hz, pre,
    fun hacc => accepts_proof_a_ne_zero hacc hz⟩

end

section
attribute [local instance] poseidon specSha specGroups specG1Group
  specG1Module specGTGroup specPairing specDeployment

/-! ## The example code run and its spec run -/

/-- The run's spec transactions have circuit witnesses: the example's `runWit`. -/
theorem runWit_witnesses {params : Spec.InitParams} {r : Spec.Run (Spec.initWorld params)}
    (htxs : r.txs = [dep1In, wd1In, dep2In, wd2In]) : r.WitnessesFor runWit := by
  intro j hj _
  rw [List.getElem_of_eq htxs hj]
  have hj4 : j < 4 := by rw [htxs] at hj; simpa using hj
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl
  · exact dep1_relation
  · exact wd1_relation
  · exact dep2_relation
  · exact wd2_relation

/-- The example's `H1` has no collision. -/
theorem no_H1Collision (a b : Spec.F) : ¬ Spec.H1Collision a b := fun h =>
  h.ne (by simpa [ex_H1] using h.collision)

/-- The final config of the example code run's spec run: its deposit limit and fee settings. -/
theorem final_config {s₉ : State} {params : Spec.InitParams} {r : Spec.Run (Spec.initWorld params)}
    (hfin : r.final = toWorld deployment rent s₉)
    (hcfg : ∃ config : admin.GlobalConfig,
      s₉ configA = ⟨49#u64, deployment.programId, .globalConfig config⟩ ∧
      config.deposit_fee_rate.val = 0 ∧ config.withdrawal_fee_rate.val = 5000 ∧
      config.fee_error_margin.val = 0)
    (htree : ∃ tree : merkle_tree.MerkleTreeAccount,
      s₉ treeA = ⟨4137#u64, deployment.programId, .treeAccount tree⟩ ∧
      tree.max_deposit_amount.val = 7) :
    r.final.state.config.maxDepositLimit = 7 ∧ r.final.state.config.withdrawalFeeRate = 5000 ∧
      r.final.state.config.feeErrorMargin = 0 := by
  obtain ⟨config, hC₉, -, hwr, hmr⟩ := hcfg
  obtain ⟨tree, hT₉, hm⟩ := htree
  rw [hfin]
  have hc : (s₉.configAccount deployment.configAddress) = config := by
    show (match (s₉ configA).data with | .globalConfig c => c | _ => _) = config
    rw [hC₉]
  have ht : (s₉.treeAccount deployment.treeAddress) = tree := by
    show (match (s₉ treeA).data with | .treeAccount t => t | _ => _) = tree
    rw [hT₉]
  show (toConfig (s₉.configAccount deployment.configAddress)
      (s₉.treeAccount deployment.treeAddress)).maxDepositLimit = 7 ∧
    (toConfig (s₉.configAccount deployment.configAddress)
      (s₉.treeAccount deployment.treeAddress)).withdrawalFeeRate = 5000 ∧
    (toConfig (s₉.configAccount deployment.configAddress)
      (s₉.treeAccount deployment.treeAddress)).feeErrorMargin = 0
  rw [hc, ht]; exact ⟨hm, hwr, hmr⟩

/-- The public amount `-2` is `p - 2` in the field. -/
theorem val_neg_two : ZMod.val (-(2 : Spec.F)) = Spec.p - 2 := by
  have h2 : (2 : Spec.F) ≠ 0 := by
    intro h
    have := congrArg ZMod.val h
    rw [two_val, ZMod.val_zero] at this
    omega
  rw [ZMod.neg_val, if_neg h2, two_val]

/-- **The example code run and its spec run**: the facts every non-vacuity statement claims of
    them (`WitnessRunFacts`), and what the statements read off them. -/
theorem run_facts :
    ∃ (s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ : State) (e₅ e₆ e₈ e₉ : List CommitmentData)
      (params : Spec.InitParams) (r : Spec.Run (Spec.initWorld params)),
      WitnessRunFacts exS0 s₉ (fullSteps s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ e₅ e₆ e₈ e₉) r runWit
      ∧ r.txs = [dep1In, wd1In, dep2In, wd2In] ∧ r.final = toWorld deployment rent s₉
      ∧ r.final.state.config.withdrawalFeeRate = 5000 ∧ r.final.state.config.feeErrorMargin = 0
      ∧ WellFormed deployment s₉ ∧ Reachable deployment s₉
      ∧ (∃ s e, step deployment s₉ txEnv wd3Ix = .ok (s, e))
      ∧ (∃ s e, step deployment s₉ txEnv dep3Ix = .ok (s, e))
      ∧ PdasOnlyByProgram deployment s₉ ∧ s₉ (pk 1#u8) = ⟨9926#u64, systemProgram, .empty⟩
      ∧ step deployment s₄ txEnv dep1Ix = .ok (s₅, e₅)
      ∧ step deployment s₅ txEnv wd1Ix = .ok (s₆, e₆)
      ∧ Reachable deployment s₄ ∧ Reachable deployment s₅ := by
  obtain ⟨s₁, s₂, s₃, s₄, s₅, s₆, s₇, s₈, s₉, e₅, e₆, e₈, e₉, gen, run, facts, nc, sr, hi, wf,
    reach, hpool₄, hnf₄, hz₄, hn₆, hn₇, hm₇, hwd, hdep, pdas, hP₉, hcfg, htree, h5, h6, reach₄,
    reach₅⟩ := fullRun_hyps
  -- the code run has a spec run (`run_sound`, via `mapped_satisfies`)
  obtain ⟨params, r, hr, -⟩ := mapped_satisfies gen run exProgramNotSystem contracts exLaws
    exHashesAgree facts sr hi (fun _ _ => True) (fun _ _ => trivial)
  obtain ⟨htxs, hfin, hdon, hpre, hgain, hadm1, hadm2, hzero, hbelow, hatleast⟩ :=
    fullRun_specRun hpool₄ hnf₄ hz₄ hn₆ hn₇ hm₇ hr
  obtain ⟨hlim, hwr, hmr⟩ := final_config hfin hcfg htree
  have h0 : 0 < r.txs.length := by rw [htxs]; decide
  have h1 : 1 < r.txs.length := by rw [htxs]; decide
  have h3 : 3 < r.txs.length := by rw [htxs]; decide
  have hmem : ∀ tx ∈ [dep1In, wd1In, dep2In, wd2In], tx ∈ r.txs := fun tx h => by rw [htxs]; exact h
  refine ⟨s₁, s₂, s₃, s₄, s₅, s₆, s₇, s₈, s₉, e₅, e₆, e₈, e₉, params, r,
    { notSystem := exProgramNotSystem, laws := exLaws, hashes := exHashesAgree,
      runSound :=
        { everyTxAssumptions := facts.toAssumptions, sameRent := SameRentInRun.of_events sr
          genesis := gen, codeRun := run }
      noCollision := nc, initialized := hi, isSpecRun := hr,
      everyKindOfStep :=
        { deposit := ⟨dep1In, hmem _ (by simp), by simp [toInputs]⟩
          withdrawal := ⟨wd1In, hmem _ (by simp), by simp [toInputs]⟩
          paymentToPool := hdon, paymentToFutureNullifierAccount := hpre
          paymentToNullifierAccount := hgain, depositLimitChange := hadm1
          feeSettingsChange := hadm2 }
      cases :=
        { -- the first deposit spends two dummy inputs
          twoDummies := ⟨0, h0, rfl, rfl⟩
          identicalNotes := ?_, realAndDummyRootInWindow := ?_
          nullifierAddressEmpty := hzero, nullifierAddressBelowRent := hbelow
          nullifierAddressAtLeastRent := hatleast
          depositWithFee := ⟨dep1In, hmem _ (by simp), by simp [toInputs], by simp [toInputs]⟩
          depositNoFee := ⟨dep2In, hmem _ (by simp), by simp [toInputs], by simp [toInputs]⟩
          withdrawalWithFee := ⟨wd1In, hmem _ (by simp), by simp [toInputs], by simp [toInputs]⟩
          distinctPayees := ?_, negativePublicAmount := ?_
          limitBinds := ⟨?_, ?_⟩, feeBinds := ⟨?_, ?_⟩ }
      witnesses := runWit_witnesses htxs, noBreak := run_no_break htxs },
    htxs, hfin, hwr, hmr, wf, reach, hwd, hdep, pdas, hP₉, h5, h6, reach₄, reach₅⟩
  · -- the first withdrawal spends A and B, the same note at leaves 0 and 1
    refine ⟨1, h1, (by show wd1Wit.inAmt 0 ≠ 0; simp only [wd1Wit, Matrix.cons_val_zero]; decide),
      (by show wd1Wit.inAmt 1 ≠ 0; simp only [wd1Wit, Matrix.cons_val_one]; decide), ?_, ?_⟩
    · rw [show Spec.openedPos runWit 1 0 = 0 from rfl, show Spec.openedPos runWit 1 1 = 1 from rfl]
      decide
    · simp [runWit, wd1Wit, Spec.Witness.inNote, Spec.Witness.inPk]
  · -- the second withdrawal spends C and a dummy input against the root of four leaves
    refine ⟨3, h3, (by show wd2Wit.inAmt 0 ≠ 0; simp only [wd2Wit, Matrix.cons_val_zero]; decide),
      (by show wd2Wit.inAmt 1 = 0; simp only [wd2Wit, Matrix.cons_val_one]; rfl), 4,
      by norm_num, ?_⟩
    rw [List.getElem_of_eq htxs h3]
    show toF (enc (rootNat leaves₄)) = _
    rw [toF_enc (rootNat_lt (by simp [leaves₄])),
      firstLeaves_root htxs 4 leaves₄ (by simp [leaves₈, leaves₄, leavesF]) (by simp [leaves₄])]
  · -- the first withdrawal pays `pk 5`, the fee to `pk 6`, and is signed by `pk 1`
    refine ⟨wd1In, hmem _ (by simp), by simp [toInputs], ?_, ?_, ?_⟩ <;>
      exact fun e => absurd (toPubkey_inj e) (by decide +kernel)
  · -- its public amount is `-2`, as `p - 2`
    refine ⟨wd1In, hmem _ (by simp), by simp [toInputs], ?_⟩
    show ZMod.val (toF (minus 2)) = _
    rw [toF_minus (by decide) (by decide)]
    push_cast
    rw [val_neg_two]
    rfl
  · unfold Spec.depositWithinLimit; rw [hlim]; intro; norm_num
  · unfold Spec.depositWithinLimit; rw [hlim]; intro h; have := h (by norm_num); norm_num at this
  · refine ⟨by norm_num, rfl, ?_⟩
    unfold Spec.feeSufficient
    rw [hwr, hmr]
    norm_num
  · rintro ⟨-, -, hfee⟩
    unfold Spec.feeSufficient at hfee
    rw [hwr, hmr] at hfee
    norm_num at hfee

theorem examples_histories_nonvacuous :
    ∃ (s₀ sₙ : CodeModel.State) (steps : List RunStep) (params : Spec.InitParams)
      (specRun : Spec.Run (Spec.initWorld params)) (wit : ℕ → Spec.Witness),
      WitnessRunFacts s₀ sₙ steps specRun wit
      ∧ (∀ a b, ¬ Spec.H1Collision a b)
      ∧ ∃ (h1 : 1 < specRun.txs.length) (x' : Spec.PubInputs) (w' : Spec.Witness),
          Spec.RelationS specRun.txs[1].pubInputs (wit 1) ∧ Spec.RelationS x' w'
          ∧ x'.R = specRun.txs[1].pubInputs.R ∧ x'.pubAmt = specRun.txs[1].pubInputs.pubAmt
          ∧ x'.extDataHash = specRun.txs[1].pubInputs.extDataHash
          ∧ x'.nullifiers = specRun.txs[1].pubInputs.nullifiers
          ∧ x'.outCommitments ≠ specRun.txs[1].pubInputs.outCommitments
          ∧ ¬ Spec.NullifierCollision (wit 1) 0 w' 0 := by
  obtain ⟨s₁, s₂, s₃, s₄, s₅, s₆, s₇, s₈, s₉, e₅, e₆, e₈, e₉, params, r, hfacts, htxs, -⟩ :=
    run_facts
  have h1 : 1 < r.txs.length := by rw [htxs]; decide
  have hx : r.txs[1] = wd1In := by rw [List.getElem_of_eq htxs h1]; rfl
  refine ⟨exS0, s₉, _, params, r, runWit, hfacts, no_H1Collision, h1, attackerInputs, attackerWit,
    by rw [hx]; exact wd1_relation, attacker_relation, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hx]; show _ = toF (enc (rootNat leaves₂))
    rw [toF_enc (rootNat_lt (by simp [leaves₂]))]; rfl
  · rw [hx]; show _ = toF (minus 2); rw [toF_minus (by decide) (by decide)]; rfl
  · rw [hx]; rfl
  · rw [hx]; funext i; fin_cases i
    · show (303 : Spec.F) = toF (enc 303); rw [toF_encS (by decide)]; rfl
    · show (314 : Spec.F) = toF (enc 314); rw [toF_encS (by decide)]; rfl
  · rw [hx]; intro h
    have := congrFun h 0
    change (46 : Spec.F) = toF (enc 43) at this
    rw [toF_encS (by decide)] at this
    exact absurd (natCast_inj_lt (a := 46) (b := 43) (by unfold Spec.p; omega)
      (by unfold Spec.p; omega) (by exact_mod_cast this)) (by decide)
  · rintro (h | h) <;> exact h.ne rfl

theorem examples_one_transaction_nonvacuous :
    ∃ (s₀ sₙ : CodeModel.State) (steps : List RunStep) (params : Spec.InitParams)
      (specRun : Spec.Run (Spec.initWorld params)) (wit : ℕ → Spec.Witness),
      WitnessRunFacts s₀ sₙ steps specRun wit
      ∧ (∃ step ∈ steps, ∃ t, step.asTransact? = some t
          ∧ TransactSoundHypotheses deployment rent contracts t.tx t.sysvarRent t.before
          ∧ t.tx.args.extAmount.val > 0
          ∧ ∃ (inputs honest : Spec.TxInputs), toInputs? t.tx = some inputs
            ∧ Spec.Goals.ExtDataWellFormed honest ∧ honest.pubInputs = inputs.pubInputs
            ∧ honest.s ≠ inputs.s
            ∧ ¬ Spec.Sha256Collision (Spec.serealizeExternalData honest)
                (Spec.serealizeExternalData inputs))
      ∧ (∃ step ∈ steps, ∃ t, step.asTransact? = some t
          ∧ TransactSoundHypotheses deployment rent contracts t.tx t.sysvarRent t.before
          ∧ t.tx.args.extAmount.val < 0
          ∧ ∃ (inputs honest : Spec.TxInputs), toInputs? t.tx = some inputs
            ∧ Spec.Goals.ExtDataWellFormed honest ∧ honest.pubInputs = inputs.pubInputs
            ∧ honest.s ≠ inputs.s
            ∧ ¬ Spec.Sha256Collision (Spec.serealizeExternalData honest)
                (Spec.serealizeExternalData inputs)) := by
  obtain ⟨s₁, s₂, s₃, s₄, s₅, s₆, s₇, s₈, s₉, e₅, e₆, e₈, e₉, params, r, hfacts, -, -, -, -, -,
    -, -, -, -, -, h5, h6, reach₄, reach₅⟩ := run_facts
  have hrp := rentIsPositive_of_sameRent (rent := rent) exTx_rentPositive rfl
  have hyps : TransactSoundHypotheses deployment rent contracts dep1Tx sysvarRent s₄ :=
    { rentPositive := hrp, txAssumptions := txAssumptions_of (by decide +kernel), sameRent := rfl,
      reachable := reach₄ }
  have hyps' : TransactSoundHypotheses deployment rent contracts wd1Tx sysvarRent s₅ :=
    { rentPositive := hrp, txAssumptions := txAssumptions_of (by decide +kernel), sameRent := rfl,
      reachable := reach₅ }
  have acc : Accepts deployment s₄ (dep1Tx.env sysvarRent) dep1Tx.instruction := ⟨_, _, h5⟩
  obtain ⟨inputsD, hinD, hwfD⟩ := extDataWellFormed_of_accepts exProgramNotSystem exLaws
    exHashesAgree hyps (noCollision_of_free collisionFree_dep1) acc
  obtain rfl := toInputs?_eq_some hinD
  obtain ⟨hwfD', hsameD⟩ := withSigner_same hwfD (toPubkey (pk 9#u8))
  have hs1D : (toInputs dep1Tx).s = toPubkey (pk 1#u8) := rfl
  have acc' : Accepts deployment s₅ (wd1Tx.env sysvarRent) wd1Tx.instruction := ⟨_, _, h6⟩
  obtain ⟨inputs, hin, hwf⟩ := extDataWellFormed_of_accepts exProgramNotSystem exLaws
    exHashesAgree hyps' (noCollision_of_free collisionFree_wd1) acc'
  obtain rfl := toInputs?_eq_some hin
  obtain ⟨hwf', hsame⟩ := withSigner_same hwf (toPubkey (pk 9#u8))
  have hs1 : (toInputs wd1Tx).s = toPubkey (pk 1#u8) := rfl
  -- the honest transactions: the deposit and the withdrawal, prepared for the relayer `pk 9`
  refine ⟨exS0, s₉, _, params, r, runWit, hfacts,
    ⟨⟨s₄, .program (dep1Tx.env sysvarRent) dep1Tx.instruction e₅, s₅⟩,
      by unfold fullSteps; exact .tail _ (.tail _ (.tail _ (.tail _ (.head _)))),
      ⟨s₄, dep1Tx, sysvarRent, e₅, s₅⟩, rfl, hyps, by show dep1Tx.args.extAmount.val > 0; simp,
      toInputs dep1Tx,
      { toInputs dep1Tx with s := toPubkey (pk 9#u8), signers := [toPubkey (pk 9#u8)] }, hinD,
      hwfD', hsameD, by rw [hs1D]; exact fun e => absurd (toPubkey_inj e) (by decide +kernel),
      fun h => h.ne rfl⟩,
    ⟨⟨s₅, .program (wd1Tx.env sysvarRent) wd1Tx.instruction e₆, s₆⟩,
      by unfold fullSteps; exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))),
      ⟨s₅, wd1Tx, sysvarRent, e₆, s₆⟩, rfl, hyps', by show wd1Tx.args.extAmount.val < 0; simp,
      toInputs wd1Tx,
      { toInputs wd1Tx with s := toPubkey (pk 9#u8), signers := [toPubkey (pk 9#u8)] }, hin, hwf',
      hsame, by rw [hs1]; exact fun e => absurd (toPubkey_inj e) (by decide +kernel),
      fun h => h.ne rfl⟩⟩

/-- **The deposit after the run is an honest spend after the run**, when the run has the
    example's four spec transactions and the spec's preconditions hold for the deposit in its
    final world: it spends two dummy inputs, and no limit blocks it. -/
theorem honest_deposit {params : Spec.InitParams} (r : Spec.Run (Spec.initWorld params))
    (htxs : r.txs = [dep1In, wd1In, dep2In, wd2In])
    (hpre : Spec.transactPreconditions (toInputs dep3Tx) r.final) :
    (∃ (witness : Spec.Witness) (k : ℕ), Spec.HonestSpend r runWit (toInputs dep3Tx) witness k)
      ∧ Spec.LimitsNotHit r.final (toInputs dep3Tx) := by
  refine ⟨⟨dep3Wit, 8, honest_deposit_spend r htxs hpre⟩, ?_, hpre.treeNotFull,
    hpre.balancesFit, hpre.minimumFee, hpre.depositLimit⟩
  have h := hpre.knownRoot.2.2.1
  rw [(hpre.canonicalInputs 0).2.2] at h
  exact h

theorem examples_liveness_nonvacuous (h64 : Usize.max = 2 ^ 64 - 1) :
    ∃ (s₀ sₙ : CodeModel.State) (steps : List RunStep) (params : Spec.InitParams)
      (specRun : Spec.Run (Spec.initWorld params)) (wit : ℕ → Spec.Witness),
      WitnessRunFacts s₀ sₙ steps specRun wit
      ∧ toWorld? deployment rent sₙ = some specRun.final
      ∧ (∀ payout fee : ℕ, Spec.Goals.WithdrawalWay specRun.final.state.config 2 payout fee →
          ∃ (tx : TransactTx) (sysvarRent : Option (Nat → U64)) (inputs : Spec.TxInputs)
            (witness : Spec.Witness) (k : ℕ),
            toInputs? tx = some inputs ∧ CompletenessExample sₙ tx sysvarRent
            ∧ HonestWithdrawalExample specRun wit inputs witness k payout fee)
      ∧ (∃ (tx : TransactTx) (sysvarRent : Option (Nat → U64)) (inputs : Spec.TxInputs)
            (witness : Spec.Witness) (k : ℕ),
          toInputs? tx = some inputs ∧ CompletenessExample sₙ tx sysvarRent
          ∧ tx.args.extAmount.val > 0 ∧ tx.args.fee.val > 0
          ∧ Spec.HonestSpend specRun wit inputs witness k
          ∧ Spec.LimitsNotHit specRun.final inputs) := by
  obtain ⟨s₁, s₂, s₃, s₄, s₅, s₆, s₇, s₈, s₉, e₅, e₆, e₈, e₉, params, r, hfacts, htxs, hfin, hwr,
    hmr, wf, reach, hwd, hdep, pdas, hP₉, -⟩ := run_facts
  have hi : Initialized deployment s₉ := hfacts.initialized
  have hpid : deployment.programId ≠ systemProgram := by unfold deployment; decide +kernel
  have hw : toWorld? deployment rent s₉ = some (toWorld deployment rent s₉) :=
    toWorld?_of_initialized rent wf hi
  have hsp : ∀ a : TransactAccounts, a.signer = pk 1#u8 → SignerIsPlain s₉ a := fun a ha =>
    ⟨by rw [ha, hP₉], by rw [ha, hP₉]; rfl⟩
  refine ⟨exS0, s₉, _, params, r, runWit, hfacts, by rw [hw, hfin], fun payout fee hway => ?_,
    ?_⟩
  · -- the only way: 1 lamport and a fee of 1
    obtain ⟨rfl, rfl⟩ : payout = 1 ∧ fee = 1 := by
      obtain ⟨h0, hsum, hf⟩ := hway
      unfold Spec.feeSufficient at hf
      rw [hwr, hmr] at hf
      rcases (show (payout = 1 ∧ fee = 1) ∨ (payout = 2 ∧ fee = 0) by omega) with
        h | ⟨rfl, rfl⟩
      · exact h
      · norm_num at hf
    obtain ⟨s', e', h'⟩ := hwd
    -- G3's withdrawal's spec preconditions, from `transact_sound`
    have hpre₉ : Spec.transactPreconditions wd3In (toWorld deployment rent s₉) :=
      (transact_sound_pf reach hpid (.program h' exTx_rentPositive (.nil _)) contracts exLaws
        exHashesAgree (txAssumptions_of (by decide +kernel)) (newAddresses_of addrs_wd3) rfl).1
    have hpre : Spec.transactPreconditions wd3In r.final := by rw [hfin]; exact hpre₉
    obtain ⟨hhonest, hlimits⟩ := honest_withdrawal r htxs hpre
    obtain ⟨-, hcan⟩ := transact_maps wf h'
    have hin : toInputs? wd3Tx = some wd3In := toInputs?_of_canonical _ hcan
    refine ⟨wd3Tx, txEnv.minimumBalance, wd3In, wd3Wit, 6, hin,
      ⟨exCompleteHypotheses h64 reach hi pdas (hsp _ rfl) wd3_listed, by decide, alpha_ne_zeros,
        noCollision_of_free collisionFree_wd3, specAllows_of contracts wf hi (by exact hpre₉)⟩,
      hhonest, hlimits, (by show wd3Wit.inAmt 0 + wd3Wit.inAmt 1 = _; simp [wd3Wit]),
      (by simp [toInputs]), (by simp [toInputs]),
      ⟨(by show wd3Wit.inAmt 0 ≠ 0; simp only [wd3Wit, Matrix.cons_val_zero]; decide),
        (by show wd3Wit.inAmt 1 = 0; simp only [wd3Wit, Matrix.cons_val_one]; rfl)⟩,
      (by rw [htxs]; norm_num)⟩
  · -- the deposit for completeness: 3 lamports with a fee of 1
    obtain ⟨s', e', h'⟩ := hdep
    have hpre₉ : Spec.transactPreconditions (toInputs dep3Tx) (toWorld deployment rent s₉) :=
      (transact_sound_pf reach hpid (.program h' exTx_rentPositive (.nil _)) contracts exLaws
        exHashesAgree (txAssumptions_of (by decide +kernel)) (newAddresses_of addrs_dep3) rfl).1
    have hpre : Spec.transactPreconditions (toInputs dep3Tx) r.final := by
      rw [hfin]; exact hpre₉
    obtain ⟨⟨witness, k, hhonest⟩, hlimits⟩ := honest_deposit r htxs hpre
    obtain ⟨-, hcan⟩ := transact_maps wf h'
    exact ⟨dep3Tx, txEnv.minimumBalance, toInputs dep3Tx, witness, k,
      toInputs?_of_canonical _ hcan,
      ⟨exCompleteHypotheses h64 reach hi pdas (hsp _ rfl) dep3_listed, by decide, alpha_ne_zeros,
        noCollision_of_free collisionFree_dep3, specAllows_of contracts wf hi (by exact hpre₉)⟩,
        by decide, by decide, hhonest, hlimits⟩

theorem examples_run_complete_nonvacuous (h64 : Usize.max = 2 ^ 64 - 1) :
    ∃ (s₀ sₙ : CodeModel.State) (steps : List RunStep) (params : Spec.InitParams)
      (specRun : Spec.Run (Spec.initWorld params)) (wit : ℕ → Spec.Witness),
      WitnessRunFacts s₀ sₙ steps specRun wit
      ∧ RunCompleteHypotheses deployment rent contracts params
      ∧ ¬ AddressCollision deployment
          {proof | ∃ tx ∈ specRun.txs, fromSpecProof? tx = some proof}
      ∧ (∀ tx ∈ specRun.txs, tx.extAmt ≠ 0)
      ∧ (∀ tx ∈ specRun.txs, tx.π.A ≠ List.replicate 64 0) := by
  obtain ⟨s₁, s₂, s₃, s₄, s₅, s₆, s₇, s₈, s₉, e₅, e₆, e₈, e₉, params, r, hfacts, htxs, -⟩ :=
    run_facts
  have hr := hfacts.isSpecRun
  have hmem : ∀ tx ∈ r.txs, tx = dep1In ∨ tx = wd1In ∨ tx = dep2In ∨ tx = wd2In := by
    intro tx h; rw [htxs] at h; simpa using h
  refine ⟨exS0, s₉, _, params, r, runWit, hfacts,
    { crypto := exCryptoSucceeds, runtime := exRuntime h64, deployment := hr.deployment },
    ?_, ?_, ?_⟩
  · rintro (hf | ⟨p, ⟨tx, h, hp⟩, hc⟩)
    · exact noCollision_of_distinct ex_fixed_addresses hf
    · -- each spec transaction's proof, read as the code's, has its code proof's nullifiers
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h
      have heq : fromSpecProof? r.txs[j] = some (fromSpecProofOrZero r.txs[j]) :=
        fromSpecProof?_eq_some (d := deployment) contracts (r.step j hj).1
      rw [heq] at hp
      obtain rfl := Option.some.inj hp
      have hj4 : j < 4 := by rw [htxs] at hj; simpa using hj
      rw [List.getElem_of_eq htxs hj] at hc
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl
      · exact noCollision_of_distinct (distinct_fromSpec collisionFree_dep1) hc
      · exact noCollision_of_distinct (distinct_fromSpec collisionFree_wd1) hc
      · exact noCollision_of_distinct (distinct_fromSpec collisionFree_dep2) hc
      · exact noCollision_of_distinct (distinct_fromSpec collisionFree_wd2) hc
  · intro tx h
    rcases hmem tx h with rfl | rfl | rfl | rfl <;> simp [toInputs]
  · intro tx h e
    apply alpha_ne_zeros
    apply toBytes_inj
    rcases hmem tx h with rfl | rfl | rfl | rfl <;> exact e.trans (by simp [toBytes])

end

/-- For every `H2`, the leaf at position `k` of the tree built from `cs` has a valid opening
    against the tree's root (the canonical one), and the root is in the root history. -/
theorem merkle_path_exists [Spec.PoseidonHashes] (cs : List Spec.F) (hcap : cs.length < 2^26)
    (k : Fin (2^26)) :
    ∃ O : Spec.Opening, O.index = k
      ∧ O.Valid (Spec.leafAt cs k.val) (Spec.foldAppend cs Spec.initTree).root
      ∧ (Spec.foldAppend cs Spec.initTree).root
          ∈ Set.range (Spec.foldAppend cs Spec.initTree).history :=
  ⟨Spec.canonicalOpening cs k, rfl, by
    unfold Spec.Opening.Valid
    rw [Spec.calcRoot_canonicalOpening, (Spec.foldAppend_spec cs hcap).2.1],
    Spec.foldAppend_root_mem_history cs⟩

end Connection.Example
