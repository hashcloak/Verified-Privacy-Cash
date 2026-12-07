import Connection.ConnectionTheorems
import Connection.Proofs.ToySpend
import Connection.Proofs.ToyDonate
import Connection.Proofs.ToyComplete
import Connection.Proofs.ToyRunComplete
import Connection.Proofs.ToyAdmin
import Connection.Proofs.ToyG3
open Aeneas Aeneas.Std Result PrivacyCash.Model

/-! # The example code runs, as the review files state them (not for review)

The statements of `NonVacuityStatements.lean` and `Findings.lean`, with the hypotheses bundled
(`Hypotheses.lean`), proved from the example code runs (`Proofs/Toy*.lean`). -/

namespace Connection.Toy
open zkcash_core

/-- A code run of one program instruction: `step` accepts it, with positive rent. -/
theorem accepts_of_run_single {d : Deployment} {s s' : State} {txEnv : TxEnv}
    {ix : Instruction} {em : List CommitmentData} (h : Run d s [.program txEnv ix em] s') :
    Accepts d s txEnv ix ∧ txEnv.RentPositive := by
  cases h with
  | program hstep hpos _ => exact ⟨⟨_, _, hstep⟩, hpos⟩

section
attribute [local instance] toyPoseidon toySpecSha

attribute [local instance] toySpecGroups toySpecG1Group toySpecG1Module toySpecGTGroup toySpecPairing
  toySpecDeployment in
theorem examples_connection_nonvacuous :
    ∃ (s₀ sₙ : CodeModel.State) (steps : List RunStep),
      RunSoundHypotheses toyD toyRent toyC s₀ steps sₙ
      ∧ Initialized toyD sₙ
      ∧ ∀ (params : Spec.InitParams) (specRun : Spec.Run (Spec.initWorld params)),
          specRun.IsSpecRunOf toyD toyRent steps → specRun.txs.length = 2
          ∧ ∃ wit : ℕ → Spec.Witness,
            (∀ j (h : j < specRun.txs.length), Spec.RelationS specRun.txs[j].pubInputs (wit j))
            ∧ (wit 1).inAmt 0 ≠ 0 ∧ Spec.openedPos wit 1 0 = 0
            ∧ (wit 1).inNote 0 = Spec.leafNote wit 0 := by
  obtain ⟨s₀, sₙ, steps, laws, gen, run, ns, hashes, ta, nc, sr, hi, hlen, wit, hw, h1, h2, h3⟩ :=
    toy_spend_nonvacuous
  refine ⟨s₀, sₙ, steps,
    { notSystem := ns, laws := laws, hashes := hashes, everyTxAssumptions := ta, sameRent := sr,
      genesis := gen, codeRun := run, noCollision := nc }, hi, ?_⟩
  intro params r hr
  have htx := hr.txs_eq
  refine ⟨by rw [htx]; exact hlen, wit, fun j hj => ?_, h1, h2, h3⟩
  rw [List.getElem_of_eq htx hj]
  exact hw j _

theorem examples_transact_sound_nonvacuous :
    ∃ (d : CodeModel.Deployment) (rent : Nat → U64)
      (C : CodeModel.AltBn128Contracts d.crypto.altBn128 Unit Unit Unit),
      (∃ (tx : TransactTx) (sysvarRent : Option (Nat → U64)) (s : CodeModel.State),
        TransactSoundHypotheses d rent C tx sysvarRent s
        ∧ Accepts d s (tx.env sysvarRent) tx.instruction ∧ tx.args.extAmount.val > 0)
      ∧ (∃ (tx : TransactTx) (sysvarRent : Option (Nat → U64)) (s : CodeModel.State),
        TransactSoundHypotheses d rent C tx sysvarRent s
        ∧ Accepts d s (tx.env sysvarRent) tx.instruction ∧ tx.args.extAmount.val < 0) := by
  obtain ⟨d, rent, C, laws, ns, hashes, ⟨s, _, tx, sr, _, reach, run, pos, ta, nc, same⟩,
    ⟨s', _, tx', sr', _, reach', run', pos', ta', nc', same'⟩⟩ := toy_transact_nonvacuous
  obtain ⟨acc, hrp⟩ := accepts_of_run_single run
  obtain ⟨acc', _⟩ := accepts_of_run_single run'
  have rentPositive := rentIsPositive_of_sameRent hrp same
  exact ⟨d, rent, C,
    ⟨tx, sr, s,
      { notSystem := ns, laws := laws, hashes := hashes, rentPositive := rentPositive,
        txAssumptions := ta, sameRent := same, reachable := reach, noCollision := nc },
      acc, pos⟩,
    ⟨tx', sr', s',
      { notSystem := ns, laws := laws, hashes := hashes, rentPositive := rentPositive,
        txAssumptions := ta', sameRent := same', reachable := reach', noCollision := nc' },
      acc', pos'⟩⟩

/-- `TransactCompleteHypotheses` for a `transact` instruction with the deposit's accounts, in the
    chain state right after `initialize`. -/
theorem toyCompleteHypotheses (h64 : Usize.max = 2 ^ 64 - 1) {s : State} {tx : TransactTx}
    (hrun : Run toyD toyS0 [.program toyTx (.initialize toyInitA) []] s)
    (hi : Initialized toyD s) (hp : PdasOnlyByProgram toyD s) (hs : SignerIsPlain s tx.accounts)
    (listed : AccountsListed toyD tx.accounts tx.args.proof)
    (nc : ¬ AddressCollision toyD {tx.args.proof}) :
    TransactCompleteHypotheses toyD toyRent toyC tx toyTx.minimumBalance s :=
  { notSystem := toyProgramNotSystem, laws := toyLaws, hashes := toyHashesAgree,
    crypto := toyCryptoSucceeds, runtime := toyRuntime h64, pdas := hp, sameRent := rfl,
    signerPlain := hs, initialized := hi, reachable := ⟨_, _, toyGenesis, hrun⟩,
    accounts := listed, noCollision := nc }

theorem examples_transact_complete_nonvacuous (h64 : Usize.max = 2 ^ 64 - 1) :
    ∃ s : CodeModel.State,
      TransactCompleteHypotheses toyD toyRent toyC depTx toyTx.minimumBalance s
      ∧ depTx.args.extAmount.val ≠ 0 ∧ depTx.args.proof.proof_a.val ≠ List.replicate 64 0#u8
      ∧ SpecAllows (d := toyD) toyC toyRent s depTx := by
  obtain ⟨s, hrun, hi, hp, hs, pre, _, _⟩ := toy_complete_examples
  exact ⟨s, toyCompleteHypotheses h64 hrun hi hp hs (depA_listed _ _)
    (noCollision_of_free (toy_collisionFree _ _)), by simp, alpha_ne_zeros, pre⟩

theorem examples_transact_complete_fails_for_internal_transfer (h64 : Usize.max = 2 ^ 64 - 1) :
    ∃ s : CodeModel.State,
      TransactCompleteHypotheses toyD toyRent toyC l1Tx toyTx.minimumBalance s
      ∧ l1Tx.args.proof.proof_a.val ≠ List.replicate 64 0#u8
      ∧ SpecAllows (d := toyD) toyC toyRent s l1Tx
      ∧ ¬ Accepts toyD s (l1Tx.env toyTx.minimumBalance) l1Tx.instruction := by
  obtain ⟨s, hrun, hi, hp, hs, _, _, pre⟩ := toy_complete_examples
  exact ⟨s, toyCompleteHypotheses h64 hrun hi hp hs (depA_listed _ _)
    (noCollision_of_free (toy_collisionFree _ _)), alpha_ne_zeros, pre,
    fun hacc => accepts_ext_ne_zero hacc rfl⟩

theorem examples_transact_complete_fails_for_zero_proof_a (h64 : Usize.max = 2 ^ 64 - 1) :
    ∃ s : CodeModel.State,
      TransactCompleteHypotheses toyD toyRent toyC a0Tx toyTx.minimumBalance s
      ∧ a0Tx.args.extAmount.val ≠ 0
      ∧ SpecAllows (d := toyD) toyC toyRent s a0Tx
      ∧ ¬ Accepts toyD s (a0Tx.env toyTx.minimumBalance) a0Tx.instruction := by
  obtain ⟨s, hrun, hi, hp, hs, _, pre, _⟩ := toy_complete_examples
  exact ⟨s, toyCompleteHypotheses h64 hrun hi hp hs (depA_listed _ _)
    (noCollision_of_free (toy_collisionFree _ _)), by simp, pre,
    fun hacc => accepts_proof_a_ne_zero hacc (by simp [toyProof, zeros64, Std.Array.repeat_val])⟩

theorem examples_run_complete_nonvacuous (h64 : Usize.max = 2 ^ 64 - 1) :
    ∃ (params : Spec.InitParams) (r : SpecRun toyC params),
      RunCompleteHypotheses toyD toyRent toyC params r
      ∧ (∀ tx ∈ r.txs, tx.extAmt ≠ 0)
      ∧ (∀ tx ∈ r.txs, tx.π.A ≠ List.replicate 64 0)
      ∧ r.txs = [depInputs] := by
  obtain ⟨params, r, ns, laws, hashes, crypto, runtime, dep, nL1, nA0, nc, htxs⟩ :=
    toy_run_complete_nonvacuous h64
  exact ⟨params, r,
    { notSystem := ns, laws := laws, hashes := hashes, crypto := crypto, runtime := runtime,
      deployment := dep, noCollision := nc },
    nL1, nA0, htxs⟩

end

section
attribute [local instance] toyPoseidon toySpecSha toySpecGroups toySpecG1Group
  toySpecG1Module toySpecGTGroup toySpecPairing toySpecDeployment

theorem examples_donation_nonvacuous :
    ∃ (s₀ sₙ : CodeModel.State) (steps : List RunStep),
      RunSoundHypotheses toyD toyRent toyC s₀ steps sₙ
      ∧ (∃ step ∈ steps, step.event = .env)
      ∧ ∀ (params : Spec.InitParams) (r : Spec.Run (Spec.initWorld params)),
        r.IsSpecRunOf toyD toyRent steps → r.donated = 1 := by
  obtain ⟨s₀, sₙ, steps, gen, run, ns, laws, hashes, ta, nc, sr, henv, hdon⟩ :=
    toy_donation_nonvacuous
  exact ⟨s₀, sₙ, steps,
    { notSystem := ns, laws := laws, hashes := hashes, everyTxAssumptions := ta, sameRent := sr,
      genesis := gen, codeRun := run, noCollision := nc }, henv, hdon⟩

theorem examples_admin_change_nonvacuous :
    ∃ (s₀ sₙ : CodeModel.State) (steps : List RunStep),
      RunSoundHypotheses toyD toyRent toyC s₀ steps sₙ
      ∧ Initialized toyD sₙ
      ∧ ∀ (params : Spec.InitParams) (r : Spec.Run (Spec.initWorld params)),
        r.IsSpecRunOf toyD toyRent steps →
          r.adminChangesUpTo r.txs.length ≠ [] := by
  obtain ⟨s₀, sₙ, steps, gen, run, ns, laws, hashes, ta, nc, sr, hi, hadm⟩ :=
    toy_admin_change_nonvacuous
  exact ⟨s₀, sₙ, steps,
    { notSystem := ns, laws := laws, hashes := hashes, everyTxAssumptions := ta, sameRent := sr,
      genesis := gen, codeRun := run, noCollision := nc }, hi, hadm⟩

theorem examples_liveness_code_nonvacuous (h64 : Usize.max = 2 ^ 64 - 1) :
    ∃ (s : CodeModel.State)
      (params : Spec.InitParams) (r : Spec.Run (Spec.initWorld params))
      (wit : ℕ → Spec.Witness),
      LivenessCodeHypotheses toyD toyRent toyC s
      ∧ toWorld? toyD toyRent s = some r.final
      ∧ r.WitnessesFor wit
      ∧ ∀ payout feeAmount : ℕ,
        Spec.Goals.WithdrawalWay r.final.state.config 2 payout feeAmount →
        ∃ (tx : TransactTx) (sysvarRent : Option (Nat → U64)) (witness : Spec.Witness) (k : ℕ)
          (inputs : Spec.TxInputs),
          toInputs? tx = some inputs
          ∧ ReachesProgram toyD s tx.accounts tx.args.proof ∧ SameRent toyRent sysvarRent
          ∧ tx.args.extAmount.val ≠ 0 ∧ tx.args.proof.proof_a.val ≠ List.replicate 64 0#u8
          ∧ Spec.HonestSpend r wit inputs witness k
          ∧ Spec.LimitsNotHit r.final inputs
          ∧ witness.inAmt 0 ≠ 0
          ∧ witness.inAmt 0 + witness.inAmt 1 = ((2 : ℕ) : Spec.F)
          ∧ inputs.extAmt = -(payout : ℤ) ∧ inputs.f = feeAmount
          ∧ Accepts toyD s (tx.env sysvarRent) tx.instruction := by
  obtain ⟨s, params, r, wit, reach, ns, laws, hashes, crypto, runtime, pdas, hi, hfin, hwit, hway⟩ :=
    toy_G3_code_nonvacuous h64
  have ⟨_, _, hgen, hrun⟩ := reach
  have wf := wf_reachable hgen hrun ns hashes
  refine ⟨s, params, r, wit,
    { notSystem := ns, laws := laws, hashes := hashes, crypto := crypto, runtime := runtime,
      pdas := pdas, reachable := reach, initialized := hi },
    by rw [toWorld?_of_initialized toyRent wf hi, hfin], hwit, fun payout feeAmount hw => ?_⟩
  obtain ⟨tx, sr, witness, k, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hacc⟩ :=
    hway payout feeAmount hw
  obtain ⟨s', em, hst⟩ := hacc
  obtain ⟨-, hcan⟩ := transact_maps wf hst
  exact ⟨tx, sr, witness, k, toInputs tx, toInputs?_of_canonical tx hcan, h1, h2, h3, h4, h5, h6,
    h7, h8, h9, h10, ⟨s', em, hst⟩⟩

end


end Connection.Toy
