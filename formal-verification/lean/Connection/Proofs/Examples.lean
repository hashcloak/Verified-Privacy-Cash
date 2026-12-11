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

namespace Connection.Example
open zkcash_core

/-- A code run of one program instruction: `step` accepts it, with positive rent. -/
theorem accepts_of_run_single {d : Deployment} {s s' : State} {txEnv : TxEnv}
    {ix : Instruction} {em : List CommitmentData} (h : Run d s [.program txEnv ix em] s') :
    Accepts d s txEnv ix ∧ txEnv.RentPositive := by
  cases h with
  | program hstep hpos _ => exact ⟨⟨_, _, hstep⟩, hpos⟩

/-- The example's `Rent` sysvar, as the runtime gives it to every instruction. -/
abbrev sysvarRent : Option (Nat → U64) := txEnv.minimumBalance

section
attribute [local instance] poseidon specSha

attribute [local instance] specGroups specG1Group specG1Module specGTGroup specPairing
  specDeployment in
theorem examples_connection_nonvacuous :
    ∃ (s₀ sₙ : CodeModel.State) (steps : List RunStep),
      ProgramNotSystem deployment ∧ PairingLaws contracts.e ∧ HashesAgree deployment
      ∧ RunSoundHypotheses deployment rent contracts s₀ steps sₙ
      ∧ ¬ AddressCollision deployment (proofsIn steps)
      ∧ Initialized deployment sₙ
      ∧ ∃ (params : Spec.InitParams) (specRun : Spec.Run (Spec.initWorld params)),
          specRun.IsSpecRunOf deployment rent steps ∧ specRun.txs.length = 2
          ∧ ∃ wit : ℕ → Spec.Witness,
            (∀ j (h : j < specRun.txs.length), Spec.RelationS specRun.txs[j].pubInputs (wit j))
            ∧ (wit 1).inAmt 0 ≠ 0 ∧ Spec.openedPos wit 1 0 = 0
            ∧ (wit 1).inNote 0 = Spec.leafNote wit 0 := by
  obtain ⟨s₀, sₙ, steps, laws, gen, run, ns, hashes, ta, nc, sr, hi, hlen, wit, hw, h1, h2, h3⟩ :=
    toy_spend_nonvacuous
  refine ⟨s₀, sₙ, steps,
    ns, laws, hashes,
    { everyTxAssumptions := ta, sameRent := sr,
      genesis := gen, codeRun := run }, nc, hi, ?_⟩
  -- the code run has a spec run (`run_sound`, via `mapped_satisfies`)
  obtain ⟨params, r, hr, -⟩ := mapped_satisfies gen run ns contracts laws hashes
    (RunFacts.of_assumptions ta nc) sr.events hi (fun _ _ => True) (fun _ _ => trivial)
  have htx := hr.txs_eq
  refine ⟨params, r, hr, by rw [htx]; exact hlen, wit, fun j hj => ?_, h1, h2, h3⟩
  rw [List.getElem_of_eq htx hj]
  exact hw j _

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

theorem examples_transact_sound_nonvacuous :
    ∃ (d : CodeModel.Deployment) (rent : Nat → U64)
      (C : CodeModel.AltBn128Contracts d.crypto.altBn128 Unit Unit Unit),
      (∃ (tx : TransactTx) (sysvarRent : Option (Nat → U64)) (s : CodeModel.State),
        ProgramNotSystem d ∧ PairingLaws C.e ∧ HashesAgree d
        ∧ TransactSoundHypotheses d rent C tx sysvarRent s
        ∧ ¬ AddressCollision d {tx.args.proof}
        ∧ Accepts d s (tx.env sysvarRent) tx.instruction ∧ tx.args.extAmount.val > 0)
      ∧ (∃ (tx : TransactTx) (sysvarRent : Option (Nat → U64)) (s : CodeModel.State),
        ProgramNotSystem d ∧ PairingLaws C.e ∧ HashesAgree d
        ∧ TransactSoundHypotheses d rent C tx sysvarRent s
        ∧ ¬ AddressCollision d {tx.args.proof}
        ∧ Accepts d s (tx.env sysvarRent) tx.instruction ∧ tx.args.extAmount.val < 0
        ∧ ∃ inputs, toInputs? tx = some inputs ∧ Spec.Goals.ExtDataWellFormed inputs) := by
  obtain ⟨d, rent, C, laws, ns, hashes, ⟨s, _, tx, sr, _, reach, run, pos, ta, nc, same⟩,
    ⟨s', _, tx', sr', _, reach', run', pos', ta', nc', same'⟩⟩ := toy_transact_nonvacuous
  obtain ⟨acc, hrp⟩ := accepts_of_run_single run
  obtain ⟨acc', _⟩ := accepts_of_run_single run'
  have rentPositive := rentIsPositive_of_sameRent hrp same
  have hyps' : TransactSoundHypotheses d rent C tx' sr' s' :=
    { rentPositive := rentPositive, txAssumptions := ta', sameRent := same', reachable := reach' }
  exact ⟨d, rent, C,
    ⟨tx, sr, s,
      ns, laws, hashes,
      { rentPositive := rentPositive,
        txAssumptions := ta, sameRent := same, reachable := reach },
      nc, acc, pos⟩,
    ⟨tx', sr', s', ns, laws, hashes, hyps', nc', acc', pos',
      extDataWellFormed_of_accepts ns laws hashes hyps' nc' acc'⟩⟩

/-- `TransactCompleteHypotheses` for a `transact` instruction with the deposit's accounts, in the
    chain state right after `initialize`. -/
theorem toyCompleteHypotheses (h64 : Usize.max = 2 ^ 64 - 1) {s : State} {tx : TransactTx}
    (hrun : Run deployment toyS0 [.program txEnv (.initialize toyInitA) []] s)
    (hi : Initialized deployment s) (hp : PdasOnlyByProgram deployment s) (hs : SignerIsPlain s tx.accounts)
    (listed : AccountsListed deployment tx.accounts tx.args.proof) :
    TransactCompleteHypotheses deployment rent contracts tx txEnv.minimumBalance s :=
  { crypto := toyCryptoSucceeds, runtime := toyRuntime h64, pdas := hp, sameRent := rfl,
    signerPlain := hs, initialized := hi, reachable := ⟨_, _, toyGenesis, hrun⟩,
    accounts := listed }

theorem examples_transact_complete_nonvacuous (h64 : Usize.max = 2 ^ 64 - 1) :
    ∃ s : CodeModel.State,
      ProgramNotSystem deployment ∧ PairingLaws contracts.e ∧ HashesAgree deployment
      ∧ TransactCompleteHypotheses deployment rent contracts depTx txEnv.minimumBalance s
      ∧ ¬ AddressCollision deployment {depTx.args.proof}
      ∧ depTx.args.extAmount.val ≠ 0 ∧ depTx.args.proof.proof_a.val ≠ List.replicate 64 0#u8
      ∧ SpecAllows (d := deployment) contracts rent s depTx := by
  obtain ⟨s, hrun, hi, hp, hs, pre, _, _⟩ := toy_complete_examples
  exact ⟨s, toyProgramNotSystem, toyLaws, toyHashesAgree, toyCompleteHypotheses h64 hrun hi hp hs (depA_listed _ _),
    noCollision_of_free (toy_collisionFree _ _), by simp, alpha_ne_zeros, pre⟩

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
  obtain ⟨s, hrun, hi, hp, hs, _, _, pre⟩ := toy_complete_examples
  refine ⟨deployment, rent, contracts, l1Tx, sysvarRent, s, ?_⟩
  have hyp : TransactCompleteHypotheses deployment rent contracts l1Tx sysvarRent s :=
    toyCompleteHypotheses h64 hrun hi hp hs (depA_listed _ _)
  exact ⟨toyProgramNotSystem, toyLaws, toyHashesAgree, hyp, rfl, alpha_ne_zeros, pre,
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
  obtain ⟨s, hrun, hi, hp, hs, _, pre, _⟩ := toy_complete_examples
  refine ⟨deployment, rent, contracts, a0Tx, sysvarRent, s, ?_⟩
  have hyp : TransactCompleteHypotheses deployment rent contracts a0Tx sysvarRent s :=
    toyCompleteHypotheses h64 hrun hi hp hs (depA_listed _ _)
  have hz : a0Tx.args.proof.proof_a.val = List.replicate 64 0#u8 := by
    simp [toyProof, zeros64, Std.Array.repeat_val]
  exact ⟨toyProgramNotSystem, toyLaws, toyHashesAgree, hyp, by simp, hz, pre,
    fun hacc => accepts_proof_a_ne_zero hacc hz⟩

theorem examples_run_complete_nonvacuous (h64 : Usize.max = 2 ^ 64 - 1) :
    ∃ (params : Spec.InitParams) (r : SpecRun contracts params),
      ProgramNotSystem deployment ∧ PairingLaws contracts.e ∧ HashesAgree deployment
      ∧ RunCompleteHypotheses deployment rent contracts params
      ∧ ¬ AddressCollision deployment {proof | ∃ tx ∈ r.txs, fromSpecProof? tx = some proof}
      ∧ (∀ tx ∈ r.txs, tx.extAmt ≠ 0)
      ∧ (∀ tx ∈ r.txs, tx.π.A ≠ List.replicate 64 0)
      ∧ r.txs = [depInputs] := by
  obtain ⟨params, r, ns, laws, hashes, crypto, runtime, dep, nL1, nA0, nc, htxs⟩ :=
    toy_run_complete_nonvacuous h64
  exact ⟨params, r,
    ns, laws, hashes,
    { crypto := crypto, runtime := runtime,
      deployment := dep },
    nc, nL1, nA0, htxs⟩

end

section
attribute [local instance] poseidon specSha specGroups specG1Group
  specG1Module specGTGroup specPairing specDeployment

theorem examples_donation_nonvacuous :
    ∃ (s₀ sₙ : CodeModel.State) (steps : List RunStep),
      ProgramNotSystem deployment ∧ PairingLaws contracts.e ∧ HashesAgree deployment
      ∧ RunSoundHypotheses deployment rent contracts s₀ steps sₙ
      ∧ ¬ AddressCollision deployment (proofsIn steps)
      ∧ (∃ step ∈ steps, step.event = .env)
      ∧ ∃ (params : Spec.InitParams) (r : Spec.Run (Spec.initWorld params)),
        r.IsSpecRunOf deployment rent steps ∧ r.donated = 1 := by
  obtain ⟨s₀, sₙ, steps, gen, run, ns, laws, hashes, ta, nc, sr, henv, hi, hdon⟩ :=
    toy_donation_nonvacuous
  -- the code run has a spec run (`run_sound`, via `mapped_satisfies`)
  obtain ⟨params, r, hr, -⟩ := mapped_satisfies gen run ns contracts laws hashes
    (RunFacts.of_assumptions ta nc) sr.events hi (fun _ _ => True) (fun _ _ => trivial)
  exact ⟨s₀, sₙ, steps,
    ns, laws, hashes,
    { everyTxAssumptions := ta, sameRent := sr,
      genesis := gen, codeRun := run }, nc, henv, params, r, hr, hdon params r hr⟩

theorem examples_admin_change_nonvacuous :
    ∃ (s₀ sₙ : CodeModel.State) (steps : List RunStep),
      ProgramNotSystem deployment ∧ PairingLaws contracts.e ∧ HashesAgree deployment
      ∧ RunSoundHypotheses deployment rent contracts s₀ steps sₙ
      ∧ ¬ AddressCollision deployment (proofsIn steps)
      ∧ Initialized deployment sₙ
      ∧ ∃ (params : Spec.InitParams) (r : Spec.Run (Spec.initWorld params)),
        r.IsSpecRunOf deployment rent steps
        ∧ (∃ ch ∈ r.adminChangesUpTo r.txs.length, ∃ l, ch.action = .depositLimit l)
        ∧ ∃ ch ∈ r.adminChangesUpTo r.txs.length, ∃ d w m, ch.action = .feeSettings d w m := by
  obtain ⟨s₀, sₙ, steps, gen, run, ns, laws, hashes, ta, nc, sr, hi, hadm⟩ :=
    toy_admin_change_nonvacuous
  -- the code run has a spec run (`run_sound`, via `mapped_satisfies`)
  obtain ⟨params, r, hr, -⟩ := mapped_satisfies gen run ns contracts laws hashes
    (RunFacts.of_assumptions ta nc) sr.events hi (fun _ _ => True) (fun _ _ => trivial)
  exact ⟨s₀, sₙ, steps,
    ns, laws, hashes,
    { everyTxAssumptions := ta, sameRent := sr,
      genesis := gen, codeRun := run }, nc, hi, params, r, hr, hadm params r hr⟩

theorem examples_liveness_code_nonvacuous (h64 : Usize.max = 2 ^ 64 - 1) :
    ∃ (s : CodeModel.State)
      (params : Spec.InitParams) (r : Spec.Run (Spec.initWorld params))
      (wit : ℕ → Spec.Witness),
      ProgramNotSystem deployment ∧ PairingLaws contracts.e ∧ HashesAgree deployment
      ∧ toWorld? deployment rent s = some r.final
      ∧ r.WitnessesFor wit
      ∧ ∀ payout feeAmount : ℕ,
        Spec.Goals.WithdrawalWay r.final.state.config 2 payout feeAmount →
        ∃ (tx : TransactTx) (sysvarRent : Option (Nat → U64)) (witness : Spec.Witness) (k : ℕ)
          (inputs : Spec.TxInputs),
          toInputs? tx = some inputs
          ∧ TransactCompleteHypotheses deployment rent contracts tx sysvarRent s
          ∧ tx.args.extAmount.val ≠ 0 ∧ tx.args.proof.proof_a.val ≠ List.replicate 64 0#u8
          ∧ Spec.HonestSpend r wit inputs witness k
          ∧ Spec.LimitsNotHit r.final inputs
          ∧ witness.inAmt 0 ≠ 0
          ∧ witness.inAmt 0 + witness.inAmt 1 = ((2 : ℕ) : Spec.F)
          ∧ inputs.extAmt = -(payout : ℤ) ∧ inputs.f = feeAmount
          ∧ Accepts deployment s (tx.env sysvarRent) tx.instruction := by
  obtain ⟨s, params, r, wit, reach, ns, laws, hashes, crypto, runtime, pdas, hi, hfin, hwit, hway⟩ :=
    toy_G3_code_nonvacuous h64
  have ⟨_, _, hgen, hrun⟩ := reach
  have wf := wf_reachable hgen hrun ns hashes
  refine ⟨s, params, r, wit, ns, laws, hashes,
    by rw [toWorld?_of_initialized rent wf hi, hfin], hwit, fun payout feeAmount hw => ?_⟩
  obtain ⟨tx, sr, witness, k, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hacc⟩ :=
    hway payout feeAmount hw
  obtain ⟨s', em, hst⟩ := hacc
  obtain ⟨-, hcan⟩ := transact_maps wf hst
  exact ⟨tx, sr, witness, k, toInputs tx, toInputs?_of_canonical tx hcan,
    { crypto := crypto, runtime := runtime, pdas := pdas, sameRent := h2,
      signerPlain := h1.2, initialized := hi, reachable := reach, accounts := h1.1 },
    h3, h4, h5, h6, h7, h8, h9, h10, ⟨s', em, hst⟩⟩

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
