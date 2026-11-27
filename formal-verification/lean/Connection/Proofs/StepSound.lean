import Connection.Proofs.Run
open Aeneas Aeneas.Std Result PrivacyCash.Model

/-! # Proofs: admin instructions and outside actions are allowed steps

NOT FOR REVIEW: `run_sound` and `run_complete_except_L1_A0`
(`Connection/ConnectionTheorems.lean`) state `MappedStep.AllowedBetweenTransacts` for every step
of a code run after its `initialize` instruction other than its `transact` instructions. Here,
one lemma for each kind of such step, and one for a whole code run (`others_allowed`). -/

namespace Connection

section
variable [Spec.PoseidonHashes] [Spec.Sha] [Spec.Groups] [AddCommGroup Spec.G1]
  [Module Spec.F Spec.G1] [CommGroup Spec.GT] [Spec.Pairing] [Spec.Deployment]

/-- An accepted `update_deposit_limit` is allowed. -/
theorem updateDepositLimit_allowed {d : Deployment}
    {rent : Nat → U64} {txEnv : TxEnv} {a : UpdateDepositLimitAccounts} {newLimit : U64}
    {s s' : State} {em : List CommitmentData} (wf : WellFormed d s) (hi : Initialized d s)
    (hs : step d s txEnv (.updateDepositLimit a newLimit) = .ok (s', em)) :
    (toMappedStep d rent ⟨s, .program txEnv (.updateDepositLimit a newLimit) em, s'⟩).AllowedBetweenTransacts := by
  obtain ⟨s₁, h1, h2⟩ := PrivacyCash.Model.Except.bind_ok hs
  cases h2
  obtain ⟨-, hw, ha⟩ := udl_between (rent := rent) wf hi h1
  exact ⟨ha, hw⟩

/-- An accepted `update_global_config` is allowed. -/
theorem updateGlobalConfig_allowed {d : Deployment}
    {rent : Nat → U64} {txEnv : TxEnv} {a : UpdateGlobalConfigAccounts}
    {dep wd margin : Option U16} {s s' : State} {em : List CommitmentData}
    (wf : WellFormed d s) (hi : Initialized d s)
    (hs : step d s txEnv (.updateGlobalConfig a dep wd margin) = .ok (s', em)) :
    (toMappedStep d rent ⟨s, .program txEnv (.updateGlobalConfig a dep wd margin) em, s'⟩).AllowedBetweenTransacts := by
  obtain ⟨s₁, h1, h2⟩ := PrivacyCash.Model.Except.bind_ok hs
  cases h2
  obtain ⟨-, hw, ha⟩ := ugc_between (rent := rent) wf hi h1
  exact ⟨ha, hw⟩

/-- An outside action after `initialize` is allowed. -/
theorem outsideAction_allowed {d : Deployment}
    {rent : Nat → U64} {s s' : State} (hi : Initialized d s)
    (outside : EnvStep d.programId s s') :
    (toMappedStep d rent ⟨s, .env, s'⟩).AllowedBetweenTransacts :=
  have ⟨hw, ha⟩ := env_between (rent := rent) outside hi
  ⟨ha, hw⟩

/-- **In a code run from an initialized state, every step other than a `transact` instruction is
    allowed.** Each step keeps the state well-formed and initialized, and `initialize` cannot run
    again. -/
theorem others_allowed {d : Deployment} {rent : Nat → U64} (hpid : d.programId ≠ systemProgram)
    (hashes : HashesAgree d) {s s' : State} {steps : List RunStep} (hrun : CodeRun d s steps s') :
    WellFormed d s → Initialized d s →
      ∀ x ∈ steps, x.asTransact? = none → (toMappedStep d rent x).AllowedBetweenTransacts := by
  induction hrun with
  | nil => intro _ _ x hx; cases hx
  | @cons s₀ s₁ sₙ ev rest he _ ih =>
    intro wf hi
    -- the first step keeps the state well-formed and initialized, and is allowed
    have first : WellFormed d s₁ ∧ Initialized d s₁ ∧
        ((⟨s₀, ev, s₁⟩ : RunStep).asTransact? = none →
          (toMappedStep d rent ⟨s₀, ev, s₁⟩).AllowedBetweenTransacts) := by
      cases ev with
      | env => exact ⟨wf_envStep wf he, env_initialized he hi, fun _ => outsideAction_allowed hi he⟩
      | program tx ix em =>
        obtain ⟨hstep, -⟩ := he
        have wf' := wf_step hashes.poseidon_canonical hashes.zeroBytes_canonical wf hstep
        cases ix with
        | «initialize» a => exact (initialized_no_initialize hpid hi hstep).elim
        | updateDepositLimit a l =>
          obtain ⟨s₂, h1, h2⟩ := PrivacyCash.Model.Except.bind_ok hstep
          cases h2
          exact ⟨wf', (udl_between (rent := rent) wf hi h1).1,
            fun _ => updateDepositLimit_allowed wf hi hstep⟩
        | updateGlobalConfig a dep wd m =>
          obtain ⟨s₂, h1, h2⟩ := PrivacyCash.Model.Except.bind_ok hstep
          cases h2
          exact ⟨wf', (ugc_between (rent := rent) wf hi h1).1,
            fun _ => updateGlobalConfig_allowed wf hi hstep⟩
        | transact a proof ext fee out1 out2 =>
          exact ⟨wf', transact_initialized wf hi hstep,
            fun h => by simp [RunStep.asTransact?] at h⟩
    intro x hx hnt
    rcases List.mem_cons.mp hx with rfl | hx
    · exact first.2.2 hnt
    · exact ih first.1 first.2.1 x hx hnt

end

end Connection
