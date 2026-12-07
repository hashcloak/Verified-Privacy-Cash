import Connection.Proofs.Run
open Aeneas Aeneas.Std Result PrivacyCash.Model

/-! # Proofs: admin instructions and outside actions are allowed steps

NOT FOR REVIEW: `run_sound` and `run_complete_except_L1_A0`
(`Connection/ConnectionTheorems.lean`) state `MappedStep.AllowedBetweenTransacts` for every step
of a code run after its `initialize` instruction other than its `transact` instructions. Here,
one lemma for each kind of such step, and one for a whole code run (`others_allowed`). -/

namespace Connection

variable [Spec.PoseidonHashes] [Spec.Sha]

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

/-- **Along a code run from an initialized, well-formed state, every step is accepted from and
    leads to an initialized, well-formed state.** `initialize` cannot run again. -/
theorem along_initialized {d : Deployment} (hpid : d.programId ≠ systemProgram)
    (hashes : HashesAgree d) {s s' : State} {steps : List RunStep} (hrun : CodeRun d s steps s') :
    WellFormed d s → Initialized d s →
      ∀ x ∈ steps, (WellFormed d x.before ∧ Initialized d x.before) ∧
        (WellFormed d x.after ∧ Initialized d x.after) ∧ EventStep d x.before x.event x.after := by
  induction hrun with
  | nil => intro _ _ x hx; cases hx
  | @cons s₀ s₁ sₙ ev rest he _ ih =>
    intro wf hi
    -- the first step keeps the state well-formed and initialized
    have next : WellFormed d s₁ ∧ Initialized d s₁ := by
      cases ev with
      | env => exact ⟨wf_envStep wf he, env_initialized he hi⟩
      | program tx ix em =>
        obtain ⟨hstep, -⟩ := he
        refine ⟨wf_step hashes.poseidon_canonical hashes.zeroBytes_canonical wf hstep, ?_⟩
        cases ix with
        | «initialize» a => exact (initialized_no_initialize hpid hi hstep).elim
        | updateDepositLimit a l =>
          obtain ⟨s₂, h1, h2⟩ := PrivacyCash.Model.Except.bind_ok hstep
          cases h2
          exact (udl_between (rent := fun _ => 0#u64) wf hi h1).1
        | updateGlobalConfig a dep wd m =>
          obtain ⟨s₂, h1, h2⟩ := PrivacyCash.Model.Except.bind_ok hstep
          cases h2
          exact (ugc_between (rent := fun _ => 0#u64) wf hi h1).1
        | transact a proof ext fee out1 out2 => exact transact_initialized wf hi hstep
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨⟨wf, hi⟩, next, he⟩
    · exact ih next.1 next.2 x hx

/-- **In a code run from an initialized state, every step other than a `transact` instruction is
    allowed.** -/
theorem others_allowed {d : Deployment} {rent : Nat → U64} (hpid : d.programId ≠ systemProgram)
    (hashes : HashesAgree d) {s s' : State} {steps : List RunStep} (hrun : CodeRun d s steps s')
    (wf : WellFormed d s) (hi : Initialized d s) :
    ∀ x ∈ steps, x.asTransact? = none → (toMappedStep d rent x).AllowedBetweenTransacts := by
  intro x hx hnt
  obtain ⟨⟨wfb, hib⟩, -, hev⟩ := along_initialized hpid hashes hrun wf hi x hx
  rcases x with ⟨b, ev, af⟩
  cases ev with
  | env => exact outsideAction_allowed hib hev
  | program tx ix em =>
    obtain ⟨hstep, -⟩ := hev
    cases ix with
    | «initialize» a => exact (initialized_no_initialize hpid hib hstep).elim
    | updateDepositLimit a l => exact updateDepositLimit_allowed wfb hib hstep
    | updateGlobalConfig a dep wd m => exact updateGlobalConfig_allowed wfb hib hstep
    | transact a proof ext fee out1 out2 => simp [RunStep.asTransact?] at hnt

end Connection
