import Connection.Proofs.Run
open Aeneas Aeneas.Std Result PrivacyCash.Model

/-! # Proofs: admin instructions and outside actions are allowed steps (`MappedStep.Allowed`)

NOT FOR REVIEW: `run_sound` (`Connection/ConnectionTheorems.lean`) states `MappedStep.Allowed` for
every step of a code run after its `initialize` instruction. Here, one lemma for each kind of
step other than `transact` (which is `transact_sound_pf`). -/

namespace Connection

section
variable [Spec.PoseidonHashes] [Spec.Sha] [Spec.Groups] [AddCommGroup Spec.G1]
  [Module Spec.F Spec.G1] [CommGroup Spec.GT] [Spec.Pairing] [Spec.Deployment]

/-- An accepted `update_deposit_limit` is allowed. -/
theorem updateDepositLimit_allowed {d : Deployment}
    {rent : Nat → U64} {txEnv : TxEnv} {a : UpdateDepositLimitAccounts} {newLimit : U64}
    {s s' : State} {em : List CommitmentData} (wf : WellFormed d s) (hi : Initialized d s)
    (hs : step d s txEnv (.updateDepositLimit a newLimit) = .ok (s', em)) :
    (toMappedStep d rent ⟨s, .program txEnv (.updateDepositLimit a newLimit) em, s'⟩).Allowed := by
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
    (toMappedStep d rent ⟨s, .program txEnv (.updateGlobalConfig a dep wd margin) em, s'⟩).Allowed := by
  obtain ⟨s₁, h1, h2⟩ := PrivacyCash.Model.Except.bind_ok hs
  cases h2
  obtain ⟨-, hw, ha⟩ := ugc_between (rent := rent) wf hi h1
  exact ⟨ha, hw⟩

/-- An outside action after `initialize` is allowed. -/
theorem outsideAction_allowed {d : Deployment}
    {rent : Nat → U64} {s s' : State} (hi : Initialized d s)
    (outside : EnvStep d.programId s s') :
    (toMappedStep d rent ⟨s, .env, s'⟩).Allowed :=
  have ⟨hw, ha⟩ := env_between (rent := rent) outside hi
  ⟨ha, hw⟩

end

end Connection
