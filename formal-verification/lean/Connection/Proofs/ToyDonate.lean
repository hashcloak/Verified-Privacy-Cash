import Connection.Proofs.ToySpend
open Aeneas Aeneas.Std Result PrivacyCash.Model

/-! # An example code run with an outside action: a donation to the pool (not for review)

Genesis, `initialize`, an outside action (`EnvStep`) that sends 1 lamport to the pool, then the
deposit of 2 lamports of `Connection/Proofs/ToyRun.lean` (from a pool holding 2 lamports instead
of 1). Every hypothesis of `run_connection` holds, and every spec run of the code run counts the
lamport as donated: `r.donated = 1` (`toy_donation_nonvacuous`). So the `.env` case of
`run_connection` is exercised, from `EnvStep` to the spec's `poolGains` and `Run.donated`. -/

namespace Connection.Toy
open zkcash_core
attribute [local instance] toyPoseidon toySpecSha toySpecGroups toySpecG1Group
  toySpecG1Module toySpecGTGroup toySpecPairing toySpecDeployment

/-- **A donation is an outside action**: from a state where the pool holds 1 lamport and no
    account outside the program holds program data, raising the pool to 2 lamports is an
    `EnvStep`. -/
theorem toy_donation_env {s₁ : State} {token : admin.TreeTokenAccount}
    (hK : s₁ tokenA = ⟨1#u64, toyD.programId, .treeToken token⟩)
    (hnp : ∀ k, (s₁ k).owner ≠ toyD.programId → (s₁ k).data.isProgramData = false) :
    EnvStep toyD.programId s₁ (s₁.set tokenA ⟨2#u64, toyD.programId, .treeToken token⟩) := by
  intro k
  by_cases hk : k = tokenA
  · subst hk
    rw [State.set_same, hK]
    exact ⟨fun _ => ⟨rfl, rfl, by simp⟩, fun h => absurd rfl h⟩
  · rw [State.set_other _ _ hk]
    exact ⟨fun h => ⟨h, rfl, le_refl _⟩, hnp k⟩

/-- **The hypotheses of `run_connection` hold with a donation inside the run.** The code run
    `initialize`, a donation of 1 lamport to the pool, deposit satisfies every hypothesis of
    `run_connection`, and every spec run of it counts 1 lamport as donated. -/
theorem toy_donation_nonvacuous :
    ∃ (s₀ s : State) (steps : List RunStep),
      Genesis toyD.programId s₀ ∧ CodeRun toyD s₀ steps s ∧ ProgramNotSystem toyD ∧
      PairingLaws toyC.e ∧ HashesAgree toyD ∧
      TransactAssumptionsInRun toyD steps ∧
      ¬ AddressCollision toyD (proofsIn steps) ∧
      SameRentInRun toyRent steps ∧ (∃ step ∈ steps, step.event = .env) ∧
      ∀ (params : Spec.InitParams) (r : Spec.Run (Spec.initWorld params)), toSpecRunData toyD toyRent steps s = some r.data → r.donated = 1 := by
  obtain ⟨s₁, tree, token, config, hinit, hT, hK, hC, hP, hO, hshape, hroots, hsubs, hT0, hTn, hTb, hTm,
    hkb, hcb, hdr, hwr, hmr⟩ := toy_init_ok
  have hpid : toyD.programId ≠ systemProgram := by unfold toyD; decide +kernel
  obtain ⟨-, g2, -, g4, -, g6, -⟩ := addr_facts
  have h1 : step toyD toyS0 toyTx (.initialize toyInitA) = .ok (s₁, []) := by
    show (do let s' ← execInitialize toyD toyS0 toyTx toyInitA; pure (s', [])) = _
    rw [hinit]; rfl
  -- the donation
  have hnp : ∀ k, (s₁ k).owner ≠ toyD.programId → (s₁ k).data.isProgramData = false := by
    intro k hk
    by_cases e1 : k = treeA
    · subst e1; rw [hT] at hk; exact absurd rfl hk
    by_cases e2 : k = tokenA
    · subst e2; rw [hK] at hk; exact absurd rfl hk
    by_cases e3 : k = configA
    · subst e3; rw [hC] at hk; exact absurd rfl hk
    by_cases e4 : k = pk 1#u8
    · subst e4; rw [hP]; rfl
    rw [hO k e1 e2 e3 e4]; unfold toyS0; rw [if_neg e4]; rfl
  set s₁d := s₁.set tokenA ⟨2#u64, toyD.programId, .treeToken token⟩ with hs₁d
  have henv : EnvStep toyD.programId s₁ s₁d := toy_donation_env hK hnp
  -- the deposit, from the state after the donation
  have hO₁ : ∀ k, k ≠ treeA → k ≠ tokenA → k ≠ configA → k ≠ pk 1#u8 → s₁d k = toyS0 k :=
    fun k e1 e2 e3 e4 => by rw [hs₁d, State.set_other _ _ e2]; exact hO k e1 e2 e3 e4
  obtain ⟨s₂, e₂, -, h2, -⟩ := toy_deposit_ok_pool s₁d tree token config 2#u64 4#u64 (by simp) (by simp)
    (by rw [hs₁d, State.set_other _ _ g4]; exact hT)
    (by rw [hs₁d, State.set_same])
    (by rw [hs₁d, State.set_other _ _ (Ne.symm g6)]; exact hC)
    (by rw [hs₁d, State.set_other _ _ (Ne.symm g2)]; exact hP) hO₁
    hshape hroots hsubs hT0 hTn hTb (hTm ▸ default_limit_ge2) hkb hcb hdr hwr hmr
  -- the facts the deposit needs, from the toy deposit after `initialize`
  obtain ⟨-, -, -, -, -, -, -, -, depAssumptions, depAddressesDiffer, -⟩ := toy_run
  refine ⟨toyS0, s₂, _, toyGenesis, .program h1 toyTx_rentPositive (.env henv (.program h2 toyTx_rentPositive (.nil _))), toyProgramNotSystem, toyLaws,
    toyHashesAgree, RunFacts.toAssumptions ⟨toy_fixed_addresses, ?_⟩,
    toy_noCollision _ (by
      intro tx a proof ext fee out1 out2 em hm
      simp only [eventsOf, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h <;> cases h; simp), SameRentInRun.of_events ?_, ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), rfl⟩, ?_⟩
  · intro tx ix em hm
    simp only [eventsOf, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hev | hev | hev <;> cases hev
    · trivial
    · exact ⟨depAssumptions, depAddressesDiffer⟩
  · intro tx ix em hm
    simp only [eventsOf, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h <;> cases h <;> rfl
  · intro params r hr
    have htxs : r.txs = _ := txs_of_toSpecRunData hr
    have hpool : params.pool = _ := (pool_of_toSpecRunData hr).1
    have hrent : params.rentExemptMin = _ := (pool_of_toSpecRunData hr).2
    -- the spec sees the pool's balance before the deposit: 2 lamports
    -- the deposit is step 2, after the donation
    have h0 : (r.updatedValues 0).balances (toPubkey toyD.poolAddress) = s₁d.lamports toyD.poolAddress := by
      rw [show r.updatedValues 0 = _ from updatedValues_of_toSpecRunData hr 0]
      show s₁d.lamports (fromPubkey (toPubkey toyD.poolAddress)) = _
      rw [fromPubkey_toPubkey]
    have hb : s₁d.lamports toyD.poolAddress = 2 := by
      unfold PrivacyCash.Model.State.lamports
      rw [show toyD.poolAddress = tokenA from rfl, hs₁d, State.set_same]; rfl
    rw [hb] at h0
    have hlen : r.txs.length = 1 := by rw [htxs]; rfl
    -- the spec's start world has the pool at its rent, 1 lamport
    unfold Spec.Run.donated Spec.Run.donations
    rw [hlen, Finset.sum_range_one, r.start]
    simp only [Spec.World.poolBalance, Spec.initWorld, Function.update_self]
    rw [← hpool] at h0
    rw [h0, hrent]; rfl

end Connection.Toy
