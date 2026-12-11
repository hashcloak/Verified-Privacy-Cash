import Connection.Proofs.Records
import Connection.Proofs.ToySpend
open Aeneas Aeneas.Std Result PrivacyCash.Model

/-! # An example code run with an outside action: a donation to the pool (not for review)

Genesis, `initialize`, an outside action (`EnvStep`) that sends 1 lamport to the pool, then the
deposit of 2 lamports of `Connection/Proofs/ToyRun.lean` (from a pool holding 2 lamports instead
of 1). Every hypothesis of `run_sound` holds, and every spec run of the code run counts the
lamport as donated: `r.donated = 1` (`toy_donation_nonvacuous`). So the `.env` case of
`run_sound` is exercised, from `EnvStep` to the spec's `poolGains` and `Run.donated`. -/

namespace Connection.Example
open zkcash_core
attribute [local instance] poseidon specSha specGroups specG1Group
  specG1Module specGTGroup specPairing specDeployment

/-- **A donation is an outside action**: from a state where the pool holds 1 lamport and no
    account outside the program holds program data, raising the pool to 2 lamports is an
    `EnvStep`. -/
theorem toy_donation_env {s₁ : State} {token : admin.TreeTokenAccount}
    (hK : s₁ tokenA = ⟨1#u64, deployment.programId, .treeToken token⟩)
    (hnp : ∀ k, (s₁ k).owner ≠ deployment.programId → (s₁ k).data.isProgramData = false) :
    EnvStep deployment.programId s₁ (s₁.set tokenA ⟨2#u64, deployment.programId, .treeToken token⟩) := by
  intro k
  by_cases hk : k = tokenA
  · subst hk
    rw [State.set_same, hK]
    exact ⟨fun _ => ⟨rfl, rfl, by simp⟩, fun h => absurd rfl h⟩
  · rw [State.set_other _ _ hk]
    exact ⟨fun h => ⟨h, rfl, le_refl _⟩, hnp k⟩

/-- **The hypotheses of `run_sound` hold with a donation inside the run.** The code run
    `initialize`, a donation of 1 lamport to the pool, deposit satisfies every hypothesis of
    `run_sound` and initializes the pool, and every spec run of it counts 1 lamport as donated. -/
theorem toy_donation_nonvacuous :
    ∃ (s₀ s : State) (steps : List RunStep),
      Genesis deployment.programId s₀ ∧ CodeRun deployment s₀ steps s ∧ ProgramNotSystem deployment ∧
      PairingLaws contracts.e ∧ HashesAgree deployment ∧
      TransactAssumptionsInRun deployment steps ∧
      ¬ AddressCollision deployment (proofsIn steps) ∧
      SameRentInRun rent steps ∧ (∃ step ∈ steps, step.event = .env) ∧ Initialized deployment s ∧
      ∀ (params : Spec.InitParams) (r : Spec.Run (Spec.initWorld params)),
        r.IsSpecRunOf deployment rent steps → r.donated = 1 := by
  obtain ⟨s₁, tree, token, config, hinit, hT, hK, hC, hP, hO, hshape, hroots, hsubs, hT0, hTn, hTb, hTm,
    hkb, hcb, hdr, hwr, hmr⟩ := toy_init_ok
  have hpid : deployment.programId ≠ systemProgram := by unfold deployment; decide +kernel
  obtain ⟨-, g2, -, g4, -, g6, -⟩ := addr_facts
  have h1 : step deployment toyS0 txEnv (.initialize toyInitA) = .ok (s₁, []) := by
    show (do let s' ← execInitialize deployment toyS0 txEnv toyInitA; pure (s', [])) = _
    rw [hinit]; rfl
  -- the donation
  have hnp : ∀ k, (s₁ k).owner ≠ deployment.programId → (s₁ k).data.isProgramData = false := by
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
  set s₁d := s₁.set tokenA ⟨2#u64, deployment.programId, .treeToken token⟩ with hs₁d
  have henv : EnvStep deployment.programId s₁ s₁d := toy_donation_env hK hnp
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
  -- the pool stays initialized
  obtain ⟨hi₁, -⟩ := init_between (rent := rent) (singleton_pdas_distinct_of _ _ _ toy_fixed_addresses)
    hpid rfl (toyTx_rentPositive _ rfl) (fun k h => toyGenesis k h.1) toyHashesAgree.zeroBytes_agree hinit
  have wf₁d := wf_reachable toyGenesis (.program h1 toyTx_rentPositive (.env henv (.nil _))) hpid
    toyHashesAgree
  have hi₂ := transact_initialized wf₁d (env_initialized henv hi₁) h2
  refine ⟨toyS0, s₂, _, toyGenesis, .program h1 toyTx_rentPositive (.env henv (.program h2 toyTx_rentPositive (.nil _))), toyProgramNotSystem, toyLaws,
    toyHashesAgree, RunFacts.toAssumptions ⟨toy_fixed_addresses, ?_⟩,
    toy_noCollision _ (by
      intro tx a proof ext fee out1 out2 em hm
      simp only [eventsOf, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h <;> cases h; simp), SameRentInRun.of_events ?_, ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), rfl⟩, hi₂, ?_⟩
  · intro tx ix em hm
    simp only [eventsOf, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hev | hev | hev <;> cases hev
    · trivial
    · exact ⟨depAssumptions, depAddressesDiffer⟩
  · intro tx ix em hm
    simp only [eventsOf, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h <;> cases h <;> rfl
  · intro params r hr
    have htxs : r.txs = _ := hr.txs_eq
    have hpool : params.pool = _ := deployment_pool hr.deployment
    have hrent : params.rentExemptMin = _ := deployment_rentExemptMin hr.deployment
    -- the spec sees the pool's balance before the deposit: 2 lamports
    -- the deposit is step 2, after the donation
    have h0 : (r.updatedValues 0).balances (toPubkey deployment.poolAddress) = s₁d.lamports deployment.poolAddress := by
      rw [hr.updatedValues_eq s₂ 0 (by rw [htxs]; exact Nat.zero_lt_one)]
      show s₁d.lamports (fromPubkey (toPubkey deployment.poolAddress)) = _
      rw [fromPubkey_toPubkey]
    have hb : s₁d.lamports deployment.poolAddress = 2 := by
      unfold PrivacyCash.Model.State.lamports
      rw [show deployment.poolAddress = tokenA from rfl, hs₁d, State.set_same]; rfl
    rw [hb] at h0
    have hlen : r.txs.length = 1 := by rw [htxs]; rfl
    -- the spec's start world has the pool at its rent, 1 lamport
    unfold Spec.Run.donated Spec.Run.donations
    rw [hlen, Finset.sum_range_one, r.start]
    simp only [Spec.World.poolBalance, Spec.initWorld, Function.update_self]
    rw [← hpool] at h0
    rw [h0, hrent]; rfl

end Connection.Example
