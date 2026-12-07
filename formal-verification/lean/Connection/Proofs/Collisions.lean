import Connection.Hypotheses
import Connection.Proofs.Basic
open Aeneas Aeneas.Std Result PrivacyCash.Model

/-! # Distinct addresses, inside the proofs (not for review)

The theorems do not assume collision resistance; they end in "… or an address collision occurs"
(`AddressCollision`). Inside the proofs, the
case without a collision gives: these seeds derive distinct addresses (`DistinctAddresses`). -/

namespace Connection

/-- `DistinctAddresses A S`: different seeds in `S` derive different addresses. -/
def DistinctAddresses (A : Addresses) (S : Set (List U8)) : Prop :=
  ∀ s₁ ∈ S, ∀ s₂ ∈ S, A.createProgramAddress s₁ = A.createProgramAddress s₂ → s₁ = s₂

/-- Without a collision among the seeds, their addresses are distinct. -/
theorem distinct_of_noCollision {A : Addresses} {S : Set (List U8)}
    (h : ¬ ∃ s₁ ∈ S, ∃ s₂ ∈ S, PdaCollision A s₁ s₂) : DistinctAddresses A S :=
  fun s₁ h₁ s₂ h₂ e => by
    by_contra hne
    exact h ⟨s₁, h₁, s₂, h₂, hne, e⟩

/-- Distinct addresses: no collision among the seeds. -/
theorem noCollision_of_distinct {A : Addresses} {S : Set (List U8)} (h : DistinctAddresses A S) :
    ¬ ∃ s₁ ∈ S, ∃ s₂ ∈ S, PdaCollision A s₁ s₂ :=
  fun ⟨s₁, h₁, s₂, h₂, hne, e⟩ => hne (h s₁ h₁ s₂ h₂ e)

/-- Distinctness is inherited by a subset of the seeds. -/
theorem DistinctAddresses.mono {A : Addresses} {s t : Set (List U8)} (h : DistinctAddresses A t)
    (hst : s ⊆ t) : DistinctAddresses A s :=
  fun x hx y hy e => h x (hst hx) y (hst hy) e

/-- Different seeds of a distinct set derive different addresses. -/
theorem ne_of_distinct {A : Addresses} {S : Set (List U8)} (h : DistinctAddresses A S)
    {s₁ s₂ : List U8} (h₁ : s₁ ∈ S) (h₂ : s₂ ∈ S) (hne : s₁ ≠ s₂) :
    A.createProgramAddress s₁ ≠ A.createProgramAddress s₂ :=
  fun e => hne (h s₁ h₁ s₂ h₂ e)

/-- The SOL tree, pool and config (with any bumps) are three different accounts, given distinct
    addresses for their seeds. -/
theorem singleton_pdas_distinct_of {A : Addresses} (b₁ b₂ b₃ : U8)
    (h : DistinctAddresses A {merkleTreeSeeds ++ [b₁], treeTokenSeeds ++ [b₂], globalConfigSeeds ++ [b₃]}) :
    A.createProgramAddress (merkleTreeSeeds ++ [b₁]) ≠ A.createProgramAddress (treeTokenSeeds ++ [b₂]) ∧
    A.createProgramAddress (merkleTreeSeeds ++ [b₁]) ≠ A.createProgramAddress (globalConfigSeeds ++ [b₃]) ∧
    A.createProgramAddress (treeTokenSeeds ++ [b₂]) ≠ A.createProgramAddress (globalConfigSeeds ++ [b₃]) := by
  obtain ⟨h1, -, h3, h4, -, -⟩ := seed_lengths default default
  refine ⟨ne_of_distinct h (by simp) (by simp) (ne_of_length_ne ?_),
    ne_of_distinct h (by simp) (by simp) (ne_of_length_ne ?_),
    ne_of_distinct h (by simp) (by simp) (ne_of_length_ne ?_)⟩ <;> simp [h1, h3, h4]

/-- The two new nullifier accounts' seeds derive different addresses. -/
def NewNullifierAddressesDiffer (d : Deployment) (proof : zkcash_core.transact.Proof) : Prop :=
  DistinctAddresses d.toAddresses
    {d.pdaInput (nullifier0Seeds proof.input_nullifiers.val[0]!),
     d.pdaInput (nullifier1Seeds proof.input_nullifiers.val[1]!)}

/-- The transaction's seeds (`transactSeeds`) derive different addresses. -/
def TransactAddressesDistinct (d : Deployment) (proof : zkcash_core.transact.Proof) : Prop :=
  DistinctAddresses d.toAddresses (transactSeeds d proof)

/-- The fixed seeds are among a transaction's seeds. -/
theorem fixedSeeds_subset (d : Deployment) (proof : zkcash_core.transact.Proof) :
    fixedSeeds d ⊆ transactSeeds d proof :=
  Set.subset_union_left

/-- No collision for `proof`'s seeds: they derive distinct addresses. -/
theorem transactDistinct_of_noCollision {d : Deployment} {proofs : Set zkcash_core.transact.Proof}
    {proof : zkcash_core.transact.Proof} (hp : proof ∈ proofs) (h : ¬ AddressCollision d proofs) :
    TransactAddressesDistinct d proof :=
  distinct_of_noCollision fun hc => h (Or.inr ⟨proof, hp, hc⟩)

/-- No collision: the fixed seeds derive distinct addresses. -/
theorem fixedDistinct_of_noCollision {d : Deployment} {proofs : Set zkcash_core.transact.Proof}
    (h : ¬ AddressCollision d proofs) :
    DistinctAddresses d.toAddresses
      {d.pdaInput merkleTreeSeeds, d.pdaInput treeTokenSeeds, d.pdaInput globalConfigSeeds} :=
  distinct_of_noCollision fun hc => h (Or.inl hc)

/-- Distinct `transact` addresses: in particular the new nullifier accounts' differ. -/
theorem newDiffer_of_distinct {d : Deployment} {proof : zkcash_core.transact.Proof}
    (h : TransactAddressesDistinct d proof) : NewNullifierAddressesDiffer d proof :=
  DistinctAddresses.mono h (by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    simp only [transactSeeds, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases hx with rfl | rfl <;> simp)

theorem newDiffer_of_noCollision {d : Deployment} {proofs : Set zkcash_core.transact.Proof}
    {proof : zkcash_core.transact.Proof} (hp : proof ∈ proofs) (h : ¬ AddressCollision d proofs) :
    NewNullifierAddressesDiffer d proof :=
  newDiffer_of_distinct (transactDistinct_of_noCollision hp h)

/-- What one step of a code run needs, distinct addresses included. -/
def StepFacts (d : Deployment) (tx : TxEnv) : Instruction → Prop
  | .transact _ proof _ _ _ _ =>
    TransactAssumptions d tx.toTxContext proof ∧ NewNullifierAddressesDiffer d proof
  | _ => True

/-- A step decodes as a `transact` instruction exactly when its event is one. -/
theorem asTransact?_eq_some_iff {step : RunStep} {t : TransactStep} :
    step.asTransact? = some t ↔ ∃ txEnv a proof ext fee out1 out2 em,
      step.event = .program txEnv (.transact a proof ext fee out1 out2) em ∧
      t = ⟨step.before, transactTxOf txEnv a proof ext fee out1 out2, txEnv.minimumBalance, em,
        step.after⟩ := by
  rcases step with ⟨b, ev, af⟩
  cases ev with
  | env => simp [RunStep.asTransact?]
  | program txEnv ix em =>
    cases ix with
    | transact a proof ext fee out1 out2 =>
      simp only [RunStep.asTransact?, Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨_, _, _, _, _, _, _, _, rfl, rfl⟩
      · rintro ⟨_, _, _, _, _, _, _, _, he, rfl⟩
        simp only [Event.program.injEq, Instruction.transact.injEq] at he
        obtain ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩ := he
        rfl
    | _ => simp [RunStep.asTransact?]

/-- `proofsIn`, by the events. -/
theorem mem_proofsIn {steps : List RunStep} {proof : zkcash_core.transact.Proof} :
    proof ∈ proofsIn steps ↔ ∃ step ∈ steps, ∃ txEnv a ext fee out1 out2 em,
      step.event = .program txEnv (.transact a proof ext fee out1 out2) em := by
  constructor
  · rintro ⟨step, hs, t, hd, rfl⟩
    obtain ⟨txEnv, a, proof, ext, fee, out1, out2, em, he, rfl⟩ := asTransact?_eq_some_iff.mp hd
    exact ⟨step, hs, txEnv, a, ext, fee, out1, out2, em, he⟩
  · rintro ⟨step, hs, txEnv, a, ext, fee, out1, out2, em, he⟩
    exact ⟨step, hs, _, asTransact?_eq_some_iff.mpr ⟨_, _, _, _, _, _, _, _, he, rfl⟩, rfl⟩

/-- `TransactAssumptionsInRun`, by the events. -/
theorem transactAssumptionsInRun_iff {d : Deployment} {steps : List RunStep} :
    TransactAssumptionsInRun d steps ↔ ∀ step ∈ steps, ∀ txEnv a proof ext fee out1 out2 em,
      step.event = .program txEnv (.transact a proof ext fee out1 out2) em →
        TransactAssumptions d txEnv.toTxContext proof := by
  constructor
  · intro h step hs txEnv a proof ext fee out1 out2 em he
    exact h step hs _ (asTransact?_eq_some_iff.mpr ⟨_, _, _, _, _, _, _, _, he, rfl⟩)
  · intro h step hs t hd
    obtain ⟨txEnv, a, proof, ext, fee, out1, out2, em, he, rfl⟩ := asTransact?_eq_some_iff.mp hd
    exact h step hs txEnv a proof ext fee out1 out2 em he

/-- What a code run needs, distinct addresses included. -/
structure RunFacts (d : Deployment) (events : List Event) : Prop where
  fixedAddressesDiffer : DistinctAddresses d.toAddresses
    {d.pdaInput merkleTreeSeeds, d.pdaInput treeTokenSeeds, d.pdaInput globalConfigSeeds}
  eachStep : ∀ tx ix em, .program tx ix em ∈ events → StepFacts d tx ix

/-- Without an address collision, the code run's assumptions give its facts. -/
theorem RunFacts.of_assumptions {d : Deployment} {steps : List RunStep}
    (everyTxAssumptions : TransactAssumptionsInRun d steps)
    (h : ¬ AddressCollision d (proofsIn steps)) :
    RunFacts d (eventsOf steps) where
  fixedAddressesDiffer := fixedDistinct_of_noCollision h
  eachStep := by
    intro tx ix em hm
    obtain ⟨step, hs, he⟩ := mem_eventsOf.mp hm
    cases ix with
    | transact a proof ext fee out1 out2 =>
      exact ⟨transactAssumptionsInRun_iff.mp everyTxAssumptions step hs tx a proof ext fee out1 out2
          em he,
        newDiffer_of_noCollision (mem_proofsIn.mpr ⟨step, hs, tx, a, ext, fee, out1, out2, em, he⟩) h⟩
    | _ => trivial

/-- The facts give the assumptions (they only drop distinct addresses). -/
theorem RunFacts.toAssumptions {d : Deployment} {steps : List RunStep}
    (h : RunFacts d (eventsOf steps)) : TransactAssumptionsInRun d steps := by
  refine transactAssumptionsInRun_iff.mpr ?_
  intro step hs tx a _ ext fee out1 out2 em he
  exact (h.eachStep tx (.transact a _ ext fee out1 out2) em (mem_eventsOf.mpr ⟨step, hs, he⟩)).1

/-- No collision in a code run whose fixed seeds and transactions' seeds derive distinct
    addresses. -/
theorem noRunCollision {d : Deployment} {steps : List RunStep}
    (hf : DistinctAddresses d.toAddresses
      {d.pdaInput merkleTreeSeeds, d.pdaInput treeTokenSeeds, d.pdaInput globalConfigSeeds})
    (h : ∀ tx a proof ext fee out1 out2 em,
      Event.program tx (.transact a proof ext fee out1 out2) em ∈ eventsOf steps →
      TransactAddressesDistinct d proof) :
    ¬ AddressCollision d (proofsIn steps) := by
  rintro (hc | ⟨proof, hp, hc⟩)
  · exact noCollision_of_distinct hf hc
  · obtain ⟨step, hs, tx, a, ext, fee, out1, out2, em, he⟩ := mem_proofsIn.mp hp
    exact noCollision_of_distinct (h _ _ _ _ _ _ _ _ (mem_eventsOf.mpr ⟨step, hs, he⟩)) hc

/-- `SameRentInRun`, over the code run's events. -/
theorem SameRentInRun.events {rent : Nat → U64} {steps : List RunStep}
    (h : SameRentInRun rent steps) :
    ∀ tx ix em, Event.program tx ix em ∈ eventsOf steps → SameRent rent tx.minimumBalance := by
  intro tx ix em hm
  obtain ⟨step, hs, he⟩ := mem_eventsOf.mp hm
  exact h step hs tx ix em he

/-- `SameRentInRun`, from the code run's events. -/
theorem SameRentInRun.of_events {rent : Nat → U64} {steps : List RunStep}
    (h : ∀ tx ix em, Event.program tx ix em ∈ eventsOf steps → SameRent rent tx.minimumBalance) :
    SameRentInRun rent steps :=
  fun step hs tx ix em he => h tx ix em (mem_eventsOf.mpr ⟨step, hs, he⟩)

/-- Distinct addresses: no address collision. -/
theorem noCollision_of_free {d : Deployment} {proof : zkcash_core.transact.Proof}
    (h : TransactAddressesDistinct d proof) : ¬ AddressCollision d {proof} := by
  rintro (hc | ⟨p, rfl, hc⟩)
  · exact noCollision_of_distinct (h.mono (fixedSeeds_subset d proof)) hc
  · exact noCollision_of_distinct h hc

/-- What the deployment's SHA-256 returns is the spec's `sha256` (from `HashesAgree`). -/
theorem HashesAgree.sha256_ok [Spec.PoseidonHashes] [Spec.Sha] {d : Deployment}
    (hashes : HashesAgree d) {x : Slice U8} {h : Std.Array U8 32#usize}
    (hh : d.crypto.sha256.hash x = ok h) : toBytes h.val = Spec.Sha.sha256 (toBytes x.val) :=
  hashes.sha256 x h hh

/-- A conclusion `P` that holds without an address collision holds, or a collision occurs. -/
theorem or_collision {P Q : Prop} (h : ¬ Q → P) : P ∨ Q := by
  by_cases hq : Q
  · exact Or.inr hq
  · exact Or.inl (h hq)

end Connection
