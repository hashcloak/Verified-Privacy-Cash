import Connection.Proofs.Records
import Connection.Proofs.ExampleInit
open Aeneas Aeneas.Std Result PrivacyCash.Model

/-! # The outside actions of the example code run (not for review)

An outside action (`EnvStep`) that sends lamports to an account of the program (the pool, or an
existing nullifier account) and to a plain account (in the example code run, the address of a
nullifier account a later `transact` creates). The example code run with every kind of step
(`Proofs/WitnessRun.lean`) makes two: before its first deposit, and between its first withdrawal
and its second deposit. -/

namespace Connection.Example
open zkcash_core
attribute [local instance] poseidon specSha specGroups specG1Group
  specG1Module specGTGroup specPairing specDeployment

/-- **Payments from outside are an outside action**: from a state where the program's account
    `p` holds `pl` lamports, the account `k` is a plain one not of the program, and no account
    outside the program holds program data, raising `p` to `pl' ≥ pl` lamports and setting `k` to
    a plain account holding `l` lamports is an `EnvStep`. -/
theorem ex_outside_env {s₁ : State} {p : Pubkey} {data : AccountData} {pl pl' l : U64} {k : Pubkey}
    (hp : s₁ p = ⟨pl, deployment.programId, data⟩) (hpl : pl.val ≤ pl'.val)
    (hk : (s₁ k).owner ≠ deployment.programId) (hkp : k ≠ p)
    (hnp : ∀ k, (s₁ k).owner ≠ deployment.programId → (s₁ k).data.isProgramData = false) :
    EnvStep deployment.programId s₁
      ((s₁.set p ⟨pl', deployment.programId, data⟩).set k ⟨l, systemProgram, .empty⟩) := by
  intro k'
  by_cases e : k' = k
  · subst e
    rw [State.set_same]
    exact ⟨fun h => absurd h hk, fun _ => rfl⟩
  rw [State.set_other _ _ e]
  by_cases ht : k' = p
  · subst ht
    rw [State.set_same, hp]
    exact ⟨fun _ => ⟨rfl, rfl, hpl⟩, fun h => absurd rfl h⟩
  · rw [State.set_other _ _ ht]
    exact ⟨fun h => ⟨h, rfl, le_refl _⟩, hnp k'⟩

end Connection.Example
