/-
Facts about the Privacy Cash PDA seeds (Model/Pda.lean).
-/
import PrivacyCash.Model.Pda
open Aeneas Aeneas.Std

namespace PrivacyCash.Model

/-- Two byte strings `pre ++ x` with same-length prefixes are equal only if
    the prefixes and the suffixes are. -/
theorem append_eq_iff {pre₁ pre₂ x₁ x₂ : List U8} (h : pre₁.length = pre₂.length) :
    pre₁ ++ x₁ = pre₂ ++ x₂ ↔ pre₁ = pre₂ ∧ x₁ = x₂ :=
  ⟨fun e => List.append_inj e h, fun ⟨a, b⟩ => by rw [a, b]⟩

/-- "nullifier0" and "nullifier1" differ in their last byte. -/
theorem nullifier0Seeds_ne_nullifier1Seeds (n m : Pubkey) (b c : U8) :
    nullifier0Seeds n ++ [b] ≠ nullifier1Seeds m ++ [c] := by
  intro h
  rw [nullifier0Seeds, nullifier1Seeds, List.append_assoc, List.append_assoc,
    append_eq_iff (by decide)] at h
  exact absurd h.1 (by decide)

/-- Every Privacy Cash seed pattern has its own length, except the two
    nullifier slots (42 bytes each, told apart above). -/
theorem seed_lengths (mint n : Pubkey) :
    merkleTreeSeeds.length = 11 ∧ (splMerkleTreeSeeds mint).length = 43 ∧
    treeTokenSeeds.length = 10 ∧ globalConfigSeeds.length = 13 ∧
    (nullifier0Seeds n).length = 42 ∧ (nullifier1Seeds n).length = 42 := by
  simp [merkleTreeSeeds, splMerkleTreeSeeds, treeTokenSeeds, globalConfigSeeds,
    nullifier0Seeds, nullifier1Seeds, ascii]

/-- Inputs of different lengths are different inputs. -/
theorem ne_of_length_ne {s₁ s₂ : List U8} (h : s₁.length ≠ s₂.length) : s₁ ≠ s₂ :=
  fun e => h (congrArg List.length e)

end PrivacyCash.Model
