import Connection.Proofs.ExampleHashes
open Aeneas Aeneas.Std Result PrivacyCash.Model

/-! # Merkle facts for the example's Poseidon (not for review)

With `H2 a b = a + 2b + 1` and leaves that are small natural numbers, every tree hash is a small
natural number (`natTH`), and it grows strictly with each leaf. Hence a real Merkle path
(`canonicalOpening`) never collides with the real path of a tree with fewer or more leaves
appended: the examples' spends, against the current root or an older one, have no
`PathCollision`, so the break case of G1 does not hold of them. -/

namespace Connection.Example
attribute [local instance] poseidon

/-- `natTH cs h i`: the hash of node `i` at level `h` of the tree with leaves `cs`, as a natural
    number: `H2 a b = a + 2b + 1` on natural numbers. -/
def natTH (cs : List ℕ) : ℕ → ℕ → ℕ
  | 0, i => cs.getD i 0
  | h + 1, i => natTH cs h (2 * i) + 2 * natTH cs h (2 * i + 1) + 1

/-- The leaves, as field elements. -/
abbrev leavesF (cs : List ℕ) : List Spec.F := cs.map fun n : ℕ => (n : Spec.F)

theorem leafAt_leavesF (cs : List ℕ) (i : ℕ) :
    Spec.leafAt (leavesF cs) i = (cs.getD i 0 : Spec.F) := by
  unfold Spec.leafAt
  by_cases hi : i < cs.length
  · rw [dif_pos (by simpa using hi), List.getElem_map, List.getD_eq_getElem _ _ hi]
  · rw [dif_neg (by simpa using hi), List.getD_eq_default _ _ (by omega)]
    rfl

theorem treeHash_leavesF (cs : List ℕ) (h i : ℕ) :
    Spec.treeHash (leavesF cs) h i = (natTH cs h i : Spec.F) := by
  induction h generalizing i with
  | zero => exact leafAt_leavesF cs i
  | succ h ih =>
    show Spec.PoseidonHashes.H2 (Spec.treeHash (leavesF cs) h (2 * i))
      (Spec.treeHash (leavesF cs) h (2 * i + 1)) = _
    rw [ex_H2, ih, ih, natTH]; push_cast; ring

/-- Every tree hash is below `(M + 1) · 3^h` when every leaf is at most `M`. -/
theorem natTH_le (cs : List ℕ) (M : ℕ) (hM : ∀ c ∈ cs, c ≤ M) (h i : ℕ) :
    natTH cs h i + 1 ≤ (M + 1) * 3 ^ h := by
  induction h generalizing i with
  | zero =>
    show cs.getD i 0 + 1 ≤ (M + 1) * 1
    by_cases hi : i < cs.length
    · rw [List.getD_eq_getElem _ _ hi]
      have := hM _ (List.getElem_mem hi); omega
    · rw [List.getD_eq_default _ _ (by omega)]; omega
  | succ h ih =>
    have h1 := ih (2 * i)
    have h2 := ih (2 * i + 1)
    show natTH cs h (2 * i) + 2 * natTH cs h (2 * i + 1) + 1 + 1 ≤ (M + 1) * 3 ^ (h + 1)
    rw [pow_succ]
    nlinarith

/-- Fewer leaves give smaller tree hashes. -/
theorem natTH_take_le (cs : List ℕ) (k h i : ℕ) : natTH (cs.take k) h i ≤ natTH cs h i := by
  induction h generalizing i with
  | zero =>
    show (cs.take k).getD i 0 ≤ cs.getD i 0
    by_cases hi : i < (cs.take k).length
    · rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (by simp at hi; omega)]
      simp
    · rw [List.getD_eq_default _ _ (by omega)]; omega
  | succ h ih =>
    show natTH (cs.take k) h (2 * i) + 2 * natTH (cs.take k) h (2 * i + 1) + 1 ≤
      natTH cs h (2 * i) + 2 * natTH cs h (2 * i + 1) + 1
    have := ih (2 * i); have := ih (2 * i + 1); omega

theorem natCast_inj_lt {a b : ℕ} (ha : a < Spec.p) (hb : b < Spec.p)
    (h : (a : Spec.F) = (b : Spec.F)) : a = b := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h

/-- **A real Merkle path never collides with the real path of a comparable tree**: for leaves
    `cs` and `ds` that are natural numbers at most `M` (with `(M + 1) · 3^26 < p`), whose tree
    hashes compare the same way at every node (as for a tree and one with fewer or more leaves
    appended), the canonical opening of any leaf of `cs` has no `PathCollision` against `ds`. -/
theorem no_pathCollision_of_mono (cs ds : List ℕ) (M : ℕ) (hM : ∀ c ∈ cs, c ≤ M)
    (hMd : ∀ c ∈ ds, c ≤ M) (hbig : (M + 1) * 3 ^ 26 < Spec.p)
    (hmono : (∀ h i, natTH ds h i ≤ natTH cs h i) ∨ (∀ h i, natTH cs h i ≤ natTH ds h i))
    (idx : Fin (2 ^ 26)) :
    ¬ Spec.PathCollision (leavesF ds) (Spec.canonicalOpening (leavesF cs) idx)
      (Spec.leafAt (leavesF cs) idx.val) := by
  rintro ⟨h, hne, hcoll⟩
  rw [Spec.canonical_inputsAt _ _ _ h.isLt] at hne hcoll
  have hidx : (Spec.canonicalOpening (leavesF cs) idx).index = idx := rfl
  rw [hidx] at hne hcoll
  unfold Spec.realInputsAt at hne hcoll
  simp only [treeHash_leavesF] at hne hcoll
  set m := idx.val / 2 ^ (h.val + 1)
  have hlt : ∀ (l : List ℕ), (∀ c ∈ l, c ≤ M) → ∀ i, natTH l (h.val + 1) i < Spec.p := by
    intro l hl i
    have := natTH_le l M hl (h.val + 1) i
    have h3 : 3 ^ (h.val + 1) ≤ 3 ^ 26 := Nat.pow_le_pow_right (by decide) (by omega)
    have : (M + 1) * 3 ^ (h.val + 1) ≤ (M + 1) * 3 ^ 26 := Nat.mul_le_mul_left _ h3
    omega
  -- the two parents, as natural numbers, are equal
  have hpar : natTH cs (h.val + 1) m = natTH ds (h.val + 1) m := by
    apply natCast_inj_lt (hlt cs hM m) (hlt ds hMd m)
    show ((natTH cs h.val (2 * m) + 2 * natTH cs h.val (2 * m + 1) + 1 : ℕ) : Spec.F) =
      ((natTH ds h.val (2 * m) + 2 * natTH ds h.val (2 * m + 1) + 1 : ℕ) : Spec.F)
    push_cast
    simpa [ex_H2] using hcoll
  -- but the children differ, and the parent grows strictly with them, the same way in both
  simp only [natTH] at hpar
  apply hne
  have ex : natTH cs h.val (2 * m) = natTH ds h.val (2 * m) := by
    rcases hmono with hm | hm <;> have := hm h.val (2 * m) <;> have := hm h.val (2 * m + 1) <;>
      omega
  have ey : natTH cs h.val (2 * m + 1) = natTH ds h.val (2 * m + 1) := by
    rcases hmono with hm | hm <;> have := hm h.val (2 * m) <;> have := hm h.val (2 * m + 1) <;>
      omega
  rw [ex, ey]

/-- **A real Merkle path never collides with an earlier tree's path**: for leaves `cs` that are
    natural numbers at most `M` (with `(M + 1) · 3^26 < p`), the canonical opening of any leaf has
    no `PathCollision` against the tree of the first `k` leaves. -/
theorem no_pathCollision (cs : List ℕ) (M : ℕ) (hM : ∀ c ∈ cs, c ≤ M)
    (hbig : (M + 1) * 3 ^ 26 < Spec.p) (k : ℕ) (idx : Fin (2 ^ 26)) :
    ¬ Spec.PathCollision ((leavesF cs).take k) (Spec.canonicalOpening (leavesF cs) idx)
      (Spec.leafAt (leavesF cs) idx.val) := by
  have htake : (leavesF cs).take k = leavesF (cs.take k) := by unfold leavesF; rw [List.map_take]
  rw [htake]
  exact no_pathCollision_of_mono cs (cs.take k) M hM
    (fun c hc => hM c (List.mem_of_mem_take hc)) hbig (Or.inl (natTH_take_le cs k)) idx

end Connection.Example
