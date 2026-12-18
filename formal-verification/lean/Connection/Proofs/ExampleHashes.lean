import Connection.Proofs.HandlerComplete
open Aeneas Aeneas.Std Result PrivacyCash.Model

/-! # The example deployment's hashes (not for review)

The examples' hashes are linear but not degenerate: no hash is the identity or constant, and each
weighs its arguments differently, so that a statement which swaps two arguments, or confuses a
secret key with its public key, does not hold of the examples by accident.
- Poseidon of two field elements (`H2`), in the code and in the spec: `a + 2b + 1`. The code
  computes it on canonical 32-byte big-endian values (`exHasher`); its zero hashes are
  `Z i = (3^i - 1) / 2`.
- The spec's `H1`, `H3`, `H4`, which the code never computes: `a + 7`, `a + 2b + 3c` and
  `a + 2b + 3c + 4d`.

`HashesAgree` holds for them (`exHashesAgree`). Small values stay below `p`, so the examples'
tree hashes are natural numbers (`natTreeHash`), which makes their Merkle facts provable. -/

namespace Connection.Example
open zkcash_core

/-! ## Numbers as 32 bytes -/

/-- `beDigits k n`: the `k` lowest base-256 digits of `n`, most significant first. -/
def beDigits : ℕ → ℕ → List U8
  | 0, _ => []
  | k + 1, n => beDigits k (n / 256) ++ [⟨BitVec.ofNat 8 n⟩]

theorem beDigits_length (k n : ℕ) : (beDigits k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [beDigits, ih]

theorem beDigits_foldl (k n : ℕ) :
    (beDigits k n).foldl (fun acc x => acc * 256 + x.val) 0 = n % 256 ^ k := by
  induction k generalizing n with
  | zero => simp [beDigits, Nat.mod_one]
  | succ k ih =>
    rw [beDigits, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil]
    have h1 : (⟨BitVec.ofNat 8 n⟩ : U8).val = n % 256 := by
      simp [UScalar.val, BitVec.toNat_ofNat]
    rw [h1, pow_succ, Nat.mul_comm (256 ^ k) 256, Nat.mod_mul]
    ring

/-- `enc n`: the number `n` as 32 bytes, big-endian. -/
def enc (n : ℕ) : Std.Array U8 32#usize :=
  Std.Array.make 32#usize (beDigits 32 n) (by rw [beDigits_length]; rfl)

theorem enc_val (n : ℕ) : (enc n).val = beDigits 32 n := by
  rw [enc, Std.Array.make_val]

theorem beNat_enc {n : ℕ} (h : n < 2 ^ 256) : beNat (enc n) = n := by
  unfold beNat
  rw [enc_val, beDigits_foldl]
  have h256 : (256 : ℕ) ^ 32 = 2 ^ 256 := by norm_num
  rw [h256]
  exact Nat.mod_eq_of_lt h

theorem p_lt : bn254ScalarModulus < 2 ^ 256 := by unfold bn254ScalarModulus; norm_num

theorem canonical_enc {n : ℕ} (h : n < bn254ScalarModulus) : Canonical (enc n) := by
  rw [canonical_def, beNat_enc (h.trans p_lt)]; exact h

theorem toF_enc {n : ℕ} (h : n < bn254ScalarModulus) : toF (enc n) = (n : Spec.F) := by
  rw [toF_def, beNat_enc (h.trans p_lt)]

theorem toF?_enc {n : ℕ} (h : n < bn254ScalarModulus) : toF? (enc n) = some (n : Spec.F) :=
  (toF?_eq_some_iff _ _).mpr ⟨canonical_enc h, toF_enc h⟩

/-! ## The hashes -/

/-- The example's Poseidon in the code: `a + 2b + 1` on canonical values, modulo `p`. -/
def exHashPair (a b : Std.Array U8 32#usize) : Std.Array U8 32#usize :=
  enc ((beNat a + 2 * beNat b + 1) % bn254ScalarModulus)

/-- The zero hash at level `i`: `(3^i - 1) / 2`. -/
def zNat (i : ℕ) : ℕ := (3 ^ i - 1) / 2

theorem zNat_succ (i : ℕ) : zNat (i + 1) = zNat i + 2 * zNat i + 1 := by
  unfold zNat
  obtain ⟨m, hm⟩ : Odd (3 ^ i) := Odd.pow (by decide)
  rw [pow_succ, hm]
  omega

theorem zNat_lt {i : ℕ} (hi : i ≤ 40) : zNat i < bn254ScalarModulus := by
  have h3 : 3 ^ i ≤ 3 ^ 40 := Nat.pow_le_pow_right (by decide) hi
  unfold zNat bn254ScalarModulus
  omega

/-- The example's zero hashes in the code: `enc (zNat i)`, for the 41 levels the program keeps. -/
def exZ : Std.Array (Std.Array U8 32#usize) 41#usize :=
  Std.Array.make 41#usize ((List.range 41).map fun i => enc (zNat i)) (by simp)

def exHasher : merkle_tree.Hasher Unit := ⟨fun a b => ok (exHashPair a b), ok exZ⟩

/-- The spec's hashes for the examples: `H1 a = a + 7`, `H2 a b = a + 2b + 1`,
    `H3 a b c = a + 2b + 3c`, `H4 a b c d = a + 2b + 3c + 4d`. -/
@[reducible] def poseidon : Spec.PoseidonHashes :=
  ⟨fun a => a + 7, fun a b => a + 2 * b + 1, fun a b c => a + 2 * b + 3 * c,
    fun a b c d => a + 2 * b + 3 * c + 4 * d⟩

attribute [local instance] poseidon

theorem ex_H1 (a : Spec.F) : Spec.PoseidonHashes.H1 a = a + 7 := rfl
theorem ex_H2 (a b : Spec.F) : Spec.PoseidonHashes.H2 a b = a + 2 * b + 1 := rfl
theorem ex_H3 (a b c : Spec.F) : Spec.PoseidonHashes.H3 a b c = a + 2 * b + 3 * c := rfl
theorem ex_H4 (a b c d : Spec.F) : Spec.PoseidonHashes.H4 a b c d = a + 2 * b + 3 * c + 4 * d :=
  rfl

theorem spec_Z (i : ℕ) : Spec.Z i = (zNat i : Spec.F) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    show Spec.PoseidonHashes.H2 (Spec.Z i) (Spec.Z i) = _
    rw [ex_H2, ih, zNat_succ]; push_cast; ring

theorem exZ_get {i : ℕ} (hi : i < 41) : exZ.val[i]! = enc (zNat i) := by
  rw [exZ, Std.Array.make_val]
  rw [getElem!_pos _ _ (by simpa using hi)]
  simp

end Connection.Example
