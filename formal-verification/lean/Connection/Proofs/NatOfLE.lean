import Spec.Statements

/-! # Proofs: the size of a little-endian reading

NOT FOR REVIEW. `toPubkey` (`Connection/Mapping.lean`) needs that 32 bytes, read as a
little-endian number, are below 2^256; this file proves the general bound before `Mapping.lean`. -/

/-- `n` bytes, read as a little-endian number, are below 256^n. -/
theorem Spec.natOfLE_lt (bs : Spec.Bytes) : Spec.natOfLE bs < 256 ^ bs.length := by
  induction bs with
  | nil => simp [Spec.natOfLE]
  | cons b bs ih =>
    simp only [Spec.natOfLE, List.foldr_cons, List.length_cons, pow_succ] at ih ⊢
    have hb : b.toNat < 256 := b.isLt
    omega
