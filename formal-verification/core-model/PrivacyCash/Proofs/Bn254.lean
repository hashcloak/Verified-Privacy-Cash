/-
Facts about the BN254 byte encodings (Model/Bn254.lean).
-/
import PrivacyCash.Model.Bn254
open Aeneas Aeneas.Std

namespace PrivacyCash.Model

/-- Reversing the halves of a 64-byte array keeps its length. -/
theorem reverseHalves_length (b : Std.Array U8 64#usize) : (reverseHalves b.val).length = 64 := by
  simp [reverseHalves]

end PrivacyCash.Model
