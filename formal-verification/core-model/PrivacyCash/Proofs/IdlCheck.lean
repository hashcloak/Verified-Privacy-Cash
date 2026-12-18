/-
The hand-written account and event model agrees with the program's IDL
(the fixture definitions are in Model/IdlCheck.lean).
-/
import PrivacyCash.Model.IdlCheck
open Aeneas Aeneas.Std

namespace PrivacyCash.Model.IdlCheck
open PrivacyCash.Model PrivacyCash.Model.Idl

theorem initialize_matches_idl : modelInitialize = Idl.ixInitialize := by decide
theorem updateDepositLimit_matches_idl : modelUpdateDepositLimit = Idl.ixUpdateDepositLimit := by decide
theorem updateGlobalConfig_matches_idl : modelUpdateGlobalConfig = Idl.ixUpdateGlobalConfig := by decide
theorem transact_matches_idl : modelTransact = Idl.ixTransact := by decide

/-! ## Events -/

/-- The model's event has the program's fields, in the program's order (the
    order is the Borsh encoding's, which the conformance tests decode). -/
theorem commitmentData_matches_idl : modelCommitmentData = Idl.eventCommitmentData := by decide

/-- The model's `CommitmentData` has exactly these three fields, of these
    types: building one from them is a bijection. (If a field is added,
    removed or retyped, this stops compiling, flagging `modelCommitmentData`
    for review.) -/
example : (CommitmentData.mk : U64 → Std.Array U8 32#usize → List U8 → CommitmentData) =
    fun index commitment encryptedOutput => { index, commitment, encryptedOutput } := rfl

end PrivacyCash.Model.IdlCheck
