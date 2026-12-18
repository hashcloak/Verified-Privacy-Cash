/-
Facts about the execution relation (Model/Execution.lean).
-/
import PrivacyCash.Model.Execution
open Aeneas Aeneas.Std

namespace PrivacyCash.Model

/-- The rest of the world never changes the data of an account this program owns. -/
theorem EnvStep.data_of_owned {programId : Pubkey} {s s' : State} (h : EnvStep programId s s') {k : Pubkey}
    (hk : (s k).owner = programId) : (s' k).owner = programId ∧ (s' k).data = (s k).data :=
  ⟨((h k).1 hk).1, ((h k).1 hk).2.1⟩

end PrivacyCash.Model
