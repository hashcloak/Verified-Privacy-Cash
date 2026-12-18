/-
Ownership of accounts by the program, as used by the L1 proof
(Proofs/Ownership.lean).
-/
import PrivacyCash.Model.Basic

namespace PrivacyCash.Model

/-- Every account this program owns in `s`, it still owns in `s'`. -/
def KeepsOwned (programId : Pubkey) (s s' : State) : Prop :=
  ∀ k, (s k).owner = programId → (s' k).owner = programId

end PrivacyCash.Model
