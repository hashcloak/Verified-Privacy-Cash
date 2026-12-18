/-
Facts about the basic state definitions (Model/Basic.lean).
-/
import PrivacyCash.Model.Basic

namespace PrivacyCash.Model

@[simp] theorem State.set_same (s : State) (k : Pubkey) (a : Account) :
    s.set k a k = a := by simp [State.set]

@[simp] theorem State.set_other (s : State) {k k' : Pubkey} (a : Account) (h : k' ≠ k) :
    s.set k a k' = s k' := by simp [State.set, h]

end PrivacyCash.Model
