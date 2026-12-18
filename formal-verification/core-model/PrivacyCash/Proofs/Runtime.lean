/-
Facts about the runtime definitions (Model/Runtime.lean).
-/
import PrivacyCash.Model.Runtime
open Aeneas Aeneas.Std Result

namespace PrivacyCash.Model

/-- Replacing balances keeps every owner. -/
@[simp] theorem State.withBalances_owner (s : State) (b : Pubkey → U64) (k : Pubkey) :
    (s.withBalances b k).owner = (s k).owner := rfl

/-- Replacing balances keeps all account data. -/
@[simp] theorem State.withBalances_data (s : State) (b : Pubkey → U64) (k : Pubkey) :
    (s.withBalances b k).data = (s k).data := rfl

/-- A system transfer keeps every owner and all account data. -/
theorem State.systemTransfer_owner_data {s s' : State} {src dst : Pubkey} {amount : U64}
    (h : s.systemTransfer src dst amount = some s') (k : Pubkey) :
    (s' k).owner = (s k).owner ∧ (s' k).data = (s k).data := by
  unfold State.systemTransfer at h
  cases hb : systemTransferBalances s s.balances src dst amount with
  | none => simp [hb] at h
  | some b => simp only [hb, Option.map_some, Option.some.injEq] at h; subst h; simp

end PrivacyCash.Model
