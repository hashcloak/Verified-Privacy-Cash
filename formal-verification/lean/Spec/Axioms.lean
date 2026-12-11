import Spec.Statements

/-! # Axiom check

For every theorem in `Spec/Statements.lean`, the axioms it depends on. `#guard_msgs` makes the
build fail if the list changes: a `sorry` would show up as `sorryAx`, an extra axiom by
its name. The only axioms are Lean's standard three (`propext`, `Classical.choice`,
`Quot.sound`). So a successful build of this file means no theorem relies on anything else,
without reading the proofs. -/

/-- info: 'Spec.Goals.spends_are_genuine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spec.Goals.spends_are_genuine

/-- info: 'Spec.Goals.no_double_spend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spec.Goals.no_double_spend

/-- info: 'Spec.Goals.balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spec.Goals.balance

/-- info: 'Spec.Goals.honest_note_spent_only_with_owner_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spec.Goals.honest_note_spent_only_with_owner_key

/-- info: 'Spec.Goals.same_public_inputs_same_external_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spec.Goals.same_public_inputs_same_external_data

/-- info: 'Spec.Goals.shared_nullifier_requires_owner_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spec.Goals.shared_nullifier_requires_owner_key

/-- info: 'Spec.Goals.honest_spend_is_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spec.Goals.honest_spend_is_accepted

/-- info: 'Spec.Goals.config_changes_cannot_lock_withdrawals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spec.Goals.config_changes_cannot_lock_withdrawals

/-- info: 'Spec.Goals.only_signers_pay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spec.Goals.only_signers_pay

/-- info: 'Spec.Goals.exact_payouts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spec.Goals.exact_payouts

/-- info: 'Spec.Goals.only_authorities_change_config' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spec.Goals.only_authorities_change_config

/-- info: 'Spec.Goals.admin_powers_limited' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spec.Goals.admin_powers_limited

