import Connection.ConnectionTheorems
import Connection.Proofs.ExampleSteps
import Connection.Proofs.ExampleAdmin
import Connection.Proofs.ExampleOutsideAction
import Connection.Proofs.ExampleTree
open Aeneas Aeneas.Std Result PrivacyCash.Model

/-! # `WitnessRun`: the witness of most non-vacuity statements (not for review)

Genesis, then:
1. `initialize`, by the admin;
2. `update_deposit_limit` (the admin sets the limit to 7 lamports);
3. `update_global_config` (the admin sets the withdrawal fee rate to 5000 basis points and the
   fee error margin to 0);
4. an outside action: 1 lamport sent to the pool, and 3 lamports to the address of the first
   nullifier account the next deposit creates (less than its rent of 10);
5. a deposit of 5 lamports with a fee of 1 to `pk 4` by `pk 1`: two identical notes A and B of
   2 lamports each (leaves 0 and 1); the signer tops the pre-funded nullifier address up by 7;
6. a withdrawal spending A and B: 1 lamport to `pk 5`, a fee of 1 to `pk 6`, and a change note C
   of 2 lamports (leaf 2);
7. an outside action: 1 lamport sent to the first deposit's first nullifier account (an existing
   account of the program), and 12 lamports to the address of the first nullifier account the
   next deposit creates (more than its rent);
8. a deposit of 2 lamports: note D (leaf 4); the signer pays nothing for the pre-funded nullifier
   address;
9. a withdrawal spending C and a dummy input against the root after step 6 (an older root):
   1 lamport to `pk 7` and a fee of 1 to `pk 8`.

After it, G3's honest withdrawal spends D and a dummy input against the root after step 8 (an
older root): 1 lamport to `pk 10` and a fee of 1 to `pk 11`, the only way to withdraw 2 lamports
under the run's fee settings. Completeness is also shown for a deposit after the run: 3 lamports
with a fee of 1.

Every value is concrete: a note's commitment is `H4 amt pk r 0 = amt + 2 pk + 3 r` with
`pk = H1 sk = sk + 7`; an input's nullifier is `7 c + 11 pos + 3 sk` (`H3`); the roots are the
example Poseidon's tree hashes (`natTH`). The commitments, in leaf order, are 39, 39, 43, 46,
50, 47, 52, 51: A and B are the same note at two positions, and their nullifiers (303, 314)
differ by position. All real notes are non-zero and every spend opens its note with the real
Merkle path, so no hash break occurs in the run (`run_no_break`). -/

namespace Connection.Example
open zkcash_core
attribute [local instance] poseidon specSha

/-! ## The run's values -/

/-- The leaves after the first deposit, the first withdrawal, the second deposit and the second
    withdrawal. -/
def leaves₂ : List ℕ := [39, 39]
def leaves₄ : List ℕ := [39, 39, 43, 46]
def leaves₆ : List ℕ := [39, 39, 43, 46, 50, 47]
def leaves₈ : List ℕ := [39, 39, 43, 46, 50, 47, 52, 51]

/-- The root of the tree with leaves `cs`, as a natural number (irreducible: evaluating it would
    unfold 26 levels of hashing). -/
@[irreducible] def rootNat (cs : List ℕ) : ℕ := natTH cs 26 0

theorem natTH_nil (h i : ℕ) : natTH [] h i = zNat h := by
  induction h generalizing i with
  | zero => rfl
  | succ h ih => rw [natTH, ih, ih, zNat_succ]

theorem rootNat_lt {cs : List ℕ} (hM : ∀ c ∈ cs, c ≤ 100) : rootNat cs < bn254ScalarModulus := by
  have := natTH_le cs 100 hM 26 0
  unfold rootNat bn254ScalarModulus at *
  omega

theorem rootNat_pos (cs : List ℕ) : 0 < rootNat cs := by
  unfold rootNat natTH; omega

/-- The public amount of a withdrawal of `t` in all: `-t`, as `p - t`. -/
def minus (t : ℕ) : Std.Array U8 32#usize := enc (bn254ScalarModulus - t)

theorem toF_minus {t : ℕ} (ht : 0 < t) (ht' : t < 1000) : toF (minus t) = -(t : Spec.F) := by
  unfold minus
  rw [toF_enc (by unfold bn254ScalarModulus; omega), Nat.cast_sub (by unfold bn254ScalarModulus; omega)]
  show ((Spec.p : ℕ) : Spec.F) - _ = _
  rw [ZMod.natCast_self, zero_sub]

theorem canonical_minus {t : ℕ} (ht : 0 < t) (ht' : t < 1000) : Canonical (minus t) :=
  canonical_enc (by unfold bn254ScalarModulus; omega)

/-- The accounts and proof bytes of the run's `transact` instructions, of G3's withdrawal and of
    the deposit for completeness after the run. -/
abbrev dep1A : TransactAccounts := txAccounts (enc 136) (enc 153) (pk 3#u8) (pk 4#u8)
abbrev dep1P : transact.Proof :=
  txProof (enc (rootNat [])) (enc 4) (extHashOf (pk 3#u8) (pk 4#u8) 5#i64 1#u64)
    (enc 136) (enc 153) (enc 39) (enc 39)
abbrev wd1A : TransactAccounts := txAccounts (enc 303) (enc 314) (pk 5#u8) (pk 6#u8)
abbrev wd1P : transact.Proof :=
  txProof (enc (rootNat leaves₂)) (minus 2) (extHashOf (pk 5#u8) (pk 6#u8) (-1)#i64 1#u64)
    (enc 303) (enc 314) (enc 43) (enc 46)
abbrev dep2A : TransactAccounts := txAccounts (enc 170) (enc 187) (pk 3#u8) (pk 4#u8)
abbrev dep2P : transact.Proof :=
  txProof (enc (rootNat leaves₄)) (enc 2) (extHashOf (pk 3#u8) (pk 4#u8) 2#i64 0#u64)
    (enc 170) (enc 187) (enc 50) (enc 47)
abbrev wd2A : TransactAccounts := txAccounts (enc 359) (enc 204) (pk 7#u8) (pk 8#u8)
abbrev wd2P : transact.Proof :=
  txProof (enc (rootNat leaves₄)) (minus 2) (extHashOf (pk 7#u8) (pk 8#u8) (-1)#i64 1#u64)
    (enc 359) (enc 204) (enc 52) (enc 51)
abbrev wd3A : TransactAccounts := txAccounts (enc 436) (enc 221) (pk 10#u8) (pk 11#u8)
abbrev wd3P : transact.Proof :=
  txProof (enc (rootNat leaves₆)) (minus 2) (extHashOf (pk 10#u8) (pk 11#u8) (-1)#i64 1#u64)
    (enc 436) (enc 221) (enc 53) (enc 55)
abbrev dep3A : TransactAccounts := txAccounts (enc 238) (enc 255) (pk 3#u8) (pk 4#u8)
abbrev dep3P : transact.Proof :=
  txProof (enc (rootNat leaves₈)) (enc 2) (extHashOf (pk 3#u8) (pk 4#u8) 3#i64 1#u64)
    (enc 238) (enc 255) (enc 59) (enc 62)

/-- The run's `transact` instructions, as sent, G3's withdrawal and the deposit for
    completeness. -/
abbrev dep1Ix : Instruction := .transact dep1A dep1P 5#i64 1#u64 emptySlice emptySlice
abbrev wd1Ix : Instruction := .transact wd1A wd1P (-1)#i64 1#u64 emptySlice emptySlice
abbrev dep2Ix : Instruction := .transact dep2A dep2P 2#i64 0#u64 emptySlice emptySlice
abbrev wd2Ix : Instruction := .transact wd2A wd2P (-1)#i64 1#u64 emptySlice emptySlice
abbrev wd3Ix : Instruction := .transact wd3A wd3P (-1)#i64 1#u64 emptySlice emptySlice
abbrev dep3Ix : Instruction := .transact dep3A dep3P 3#i64 1#u64 emptySlice emptySlice

/-! ## Address facts -/

theorem addrs_dep1 : StepAddrs dep1A := by
  constructor <;> (unfold dep1A txAccounts treeA tokenA configA; decide +kernel)
theorem addrs_wd1 : StepAddrs wd1A := by
  constructor <;> (unfold wd1A txAccounts treeA tokenA configA; decide +kernel)
theorem addrs_dep2 : StepAddrs dep2A := by
  constructor <;> (unfold dep2A txAccounts treeA tokenA configA; decide +kernel)
theorem addrs_wd2 : StepAddrs wd2A := by
  constructor <;> (unfold wd2A txAccounts treeA tokenA configA; decide +kernel)
theorem addrs_wd3 : StepAddrs wd3A := by
  constructor <;> (unfold wd3A txAccounts treeA tokenA configA; decide +kernel)
theorem addrs_dep3 : StepAddrs dep3A := by
  constructor <;> (unfold dep3A txAccounts treeA tokenA configA; decide +kernel)

/-- The accounts the run touches before each step that needs fresh accounts. -/
abbrev touched₃ : List Pubkey := [treeA, tokenA, configA, adminKey, pk 1#u8]
abbrev touched₄ : List Pubkey := dep1A.nullifier0 :: touched₃
abbrev touched₅ : List Pubkey := dep1A.nullifier1 :: pk 4#u8 :: touched₄
abbrev touched₆ : List Pubkey :=
  wd1A.nullifier0 :: wd1A.nullifier1 :: pk 5#u8 :: pk 6#u8 :: touched₅
abbrev touched₇ : List Pubkey := dep2A.nullifier0 :: touched₆
abbrev touched₈ : List Pubkey := dep2A.nullifier1 :: touched₇
abbrev touched₉ : List Pubkey :=
  wd2A.nullifier0 :: wd2A.nullifier1 :: pk 7#u8 :: pk 8#u8 :: touched₈

/-- Each address an outside action pays into for the first time is untouched before it; each
    `transact` instruction's other nullifier accounts (and its payees) are untouched before it. -/
theorem run_addrs :
    dep1A.nullifier0 ∉ touched₃
    ∧ (∀ k ∈ [dep1A.nullifier1, dep1A.nullifier2, dep1A.nullifier3, pk 4#u8], k ∉ touched₄)
    ∧ (∀ k ∈ [wd1A.nullifier0, wd1A.nullifier1, wd1A.nullifier2, wd1A.nullifier3, pk 5#u8,
        pk 6#u8], k ∉ touched₅)
    ∧ dep2A.nullifier0 ∉ touched₆
    ∧ (∀ k ∈ [dep2A.nullifier1, dep2A.nullifier2, dep2A.nullifier3], k ∉ touched₇)
    ∧ (∀ k ∈ [wd2A.nullifier0, wd2A.nullifier1, wd2A.nullifier2, wd2A.nullifier3, pk 7#u8,
        pk 8#u8], k ∉ touched₈)
    ∧ (∀ k ∈ [wd3A.nullifier0, wd3A.nullifier1, wd3A.nullifier2, wd3A.nullifier3, pk 10#u8,
        pk 11#u8], k ∉ touched₉)
    ∧ (∀ k ∈ [dep3A.nullifier0, dep3A.nullifier1, dep3A.nullifier2, dep3A.nullifier3],
        k ∉ touched₉) := by
  unfold touched₉ touched₈ touched₇ touched₆ touched₅ touched₄ touched₃ dep1A wd1A dep2A wd2A
    wd3A dep3A txAccounts treeA tokenA configA
  decide +kernel

/-! ## The code's tree is the spec's tree of the run's leaves -/

/-- The tree `initialize` writes is the spec's empty tree. -/
theorem ex_init_toTree {s₁ : State} {tree : merkle_tree.MerkleTreeAccount} {lt : U64}
    (hinit : execInitialize deployment exS0 adminEnv exInitA = .ok s₁)
    (hT : s₁ treeA = ⟨lt, deployment.programId, .treeAccount tree⟩) :
    toTree tree = Spec.initTree := by
  have hpid : deployment.programId ≠ systemProgram := by unfold deployment; decide +kernel
  obtain ⟨-, params, -, -, -, -, -, hw, -⟩ := init_between (rent := rent)
    (singleton_pdas_distinct_of _ _ _ ex_fixed_addresses) hpid rfl (adminTx_rentPositive _ rfl)
    (fun k h => exGenesis k h.1) exHashesAgree.zeroBytes_agree hinit
  have ht : (toWorld deployment rent s₁).state.tree = toTree tree := by
    show toTree (s₁.treeAccount deployment.treeAddress) = _
    congr 1
    show (match (s₁ treeA).data with | .treeAccount t => t | _ => _) = tree
    rw [hT]
  rw [← ht, hw]
  rfl

theorem foldAppend_append2 (cs : List ℕ) (a b : ℕ) :
    Spec.foldAppend (leavesF (cs ++ [a, b])) Spec.initTree =
      Spec.appendEffects (b : Spec.F)
        (Spec.appendEffects (a : Spec.F) (Spec.foldAppend (leavesF cs) Spec.initTree)) := by
  simp [leavesF, Spec.foldAppend, List.foldl_append]

/-- After appending `enc a` and `enc b`, a tree that is the spec's tree of the leaves `cs` is the
    spec's tree of `cs ++ [a, b]`, with the facts the next instruction needs. -/
theorem tree_after_appends {t t1 t' : merkle_tree.MerkleTreeAccount}
    {p1 p2 : alloc.vec.Vec (Std.Array U8 32#usize)} {cs : List ℕ} {a b : ℕ}
    (ha : a < bn254ScalarModulus) (hb : b < bn254ScalarModulus)
    (hT : toTree t = Spec.foldAppend (leavesF cs) Spec.initTree)
    (hshape : TreeShape t) (hsubs : ∀ j : Fin 26, Canonical t.subtrees.val[j.val]!)
    (h1 : merkle_tree.append exHasher (enc a) t = ok (.Ok p1, t1))
    (h2 : merkle_tree.append exHasher (enc b) t1 = ok (.Ok p2, t')) :
    toTree t' = Spec.foldAppend (leavesF (cs ++ [a, b])) Spec.initTree ∧ TreeShape t' ∧
      (∀ j : Fin 26, Canonical t'.subtrees.val[j.val]!) ∧
      t'.next_index.val = t.next_index.val + 2 ∧ t'.max_deposit_amount = t.max_deposit_amount ∧
      t'.bump = t.bump := by
  obtain ⟨e1, s1, -, n1, -, m1, b1⟩ :=
    append_ok' deployment exHashesAgree _ t t1 p1 hshape hsubs (canonical_enc ha) h1
  have sub1 := append_subtrees_canonical' deployment exHashesAgree _ t t1 p1 hshape hsubs
    (canonical_enc ha) h1
  obtain ⟨e2, s2, -, n2, -, m2, b2⟩ :=
    append_ok' deployment exHashesAgree _ t1 t' p2 s1 sub1 (canonical_enc hb) h2
  have sub2 := append_subtrees_canonical' deployment exHashesAgree _ t1 t' p2 s1 sub1
    (canonical_enc hb) h2
  refine ⟨?_, s2, sub2, by omega, m2.trans m1, b2.trans b1⟩
  rw [e2, e1, hT, toF_enc ha, toF_enc hb, foldAppend_append2]

/-- The root a run's instruction sends is a known root of the spec's tree of its leaves. -/
theorem rootNat_known (cs : List ℕ) (hlen : cs.length < 2 ^ 26) :
    ((rootNat cs : ℕ) : Spec.F) ∈ Set.range (Spec.foldAppend (leavesF cs) Spec.initTree).history := by
  have h := (Spec.foldAppend_spec (leavesF cs) (by simpa [leavesF] using hlen)).2.1
  rw [treeHash_leavesF] at h
  have hr : rootNat cs = natTH cs 26 0 := by unfold rootNat; rfl
  rw [hr, ← h]
  exact Spec.foldAppend_root_mem_history _

/-- The current root of a `foldAppend` tree is stored at its current root index. -/
theorem foldAppend_history_rootIndex (cs : List Spec.F) :
    (Spec.foldAppend cs Spec.initTree).history (Spec.foldAppend cs Spec.initTree).rootIndex =
      (Spec.foldAppend cs Spec.initTree).root := by
  induction cs using List.reverseRecOn with
  | nil => rfl
  | append_singleton ys y _ =>
    have : Spec.foldAppend (ys ++ [y]) Spec.initTree =
        Spec.appendEffects y (Spec.foldAppend ys Spec.initTree) := by simp [Spec.foldAppend]
    rw [this, Spec.appendEffects_history]
    exact Function.update_self _ _ _

/-- **An older root stays known**: after two more leaves, the root of the tree with leaves `cs`
    is still in the root history (it holds 100 roots). -/
theorem rootNat_known_older (cs : List ℕ) (a b : ℕ) (hlen : cs.length < 2 ^ 26) :
    ((rootNat cs : ℕ) : Spec.F) ∈
      Set.range (Spec.foldAppend (leavesF (cs ++ [a, b])) Spec.initTree).history := by
  set T := Spec.foldAppend (leavesF cs) Spec.initTree with hT
  have h := (Spec.foldAppend_spec (leavesF cs) (by simpa [leavesF] using hlen)).2.1
  rw [treeHash_leavesF] at h
  have hr : rootNat cs = natTH cs 26 0 := by unfold rootNat; rfl
  refine ⟨T.rootIndex, ?_⟩
  rw [foldAppend_append2, Spec.appendEffects_history, Spec.appendEffects_history]
  have e1 : T.rootIndex ≠ (Spec.appendEffects (a : Spec.F) T).rootIndex + 1 := by
    show T.rootIndex ≠ T.rootIndex + 1 + 1
    intro e; have := congrArg Fin.val e; simp [Fin.val_add] at this; omega
  have e2 : T.rootIndex ≠ T.rootIndex + 1 := by
    intro e; have := congrArg Fin.val e; simp [Fin.val_add] at this; omega
  rw [Function.update_of_ne e1, Function.update_of_ne e2, hT, foldAppend_history_rootIndex, hr,
    ← h]

theorem rootNat_ne_zero {cs : List ℕ} (hM : ∀ c ∈ cs, c ≤ 100) :
    ((rootNat cs : ℕ) : Spec.F) ≠ 0 := by
  intro h
  have := natCast_inj_lt (rootNat_lt hM) (by unfold Spec.p; norm_num)
    (h.trans Nat.cast_zero.symm)
  exact absurd this (Nat.pos_iff_ne_zero.mp (rootNat_pos cs))

/-! ## Small helpers -/

theorem toF_encS {n : ℕ} (h : n < 1000) : toF (enc n) = (n : Spec.F) :=
  toF_enc (by unfold bn254ScalarModulus; omega)

theorem canonical_encS {n : ℕ} (h : n < 1000) : Canonical (enc n) :=
  canonical_enc (by unfold bn254ScalarModulus; omega)

theorem toF_encS_ne {a b : ℕ} (ha : a < 1000) (hb : b < 1000) (hab : a ≠ b) :
    toF (enc a) ≠ toF (enc b) := by
  rw [toF_encS ha, toF_encS hb]
  intro h
  exact hab (natCast_inj_lt (by unfold Spec.p; omega) (by unfold Spec.p; omega) h)

/-- No account of the example genesis but the user's and the admin's holds anything. -/
theorem exS0_default {k : Pubkey} (h1 : k ≠ pk 1#u8) (h2 : k ≠ adminKey) :
    exS0 k = Account.default := by
  unfold exS0; rw [if_neg (by tauto)]

/-- An account outside `L` is untouched, so an account in a list of fresh ones is. -/
theorem fresh_of {s : State} {L : List Pubkey} (hO : ∀ k ∉ L, s k = Account.default)
    {F : List Pubkey} (hF : ∀ k ∈ F, k ∉ L) {k : Pubkey} (hk : k ∈ F) : s k = Account.default :=
  hO k (hF k hk)

/-- Setting an account to one of the program's keeps `ProgramOrPlain`. -/
theorem programOrPlain_set {s : State} {k : Pubkey} {acc : Account}
    (h : ProgramOrPlain deployment s) (ho : acc.owner = deployment.programId)
    (hd : acc.data.isProgramData = true) : ProgramOrPlain deployment (s.set k acc) := by
  intro k'
  by_cases e : k' = k
  · subst e; rw [State.set_same]; exact Or.inl ⟨ho, hd⟩
  · rw [State.set_other _ _ e]; exact h k'

/-- Setting an account to a plain one keeps `ProgramOrPlain`. -/
theorem programOrPlain_set_plain {s : State} {k : Pubkey} {l : U64}
    (h : ProgramOrPlain deployment s) :
    ProgramOrPlain deployment (s.set k ⟨l, systemProgram, .empty⟩) := by
  intro k'
  by_cases e : k' = k
  · subst e; rw [State.set_same]; exact Or.inr ⟨rfl, rfl⟩
  · rw [State.set_other _ _ e]; exact h k'

/-- Where every account is the program's or a plain one, no account outside the program holds
    program data. -/
theorem nonProgram_of {s : State} (h : ProgramOrPlain deployment s) :
    ∀ k, (s k).owner ≠ deployment.programId → (s k).data.isProgramData = false := by
  intro k hk
  rcases h k with ⟨h, -⟩ | ⟨-, h⟩
  · exact absurd h hk
  · rw [h]; rfl

/-- An accepted `transact` instruction keeps `ProgramOrPlain` (`programOrPlain_transact`, read
    through `step`). -/
theorem programOrPlain_step {s s' : State} {a : TransactAccounts} {proof : transact.Proof}
    {ext : I64} {fee : U64} {out1 out2 : Slice U8} {events : List CommitmentData}
    (h : ProgramOrPlain deployment s)
    (hx : step deployment s txEnv (.transact a proof ext fee out1 out2) = .ok (s', events)) :
    ProgramOrPlain deployment s' :=
  programOrPlain_transact h hx

/-- Membership of an account in one of the run's lists of accounts. -/
local macro "mem_tac" : tactic =>
  `(tactic| simp [dep1A, wd1A, dep2A, wd2A, wd3A, dep3A, txAccounts])

/-! ## The code run -/

/-- **The example code run up to its first withdrawal is accepted**, step by step, and its last
    state has what the rest of the run needs: the program's three accounts, the signer, the first
    deposit's fee recipient and first nullifier account, every other account untouched, the tree
    of the first four leaves, and the admin's settings. -/
theorem firstSteps_ok :
    ∃ (s₁ s₂ s₃ s₄ s₅ s₆ : State) (e₅ e₆ : List CommitmentData)
      (tree₆ : merkle_tree.MerkleTreeAccount) (token : admin.TreeTokenAccount)
      (config₂ : admin.GlobalConfig),
      step deployment exS0 adminEnv (.initialize exInitA) = .ok (s₁, []) ∧
      step deployment s₁ adminEnv udlIx = .ok (s₂, []) ∧
      step deployment s₂ adminEnv ugcIx = .ok (s₃, []) ∧
      EnvStep deployment.programId s₃ s₄ ∧
      step deployment s₄ txEnv dep1Ix = .ok (s₅, e₅) ∧
      step deployment s₅ txEnv wd1Ix = .ok (s₆, e₆) ∧
      (s₄ tokenA).lamports.val = 43 ∧ (s₄ dep1A.nullifier0).lamports.val = 3 ∧
      (s₄ dep1A.nullifier1).lamports.val = 0 ∧
      s₆ treeA = ⟨4137#u64, deployment.programId, .treeAccount tree₆⟩ ∧
      s₆ tokenA = ⟨45#u64, deployment.programId, .treeToken token⟩ ∧
      s₆ configA = ⟨49#u64, deployment.programId, .globalConfig config₂⟩ ∧
      s₆ (pk 1#u8) = ⟨9958#u64, systemProgram, .empty⟩ ∧
      s₆ (pk 4#u8) = ⟨1#u64, systemProgram, .empty⟩ ∧
      s₆ dep1A.nullifier0 = ⟨10#u64, deployment.programId, .nullifier 0#u8⟩ ∧
      (∀ k ∉ touched₆, s₆ k = Account.default) ∧ ProgramOrPlain deployment s₆ ∧
      toTree tree₆ = Spec.foldAppend (leavesF leaves₄) Spec.initTree ∧ TreeShape tree₆ ∧
      (∀ j : Fin 26, Canonical tree₆.subtrees.val[j.val]!) ∧ tree₆.next_index.val = 4 ∧
      tree₆.max_deposit_amount.val = 7 ∧ tree₆.bump = 255#u8 ∧ token.bump = 255#u8 ∧
      config₂.bump = 255#u8 ∧ config₂.deposit_fee_rate.val = 0 ∧
      config₂.withdrawal_fee_rate.val = 5000 ∧ config₂.fee_error_margin.val = 0 := by
  obtain ⟨s₁, tree, token, config, hinit, hT, hK, hC, hP, hO, hshape, hroots, hsubs, -, hTn,
    hTb, -, hkb, hcb, hdr, -, -⟩ := ex_init_ok
  have hpid : deployment.programId ≠ systemProgram := by unfold deployment; decide +kernel
  obtain ⟨g1, g2, g3, g4, g5, g6, -, a1, a2, a3, a4⟩ := addr_facts
  obtain ⟨fr₄, fr₅, fr₆, fr₇, fr₈, fr₉, frG3, frDep⟩ := run_addrs
  have htree₀ : toTree tree = Spec.foldAppend (leavesF []) Spec.initTree := ex_init_toTree hinit hT
  have h1 : step deployment exS0 adminEnv (.initialize exInitA) = .ok (s₁, []) := by
    show (do let s' ← execInitialize deployment exS0 adminEnv exInitA; pure (s', [])) = _
    rw [hinit]; rfl
  -- 2. the deposit-limit change
  set tree₂ : merkle_tree.MerkleTreeAccount := { tree with max_deposit_amount := 7#u64 }
    with htree₂
  set s₂ := s₁.set treeA ⟨4137#u64, deployment.programId, .treeAccount tree₂⟩ with hs₂
  have h2 : step deployment s₁ adminEnv udlIx = .ok (s₂, []) :=
    ex_admin_step hT hTb (ex_init_authority hinit hT)
  -- 3. the fee-settings change
  have hC₂ : s₂ configA = ⟨49#u64, deployment.programId, .globalConfig config⟩ := by
    rw [hs₂, State.set_other _ _ (Ne.symm g5)]; exact hC
  set config₂ : admin.GlobalConfig :=
    { config with withdrawal_fee_rate := 5000#u16, fee_error_margin := 0#u16 } with hconfig₂
  set s₃ := s₂.set configA ⟨49#u64, deployment.programId, .globalConfig config₂⟩ with hs₃
  have h3 : step deployment s₂ adminEnv ugcIx = .ok (s₃, []) :=
    ex_ugc_step hC₂ hcb (ex_init_config_authority hinit hC)
  have pp₃ : ProgramOrPlain deployment s₃ :=
    programOrPlain_set (programOrPlain_set (ex_init_programOrPlain h1) rfl rfl) rfl rfl
  have hO₃ : ∀ k ∉ touched₃, s₃ k = Account.default := by
    intro k hk
    simp only [touched₃, List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
    obtain ⟨e1, e2, e3, e4, e5⟩ := hk
    rw [hs₃, State.set_other _ _ e3, hs₂, State.set_other _ _ e1, hO k e1 e2 e3 e4,
      exS0_default e5 e4]
  -- 4. the first outside action: 1 lamport to the pool, 3 to the first deposit's first
  --    nullifier address
  have hK₃ : s₃ tokenA = ⟨42#u64, deployment.programId, .treeToken token⟩ := by
    rw [hs₃, State.set_other _ _ g6, hs₂, State.set_other _ _ (Ne.symm g4)]; exact hK
  obtain ⟨⟨d01, d02, d03, d04⟩, ⟨d11, d12, d13, d14⟩, -, -, ⟨q1, q2, q3, q4, q5, -⟩, -⟩ :=
    addrs_dep1
  have hN₃ : s₃ dep1A.nullifier0 = Account.default := hO₃ _ fr₄
  set s₄ := (s₃.set tokenA ⟨43#u64, deployment.programId, .treeToken token⟩).set dep1A.nullifier0
    ⟨3#u64, systemProgram, .empty⟩ with hs₄
  have h4 : EnvStep deployment.programId s₃ s₄ :=
    ex_outside_env hK₃ (by decide) (by rw [hN₃]; exact Ne.symm hpid) d02 (nonProgram_of pp₃)
  have pp₄ : ProgramOrPlain deployment s₄ :=
    programOrPlain_set_plain (programOrPlain_set pp₃ rfl rfl)
  have hT₄ : s₄ treeA = ⟨4137#u64, deployment.programId, .treeAccount tree₂⟩ := by
    rw [hs₄, State.set_other _ _ (Ne.symm d01), State.set_other _ _ g4, hs₃,
      State.set_other _ _ g5, hs₂, State.set_same]
  have hK₄ : s₄ tokenA = ⟨43#u64, deployment.programId, .treeToken token⟩ := by
    rw [hs₄, State.set_other _ _ (Ne.symm d02), State.set_same]
  have hC₄ : s₄ configA = ⟨49#u64, deployment.programId, .globalConfig config₂⟩ := by
    rw [hs₄, State.set_other _ _ (Ne.symm d03), State.set_other _ _ (Ne.symm g6), hs₃,
      State.set_same]
  have hP₄ : s₄ (pk 1#u8) = ⟨10000#u64, systemProgram, .empty⟩ := by
    rw [hs₄, State.set_other _ _ (Ne.symm d04), State.set_other _ _ (Ne.symm g2), hs₃,
      State.set_other _ _ (Ne.symm g3), hs₂, State.set_other _ _ (Ne.symm g1),
      hO _ (Ne.symm g1) (Ne.symm g2) (Ne.symm g3) a4]
    unfold exS0; rw [if_pos (Or.inl rfl)]
  have hN₄ : s₄ dep1A.nullifier0 = ⟨3#u64, systemProgram, .empty⟩ := by rw [hs₄, State.set_same]
  have hO₄ : ∀ k ∉ touched₄, s₄ k = Account.default := by
    intro k hk
    simp only [touched₄, touched₃, List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
    obtain ⟨e0, e1, e2, e3, e4, e5⟩ := hk
    rw [hs₄, State.set_other _ _ e0, State.set_other _ _ e2]
    exact hO₃ k (by simp [touched₃, e1, e2, e3, e4, e5])
  have hZ₄ : s₄ dep1A.nullifier1 = Account.default := fresh_of hO₄ fr₅ (by mem_tac)
  -- 5. the first deposit: the identical notes A and B, with a fee of 1
  have hcfg : config₂.deposit_fee_rate.val = 0 := hdr
  obtain ⟨s₅, e₅, tree₅, h5, hT₅, hK₅, hP₅, hFR₅, ⟨hn5l, hn5o, hn5d⟩, hF₅, p1, p2, t1, hap1,
    hap2⟩ :=
    deposit_step (root := enc (rootNat [])) (pubAmt := enc 4) (c0 := enc 39) (c1 := enc 39)
      addrs_dep1
      ⟨canonical_enc (rootNat_lt (by simp)), canonical_encS (by decide),
        canonical_encS (by decide), canonical_encS (by decide), canonical_encS (by decide),
        canonical_encS (by decide)⟩
      (toF_encS_ne (by decide) (by decide) (by decide)) (ext := 5#i64) (fee := 1#u64) (amt := 5)
      (by simp) (by simp) (by decide) (by rw [toF_encS (by decide)]; norm_num) s₄ tree₂ token
      config₂ 4137#u64 49#u64 43#u64 47#u64 10000#u64 9978#u64 3#u64 0#u64 1#u64 (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) hT₄ hK₄ hC₄ hP₄
      (fresh_of hO₄ fr₅ (by mem_tac)) hN₄ hZ₄
      (fresh_of hO₄ fr₅ (by mem_tac)) (fresh_of hO₄ fr₅ (by mem_tac)) hshape hroots hsubs
      (by rw [toF_enc (rootNat_lt (by simp)), show toTree tree₂ = toTree tree from rfl, htree₀]
          exact rootNat_known [] (by simp))
      (by rw [toF_enc (rootNat_lt (by simp))]; exact rootNat_ne_zero (by simp))
      (by show tree.next_index.val ≤ _; rw [hTn]; decide) hTb
      (by show 5 ≤ (7#u64 : U64).val; decide) hkb hcb hcfg
      (by show (5000#u16 : U16).val ≤ 10000; decide) (by show (0#u16 : U16).val ≤ 10000; decide)
  have h5' : step deployment s₄ txEnv dep1Ix = .ok (s₅, e₅) := h5
  have hN₅ : s₅ dep1A.nullifier0 = ⟨10#u64, deployment.programId, .nullifier 0#u8⟩ :=
    acct_eq _ _ _ _ (by rw [hn5l]; decide) hn5o hn5d
  have hC₅ : s₅ configA = ⟨49#u64, deployment.programId, .globalConfig config₂⟩ := by
    rw [hF₅ configA (Ne.symm g5) (Ne.symm g6) g3 (Ne.symm d03) (Ne.symm d13) (Ne.symm q3), hC₄]
  have hO₅ : ∀ k ∉ touched₅, s₅ k = Account.default := by
    intro k hk
    simp only [touched₅, touched₄, touched₃, List.mem_cons, List.not_mem_nil, or_false,
      not_or] at hk
    obtain ⟨e7, e8, e6, e1, e2, e3, e4, e5⟩ := hk
    rw [hF₅ k e1 e2 e5 e6 e7 e8]
    exact hO₄ k (by simp [touched₄, touched₃, e1, e2, e3, e4, e5, e6])
  obtain ⟨htree₅, hsh₅, hsub₅, hn₅, hm₅, hb₅⟩ := tree_after_appends (t := tree₂) (cs := [])
    (by decide) (by decide) (by rw [show toTree tree₂ = toTree tree from rfl, htree₀])
    (show TreeShape tree₂ from hshape)
    (show ∀ j : Fin 26, Canonical tree₂.subtrees.val[j.val]! from hsubs)
    hap1 hap2
  have hrun₅ : Run deployment exS0 [.program adminEnv (.initialize exInitA) [],
      .program adminEnv udlIx [], .program adminEnv ugcIx [], .env, .program txEnv dep1Ix e₅]
      s₅ :=
    .program h1 adminTx_rentPositive (.program h2 adminTx_rentPositive
      (.program h3 adminTx_rentPositive (.env h4 (.program h5' exTx_rentPositive (.nil _)))))
  have wf₅ := wf_reachable exGenesis hrun₅ hpid exHashesAgree
  have hold₅ : HoldsTree deployment.programId s₅ treeA tree₅ := by
    unfold HoldsTree; rw [hT₅]; exact ⟨rfl, rfl⟩
  -- 6. the withdrawal spending A and B: 1 lamport to `pk 5`, a fee of 1 to `pk 6`, change C
  obtain ⟨s₆, e₆, tree₆, h6, hT₆, hK₆, hP₆, -, -, hF₆, q1', q2', u1, haq1, haq2⟩ :=
    withdrawal_step (root := enc (rootNat leaves₂)) (pubAmt := minus 2) (c0 := enc 43)
      (c1 := enc 46) addrs_wd1
      ⟨canonical_enc (rootNat_lt (by simp [leaves₂])), canonical_minus (by decide) (by decide),
        canonical_encS (by decide), canonical_encS (by decide), canonical_encS (by decide),
        canonical_encS (by decide)⟩
      (toF_encS_ne (by decide) (by decide) (by decide)) (ext := (-1)#i64) (fee := 1#u64) (t := 2)
      (by simp) (by simp) (by decide) (toF_minus (by decide) (by decide)) s₅ tree₅ token config₂
      4137#u64 49#u64 47#u64 45#u64 9978#u64 9958#u64 (by simp) (by simp) (by simp) (by simp)
      hT₅ hK₅ hC₅ hP₅
      (fresh_of hO₅ fr₆ (by mem_tac)) (fresh_of hO₅ fr₆ (by mem_tac))
      (fresh_of hO₅ fr₆ (by mem_tac)) (fresh_of hO₅ fr₆ (by mem_tac))
      (fresh_of hO₅ fr₆ (by mem_tac)) (fresh_of hO₅ fr₆ (by mem_tac))
      hsh₅ (wf₅.storedRoots _ _ hold₅).2 hsub₅
      (by rw [toF_enc (rootNat_lt (by simp [leaves₂])), htree₅]
          exact rootNat_known leaves₂ (by simp [leaves₂]))
      (by rw [toF_enc (rootNat_lt (by simp [leaves₂]))]; exact rootNat_ne_zero (by simp [leaves₂]))
      (by rw [hn₅, show tree₂.next_index = tree.next_index from rfl, hTn]; decide)
      (by rw [hb₅]; exact hTb) hkb hcb (by rw [hcfg]; decide)
      (by show (5000#u16 : U16).val ≤ 10000; decide) (by show (0#u16 : U16).val ≤ 10000; decide)
      (by unfold WithdrawalFeeOk; simp [hconfig₂])
  have h6' : step deployment s₅ txEnv wd1Ix = .ok (s₆, e₆) := h6
  obtain ⟨⟨w01, w02, w03, w04⟩, ⟨w11, w12, w13, w14⟩, -, ⟨r1, r2, r3, -⟩, ⟨f1, f2, f3, -⟩, -⟩ :=
    addrs_wd1
  have hC₆ : s₆ configA = ⟨49#u64, deployment.programId, .globalConfig config₂⟩ := by
    rw [hF₆ configA (Ne.symm g5) (Ne.symm g6) g3 (Ne.symm w03) (Ne.symm w13) (Ne.symm r3)
      (Ne.symm f3), hC₅]
  -- the first deposit's fee recipient and first nullifier account are none of the withdrawal's
  -- accounts
  have hne₆ : ∀ x ∈ touched₅, ∀ k ∈ [wd1A.nullifier0, wd1A.nullifier1, wd1A.nullifier2,
      wd1A.nullifier3, pk 5#u8, pk 6#u8], x ≠ k := fun x hx k hk e => fr₆ k hk (e ▸ hx)
  have hp4 : pk 4#u8 ∈ touched₅ := by simp [touched₅]
  have hn1 : dep1A.nullifier0 ∈ touched₅ := by simp [touched₅, touched₄]
  have hFR₆ : s₆ (pk 4#u8) = ⟨1#u64, systemProgram, .empty⟩ := by
    rw [hF₆ (pk 4#u8) q1 q2 q4 (hne₆ _ hp4 _ (by mem_tac)) (hne₆ _ hp4 _ (by mem_tac))
      (hne₆ _ hp4 _ (by mem_tac)) (hne₆ _ hp4 _ (by mem_tac)), hFR₅]
  have hN₆ : s₆ dep1A.nullifier0 = ⟨10#u64, deployment.programId, .nullifier 0#u8⟩ := by
    rw [hF₆ _ d01 d02 d04 (hne₆ _ hn1 _ (by mem_tac)) (hne₆ _ hn1 _ (by mem_tac))
      (hne₆ _ hn1 _ (by mem_tac)) (hne₆ _ hn1 _ (by mem_tac)), hN₅]
  have hO₆ : ∀ k ∉ touched₆, s₆ k = Account.default := by
    intro k hk
    simp only [touched₆, touched₅, touched₄, touched₃, List.mem_cons, List.not_mem_nil, or_false,
      not_or] at hk
    obtain ⟨e9, e10, e11, e12, e7, e8, e6, e1, e2, e3, e4, e5⟩ := hk
    rw [hF₆ k e1 e2 e5 e9 e10 e11 e12]
    exact hO₅ k (by simp [touched₅, touched₄, touched₃, e1, e2, e3, e4, e5, e6, e7, e8])
  obtain ⟨htree₆, hsh₆, hsub₆, hn₆, hm₆, hb₆⟩ := tree_after_appends (t := tree₅) (cs := leaves₂)
    (by decide) (by decide) htree₅ hsh₅ hsub₅ haq1 haq2
  have pp₆ : ProgramOrPlain deployment s₆ := programOrPlain_step (programOrPlain_step pp₄ h5) h6
  refine ⟨s₁, s₂, s₃, s₄, s₅, s₆, e₅, e₆, tree₆, token, config₂, h1, h2, h3, h4, h5', h6',
    by rw [hK₄]; rfl, by rw [hN₄]; rfl, by rw [hZ₄]; rfl, hT₆, hK₆, hC₆, hP₆, hFR₆, hN₆, hO₆, pp₆,
    htree₆, hsh₆, hsub₆, ?_, ?_, ?_, hkb, hcb, hcfg, rfl, rfl⟩
  · rw [hn₆, hn₅, show tree₂.next_index = tree.next_index from rfl, hTn]; rfl
  · rw [hm₆, hm₅]; rfl
  · rw [hb₆, hb₅]; exact hTb

/-- **The example code run is accepted**, step by step, and its last state has what the
    `transact` instructions after it need: the program's three accounts, the signer, the deposits'
    fee recipient, every other account untouched, every account the program's or a plain one, the
    tree of the eight leaves, and the admin's settings. -/
theorem lastSteps_ok :
    ∃ (s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ : State) (e₅ e₆ e₈ e₉ : List CommitmentData)
      (tree₉ : merkle_tree.MerkleTreeAccount) (token : admin.TreeTokenAccount)
      (config₂ : admin.GlobalConfig),
      step deployment exS0 adminEnv (.initialize exInitA) = .ok (s₁, []) ∧
      step deployment s₁ adminEnv udlIx = .ok (s₂, []) ∧
      step deployment s₂ adminEnv ugcIx = .ok (s₃, []) ∧
      EnvStep deployment.programId s₃ s₄ ∧
      step deployment s₄ txEnv dep1Ix = .ok (s₅, e₅) ∧
      step deployment s₅ txEnv wd1Ix = .ok (s₆, e₆) ∧
      EnvStep deployment.programId s₆ s₇ ∧
      step deployment s₇ txEnv dep2Ix = .ok (s₈, e₈) ∧
      step deployment s₈ txEnv wd2Ix = .ok (s₉, e₉) ∧
      -- what the outside actions pay
      (s₄ tokenA).lamports.val = 43 ∧ (s₄ dep1A.nullifier0).lamports.val = 3 ∧
      (s₄ dep1A.nullifier1).lamports.val = 0 ∧
      (s₆ dep1A.nullifier0).lamports.val = 10 ∧ (s₇ dep1A.nullifier0).lamports.val = 11 ∧
      (s₇ dep2A.nullifier0).lamports.val = 12 ∧
      -- the last state
      s₉ treeA = ⟨4137#u64, deployment.programId, .treeAccount tree₉⟩ ∧
      s₉ tokenA = ⟨45#u64, deployment.programId, .treeToken token⟩ ∧
      s₉ configA = ⟨49#u64, deployment.programId, .globalConfig config₂⟩ ∧
      s₉ (pk 1#u8) = ⟨9926#u64, systemProgram, .empty⟩ ∧
      s₉ (pk 4#u8) = ⟨1#u64, systemProgram, .empty⟩ ∧
      (∀ k ∉ touched₉, s₉ k = Account.default) ∧ ProgramOrPlain deployment s₉ ∧
      toTree tree₉ = Spec.foldAppend (leavesF leaves₈) Spec.initTree ∧ TreeShape tree₉ ∧
      (∀ j : Fin 100, Canonical tree₉.root_history.val[j.val]!) ∧
      (∀ j : Fin 26, Canonical tree₉.subtrees.val[j.val]!) ∧ tree₉.next_index.val = 8 ∧
      tree₉.max_deposit_amount.val = 7 ∧ tree₉.bump = 255#u8 ∧ token.bump = 255#u8 ∧
      config₂.bump = 255#u8 ∧ config₂.deposit_fee_rate.val = 0 ∧
      config₂.withdrawal_fee_rate.val = 5000 ∧ config₂.fee_error_margin.val = 0 := by
  obtain ⟨s₁, s₂, s₃, s₄, s₅, s₆, e₅, e₆, tree₆, token, config₂, h1, h2, h3, h4, h5', h6', hpool₄,
    hnf₄, hz₄, hT₆, hK₆, hC₆, hP₆, hFR₆, hN₆, hO₆, pp₆, htree₆, hsh₆, hsub₆, hn₆, hm₆, hb₆, hkb,
    hcb, hcfg, hwr, hmr⟩ := firstSteps_ok
  have hpid : deployment.programId ≠ systemProgram := by unfold deployment; decide +kernel
  obtain ⟨g1, g2, g3, g4, g5, g6, -⟩ := addr_facts
  obtain ⟨-, -, -, fr₇, fr₈, fr₉, frG3, frDep⟩ := run_addrs
  obtain ⟨⟨d01, d02, d03, d04⟩, -, -, -, ⟨q1, q2, q3, q4, q5, -⟩, -⟩ := addrs_dep1
  -- 7. the second outside action: 1 lamport to the first deposit's first nullifier account, 12
  --    to the second deposit's first nullifier address
  obtain ⟨⟨y01, y02, y03, y04⟩, ⟨y11, y12, y13, y14⟩, -, -, ⟨z1, z2, z3, z4, z5, -⟩, -⟩ :=
    addrs_dep2
  have hM₆ : s₆ dep2A.nullifier0 = Account.default := hO₆ _ fr₇
  have hMN : dep2A.nullifier0 ≠ dep1A.nullifier0 := fun e =>
    fr₇ (by rw [e]; simp [touched₆, touched₅, touched₄])
  set s₇ := (s₆.set dep1A.nullifier0 ⟨11#u64, deployment.programId, .nullifier 0#u8⟩).set
    dep2A.nullifier0 ⟨12#u64, systemProgram, .empty⟩ with hs₇
  have h7 : EnvStep deployment.programId s₆ s₇ :=
    ex_outside_env hN₆ (by decide) (by rw [hM₆]; exact Ne.symm hpid) hMN (nonProgram_of pp₆)
  have pp₇ : ProgramOrPlain deployment s₇ :=
    programOrPlain_set_plain (programOrPlain_set pp₆ rfl rfl)
  have hs₇o : ∀ k, k ≠ dep2A.nullifier0 → k ≠ dep1A.nullifier0 → s₇ k = s₆ k := fun k e1 e2 => by
    rw [hs₇, State.set_other _ _ e1, State.set_other _ _ e2]
  have hT₇ : s₇ treeA = ⟨4137#u64, deployment.programId, .treeAccount tree₆⟩ := by
    rw [hs₇o _ (Ne.symm y01) (Ne.symm d01), hT₆]
  have hK₇ : s₇ tokenA = ⟨45#u64, deployment.programId, .treeToken token⟩ := by
    rw [hs₇o _ (Ne.symm y02) (Ne.symm d02), hK₆]
  have hC₇ : s₇ configA = ⟨49#u64, deployment.programId, .globalConfig config₂⟩ := by
    rw [hs₇o _ (Ne.symm y03) (Ne.symm d03), hC₆]
  have hP₇ : s₇ (pk 1#u8) = ⟨9958#u64, systemProgram, .empty⟩ := by
    rw [hs₇o _ (Ne.symm y04) (Ne.symm d04), hP₆]
  have hFR₇ : s₇ (pk 4#u8) = ⟨1#u64, systemProgram, .empty⟩ := by
    rw [hs₇o (pk 4#u8) z5 q5, hFR₆]
  have hM₇ : s₇ dep2A.nullifier0 = ⟨12#u64, systemProgram, .empty⟩ := by
    rw [hs₇, State.set_same]
  have hN₇ : s₇ dep1A.nullifier0 = ⟨11#u64, deployment.programId, .nullifier 0#u8⟩ := by
    rw [hs₇, State.set_other _ _ (Ne.symm hMN), State.set_same]
  have hO₇ : ∀ k ∉ touched₇, s₇ k = Account.default := by
    intro k hk
    simp only [touched₇, touched₆, touched₅, touched₄, touched₃, List.mem_cons, List.not_mem_nil,
      or_false, not_or] at hk
    obtain ⟨e0, e9, e10, e11, e12, e7, e8, e6, e1, e2, e3, e4, e5⟩ := hk
    rw [hs₇o k e0 e6]
    exact hO₆ k (by simp [touched₆, touched₅, touched₄, touched₃, e1, e2, e3, e4, e5, e6, e7, e8,
      e9, e10, e11, e12])
  have hrun₇ : Run deployment exS0 [.program adminEnv (.initialize exInitA) [],
      .program adminEnv udlIx [], .program adminEnv ugcIx [], .env, .program txEnv dep1Ix e₅,
      .program txEnv wd1Ix e₆, .env] s₇ :=
    .program h1 adminTx_rentPositive (.program h2 adminTx_rentPositive
      (.program h3 adminTx_rentPositive (.env h4 (.program h5' exTx_rentPositive
        (.program h6' exTx_rentPositive (.env h7 (.nil _)))))))
  have wf₇ := wf_reachable exGenesis hrun₇ hpid exHashesAgree
  have hold₇ : HoldsTree deployment.programId s₇ treeA tree₆ := by
    unfold HoldsTree; rw [hT₇]; exact ⟨rfl, rfl⟩
  -- 8. the second deposit: note D, no fee; its first nullifier address already holds the rent
  obtain ⟨s₈, e₈, tree₈, h8, hT₈, hK₈, hP₈, hFR₈, -, hF₈, v1, v2, x1, hav1, hav2⟩ :=
    deposit_step (root := enc (rootNat leaves₄)) (pubAmt := enc 2) (c0 := enc 50)
      (c1 := enc 47) addrs_dep2
      ⟨canonical_enc (rootNat_lt (by simp [leaves₄])), canonical_encS (by decide),
        canonical_encS (by decide), canonical_encS (by decide), canonical_encS (by decide),
        canonical_encS (by decide)⟩
      (toF_encS_ne (by decide) (by decide) (by decide)) (ext := 2#i64) (fee := 0#u64) (amt := 2)
      (by simp) (by simp) (by decide) (by rw [toF_encS (by decide)]; norm_num) s₇ tree₆ token
      config₂ 4137#u64 49#u64 45#u64 47#u64 9958#u64 9946#u64 12#u64 1#u64 1#u64 (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) hT₇ hK₇ hC₇ hP₇
      hFR₇ hM₇ (fresh_of hO₇ fr₈ (by mem_tac))
      (fresh_of hO₇ fr₈ (by mem_tac)) (fresh_of hO₇ fr₈ (by mem_tac)) hsh₆
      (wf₇.storedRoots _ _ hold₇).2 hsub₆
      (by rw [toF_enc (rootNat_lt (by simp [leaves₄])), htree₆]
          exact rootNat_known leaves₄ (by simp [leaves₄]))
      (by rw [toF_enc (rootNat_lt (by simp [leaves₄]))]; exact rootNat_ne_zero (by simp [leaves₄]))
      (by rw [hn₆]; decide)
      hb₆
      (by rw [hm₆]; decide) hkb hcb hcfg
      (by rw [hwr]; decide) (by rw [hmr]; decide)
  have h8' : step deployment s₇ txEnv dep2Ix = .ok (s₈, e₈) := h8
  have hC₈ : s₈ configA = ⟨49#u64, deployment.programId, .globalConfig config₂⟩ := by
    rw [hF₈ configA (Ne.symm g5) (Ne.symm g6) g3 (Ne.symm y03) (Ne.symm y13) (Ne.symm z3), hC₇]
  have hO₈ : ∀ k ∉ touched₈, s₈ k = Account.default := by
    intro k hk
    simp only [touched₈, touched₇, touched₆, touched₅, touched₄, touched₃, List.mem_cons,
      List.not_mem_nil, or_false, not_or] at hk
    obtain ⟨e13, e0, e9, e10, e11, e12, e7, e8, e6, e1, e2, e3, e4, e5⟩ := hk
    rw [hF₈ k e1 e2 e5 e0 e13 e8]
    exact hO₇ k (by simp [touched₇, touched₆, touched₅, touched₄, touched₃, e0, e1, e2, e3, e4,
      e5, e6, e7, e8, e9, e10, e11, e12])
  obtain ⟨htree₈, hsh₈, hsub₈, hn₈, hm₈, hb₈⟩ := tree_after_appends (t := tree₆) (cs := leaves₄)
    (by decide) (by decide) htree₆ hsh₆ hsub₆ hav1 hav2
  have hrun₈ : Run deployment exS0 [.program adminEnv (.initialize exInitA) [],
      .program adminEnv udlIx [], .program adminEnv ugcIx [], .env, .program txEnv dep1Ix e₅,
      .program txEnv wd1Ix e₆, .env, .program txEnv dep2Ix e₈] s₈ :=
    .program h1 adminTx_rentPositive (.program h2 adminTx_rentPositive
      (.program h3 adminTx_rentPositive (.env h4 (.program h5' exTx_rentPositive
        (.program h6' exTx_rentPositive (.env h7 (.program h8' exTx_rentPositive (.nil _))))))))
  have wf₈ := wf_reachable exGenesis hrun₈ hpid exHashesAgree
  have hold₈ : HoldsTree deployment.programId s₈ treeA tree₈ := by
    unfold HoldsTree; rw [hT₈]; exact ⟨rfl, rfl⟩
  -- 9. the second withdrawal: C and a dummy input, against the older root of the first four
  --    leaves; 1 lamport to `pk 7`, a fee of 1 to `pk 8`
  obtain ⟨s₉, e₉, tree₉, h9, hT₉, hK₉, hP₉, -, -, hF₉, b1, b2, b3, hab1, hab2⟩ :=
    withdrawal_step (root := enc (rootNat leaves₄)) (pubAmt := minus 2) (c0 := enc 52)
      (c1 := enc 51) addrs_wd2
      ⟨canonical_enc (rootNat_lt (by simp [leaves₄])), canonical_minus (by decide) (by decide),
        canonical_encS (by decide), canonical_encS (by decide), canonical_encS (by decide),
        canonical_encS (by decide)⟩
      (toF_encS_ne (by decide) (by decide) (by decide)) (ext := (-1)#i64) (fee := 1#u64) (t := 2)
      (by simp) (by simp) (by decide) (toF_minus (by decide) (by decide)) s₈ tree₈ token config₂
      4137#u64 49#u64 47#u64 45#u64 9946#u64 9926#u64 (by simp) (by simp) (by simp) (by simp)
      hT₈ hK₈ hC₈ hP₈
      (fresh_of hO₈ fr₉ (by mem_tac)) (fresh_of hO₈ fr₉ (by mem_tac))
      (fresh_of hO₈ fr₉ (by mem_tac)) (fresh_of hO₈ fr₉ (by mem_tac))
      (fresh_of hO₈ fr₉ (by mem_tac)) (fresh_of hO₈ fr₉ (by mem_tac))
      hsh₈ (wf₈.storedRoots _ _ hold₈).2 hsub₈
      (by rw [toF_enc (rootNat_lt (by simp [leaves₄])), htree₈]
          exact rootNat_known_older leaves₄ 50 47 (by simp [leaves₄]))
      (by rw [toF_enc (rootNat_lt (by simp [leaves₄]))]; exact rootNat_ne_zero (by simp [leaves₄]))
      (by rw [hn₈, hn₆]; decide)
      (by rw [hb₈]; exact hb₆) hkb hcb (by rw [hcfg]; decide)
      (by rw [hwr]; decide) (by rw [hmr]; decide)
      (by simp [WithdrawalFeeOk, hwr, hmr])
  have h9' : step deployment s₈ txEnv wd2Ix = .ok (s₉, e₉) := h9
  obtain ⟨⟨m01, m02, m03, m04⟩, ⟨m11, m12, m13, m14⟩, -, ⟨o1, o2, o3, -⟩, ⟨t1', t2', t3', -⟩, -⟩ :=
    addrs_wd2
  have hC₉ : s₉ configA = ⟨49#u64, deployment.programId, .globalConfig config₂⟩ := by
    rw [hF₉ configA (Ne.symm g5) (Ne.symm g6) g3 (Ne.symm m03) (Ne.symm m13) (Ne.symm o3)
      (Ne.symm t3'), hC₈]
  have hne₉ : ∀ x ∈ touched₈, ∀ k ∈ [wd2A.nullifier0, wd2A.nullifier1, wd2A.nullifier2,
      wd2A.nullifier3, pk 7#u8, pk 8#u8], x ≠ k := fun x hx k hk e => fr₉ k hk (e ▸ hx)
  have hp4' : pk 4#u8 ∈ touched₈ := by simp [touched₈, touched₇, touched₆, touched₅]
  have hFR₉ : s₉ (pk 4#u8) = ⟨1#u64, systemProgram, .empty⟩ := by
    rw [hF₉ (pk 4#u8) q1 q2 q4 (hne₉ _ hp4' _ (by mem_tac)) (hne₉ _ hp4' _ (by mem_tac))
      (hne₉ _ hp4' _ (by mem_tac)) (hne₉ _ hp4' _ (by mem_tac)), hFR₈]
  have hO₉ : ∀ k ∉ touched₉, s₉ k = Account.default := by
    intro k hk
    simp only [touched₉, touched₈, touched₇, touched₆, touched₅, touched₄, touched₃, List.mem_cons,
      List.not_mem_nil, or_false, not_or] at hk
    obtain ⟨e14, e15, e16, e17, e13, e0, e9, e10, e11, e12, e7, e8, e6, e1, e2, e3, e4, e5⟩ := hk
    rw [hF₉ k e1 e2 e5 e14 e15 e16 e17]
    exact hO₈ k (by simp [touched₈, touched₇, touched₆, touched₅, touched₄, touched₃, e0, e1, e2,
      e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13])
  obtain ⟨htree₉, hsh₉, hsub₉, hn₉, hm₉, hb₉⟩ := tree_after_appends (t := tree₈) (cs := leaves₆)
    (by decide) (by decide) htree₈ hsh₈ hsub₈ hab1 hab2
  have hrun₉ : Run deployment exS0 [.program adminEnv (.initialize exInitA) [],
      .program adminEnv udlIx [], .program adminEnv ugcIx [], .env, .program txEnv dep1Ix e₅,
      .program txEnv wd1Ix e₆, .env, .program txEnv dep2Ix e₈, .program txEnv wd2Ix e₉] s₉ :=
    .program h1 adminTx_rentPositive (.program h2 adminTx_rentPositive
      (.program h3 adminTx_rentPositive (.env h4 (.program h5' exTx_rentPositive
        (.program h6' exTx_rentPositive (.env h7 (.program h8' exTx_rentPositive
          (.program h9' exTx_rentPositive (.nil _)))))))))
  have wf₉ := wf_reachable exGenesis hrun₉ hpid exHashesAgree
  have hold₉ : HoldsTree deployment.programId s₉ treeA tree₉ := by
    unfold HoldsTree; rw [hT₉]; exact ⟨rfl, rfl⟩
  have pp₉ : ProgramOrPlain deployment s₉ := programOrPlain_step (programOrPlain_step pp₇ h8) h9
  refine ⟨s₁, s₂, s₃, s₄, s₅, s₆, s₇, s₈, s₉, e₅, e₆, e₈, e₉, tree₉, token, config₂, h1, h2, h3,
    h4, h5', h6', h7, h8', h9', hpool₄, hnf₄, hz₄, by rw [hN₆]; rfl, by rw [hN₇]; rfl,
    by rw [hM₇]; rfl, hT₉, hK₉, hC₉, hP₉, hFR₉, hO₉, pp₉, htree₉, hsh₉,
    (wf₉.storedRoots _ _ hold₉).2, hsub₉, by rw [hn₉, hn₈, hn₆], by rw [hm₉, hm₈]; exact hm₆,
    by rw [hb₉, hb₈]; exact hb₆, hkb, hcb, hcfg, hwr, hmr⟩

/-- **The example code run is accepted**, step by step. After it, G3's withdrawal and the deposit
    for completeness are accepted, every account is the program's or a plain one, the signer is a
    plain account, the config has the fee settings the admin set, and the tree the deposit limit
    the admin set. -/
theorem fullRun_ok :
    ∃ (s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ : State) (e₅ e₆ e₈ e₉ : List CommitmentData),
      step deployment exS0 adminEnv (.initialize exInitA) = .ok (s₁, []) ∧
      step deployment s₁ adminEnv udlIx = .ok (s₂, []) ∧
      step deployment s₂ adminEnv ugcIx = .ok (s₃, []) ∧
      EnvStep deployment.programId s₃ s₄ ∧
      step deployment s₄ txEnv dep1Ix = .ok (s₅, e₅) ∧
      step deployment s₅ txEnv wd1Ix = .ok (s₆, e₆) ∧
      EnvStep deployment.programId s₆ s₇ ∧
      step deployment s₇ txEnv dep2Ix = .ok (s₈, e₈) ∧
      step deployment s₈ txEnv wd2Ix = .ok (s₉, e₉) ∧
      -- what the outside actions pay
      (s₄ tokenA).lamports.val = 43 ∧ (s₄ dep1A.nullifier0).lamports.val = 3 ∧
      (s₄ dep1A.nullifier1).lamports.val = 0 ∧
      (s₆ dep1A.nullifier0).lamports.val = 10 ∧ (s₇ dep1A.nullifier0).lamports.val = 11 ∧
      (s₇ dep2A.nullifier0).lamports.val = 12 ∧
      -- after the run
      (∃ s e, step deployment s₉ txEnv wd3Ix = .ok (s, e)) ∧
      (∃ s e, step deployment s₉ txEnv dep3Ix = .ok (s, e)) ∧
      ProgramOrPlain deployment s₉ ∧ s₉ (pk 1#u8) = ⟨9926#u64, systemProgram, .empty⟩ ∧
      (∃ config : admin.GlobalConfig,
        s₉ configA = ⟨49#u64, deployment.programId, .globalConfig config⟩ ∧
        config.deposit_fee_rate.val = 0 ∧ config.withdrawal_fee_rate.val = 5000 ∧
        config.fee_error_margin.val = 0) ∧
      (∃ tree : merkle_tree.MerkleTreeAccount,
        s₉ treeA = ⟨4137#u64, deployment.programId, .treeAccount tree⟩ ∧
        tree.max_deposit_amount.val = 7) := by
  obtain ⟨s₁, s₂, s₃, s₄, s₅, s₆, s₇, s₈, s₉, e₅, e₆, e₈, e₉, tree₉, token, config₂, h1, h2, h3,
    h4, h5, h6, h7, h8, h9, hpool₄, hnf₄, hz₄, hn₆, hn₇, hm₇, hT₉, hK₉, hC₉, hP₉, hFR₉, hO₉, pp₉,
    htree₉, hsh₉, hroots₉, hsub₉, hn₉, hm₉, hb₉, hkb, hcb, hcfg, hwr, hmr⟩ := lastSteps_ok
  obtain ⟨-, -, -, -, -, -, frG3, frDep⟩ := run_addrs
  refine ⟨s₁, s₂, s₃, s₄, s₅, s₆, s₇, s₈, s₉, e₅, e₆, e₈, e₉, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    hpool₄, hnf₄, hz₄, hn₆, hn₇, hm₇, ?_, ?_, pp₉, hP₉, ⟨config₂, hC₉, hcfg, hwr, hmr⟩,
    ⟨tree₉, hT₉, hm₉⟩⟩
  -- G3's withdrawal: D and a dummy input, against the older root of the first six leaves
  · obtain ⟨s, e, -, h, -⟩ :=
      withdrawal_step (root := enc (rootNat leaves₆)) (pubAmt := minus 2) (c0 := enc 53)
        (c1 := enc 55) addrs_wd3
        ⟨canonical_enc (rootNat_lt (by simp [leaves₆])), canonical_minus (by decide) (by decide),
          canonical_encS (by decide), canonical_encS (by decide), canonical_encS (by decide),
          canonical_encS (by decide)⟩
        (toF_encS_ne (by decide) (by decide) (by decide)) (ext := (-1)#i64) (fee := 1#u64)
        (t := 2) (by simp) (by simp) (by decide) (toF_minus (by decide) (by decide)) s₉ tree₉
        token config₂ 4137#u64 49#u64 45#u64 43#u64 9926#u64 9906#u64 (by simp) (by simp)
        (by simp) (by simp) hT₉ hK₉ hC₉ hP₉
        (fresh_of hO₉ frG3 (by mem_tac)) (fresh_of hO₉ frG3 (by mem_tac))
        (fresh_of hO₉ frG3 (by mem_tac)) (fresh_of hO₉ frG3 (by mem_tac))
        (fresh_of hO₉ frG3 (by mem_tac)) (fresh_of hO₉ frG3 (by mem_tac))
        hsh₉ hroots₉ hsub₉
        (by rw [toF_enc (rootNat_lt (by simp [leaves₆])), htree₉]
            exact rootNat_known_older leaves₆ 52 51 (by simp [leaves₆]))
        (by rw [toF_enc (rootNat_lt (by simp [leaves₆]))]
            exact rootNat_ne_zero (by simp [leaves₆]))
        (by rw [hn₉]; decide)
        hb₉ hkb hcb (by rw [hcfg]; decide)
        (by rw [hwr]; decide)
        (by rw [hmr]; decide)
        (by simp [WithdrawalFeeOk, hwr, hmr])
    exact ⟨s, e, h⟩
  -- the deposit for completeness: 3 lamports with a fee of 1, against the current root
  · obtain ⟨s, e, -, h, -⟩ :=
      deposit_step (root := enc (rootNat leaves₈)) (pubAmt := enc 2) (c0 := enc 59)
        (c1 := enc 62) addrs_dep3
        ⟨canonical_enc (rootNat_lt (by simp [leaves₈])), canonical_encS (by decide),
          canonical_encS (by decide), canonical_encS (by decide), canonical_encS (by decide),
          canonical_encS (by decide)⟩
        (toF_encS_ne (by decide) (by decide) (by decide)) (ext := 3#i64) (fee := 1#u64)
        (amt := 3) (by simp) (by simp) (by decide) (by rw [toF_encS (by decide)]; norm_num) s₉
        tree₉ token config₂ 4137#u64 49#u64 45#u64 47#u64 9926#u64 9903#u64 0#u64 1#u64 2#u64
        (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) hT₉ hK₉ hC₉ hP₉
        hFR₉ (fresh_of hO₉ frDep (by mem_tac)) (fresh_of hO₉ frDep (by mem_tac))
        (fresh_of hO₉ frDep (by mem_tac)) (fresh_of hO₉ frDep (by mem_tac)) hsh₉
        hroots₉ hsub₉
        (by rw [toF_enc (rootNat_lt (by simp [leaves₈])), htree₉]
            exact rootNat_known leaves₈ (by simp [leaves₈]))
        (by rw [toF_enc (rootNat_lt (by simp [leaves₈]))]
            exact rootNat_ne_zero (by simp [leaves₈]))
        (by rw [hn₉]; decide)
        hb₉
        (by rw [hm₉]; decide) hkb hcb hcfg
        (by rw [hwr]; decide)
        (by rw [hmr]; decide)
    exact ⟨s, e, h⟩

/-! ## The code run's hypotheses -/

/-- The example code run's steps, with its chain states. -/
def fullSteps (s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ : State) (e₅ e₆ e₈ e₉ : List CommitmentData) :
    List RunStep :=
  [⟨exS0, .program adminEnv (.initialize exInitA) [], s₁⟩, ⟨s₁, .program adminEnv udlIx [], s₂⟩,
   ⟨s₂, .program adminEnv ugcIx [], s₃⟩, ⟨s₃, .env, s₄⟩, ⟨s₄, .program txEnv dep1Ix e₅, s₅⟩,
   ⟨s₅, .program txEnv wd1Ix e₆, s₆⟩, ⟨s₆, .env, s₇⟩, ⟨s₇, .program txEnv dep2Ix e₈, s₈⟩,
   ⟨s₈, .program txEnv wd2Ix e₉, s₉⟩]

/-- The signer is not a program-derived address, and two different nullifiers give different
    nullifier accounts: the assumptions about one example `transact` instruction. -/
theorem txAssumptions_of {root pubAmt eh n0 n1 c0 c1 : Std.Array U8 32#usize} (hne : n0 ≠ n1) :
    TransactAssumptions deployment txEnv.toTxContext (txProof root pubAmt eh n0 n1 c0 c1) := by
  refine ⟨?_, distinctNullifiers_of_ne hne⟩
  intro seeds h
  have e : deployment.pda seeds = pk 1#u8 := List.mem_singleton.mp h
  have := congrArg (fun p : Pubkey => p.val[0]!) e
  simp only [Addresses.pda, deployment] at this
  simp [exCPA, pk] at this

theorem newAddresses_of {root pubAmt eh n0 n1 c0 c1 : Std.Array U8 32#usize} {rec feeRec : Pubkey}
    (h : StepAddrs (txAccounts n0 n1 rec feeRec)) :
    NewNullifierAddressesDiffer deployment (txProof root pubAmt eh n0 n1 c0 c1) := by
  intro x hx y hy hxy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · rfl
  · exact absurd hxy h.nf01
  · exact absurd hxy.symm h.nf01
  · rfl

/-- The seeds of an example `transact` instruction with nullifiers `n0`, `n1` derive distinct
    addresses, when the example derivation tells them apart. -/
theorem collisionFree_of {root pubAmt eh n0 n1 c0 c1 : Std.Array U8 32#usize}
    (hnd : ([deployment.pdaInput merkleTreeSeeds, deployment.pdaInput treeTokenSeeds,
      deployment.pdaInput globalConfigSeeds,
      deployment.pdaInput (nullifier0Seeds n0), deployment.pdaInput (nullifier1Seeds n1),
      deployment.pdaInput (nullifier0Seeds n1), deployment.pdaInput (nullifier1Seeds n0)].map
        deployment.createProgramAddress).Nodup) :
    TransactAddressesDistinct deployment (txProof root pubAmt eh n0 n1 c0 c1) := by
  have e0 : (txProof root pubAmt eh n0 n1 c0 c1).input_nullifiers.val[0]! = n0 := rfl
  have e1 : (txProof root pubAmt eh n0 n1 c0 c1).input_nullifiers.val[1]! = n1 := rfl
  intro x hx y hy hxy
  simp only [transactSeeds, fixedSeeds, e0, e1, Set.mem_union, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hx hy
  exact List.inj_on_of_nodup_map hnd (by simpa [or_assoc] using hx)
    (by simpa [or_assoc] using hy) hxy

theorem collisionFree_dep1 : TransactAddressesDistinct deployment dep1P :=
  collisionFree_of (by unfold deployment; decide +kernel)
theorem collisionFree_wd1 : TransactAddressesDistinct deployment wd1P :=
  collisionFree_of (by unfold deployment; decide +kernel)
theorem collisionFree_dep2 : TransactAddressesDistinct deployment dep2P :=
  collisionFree_of (by unfold deployment; decide +kernel)
theorem collisionFree_wd2 : TransactAddressesDistinct deployment wd2P :=
  collisionFree_of (by unfold deployment; decide +kernel)
theorem collisionFree_wd3 : TransactAddressesDistinct deployment wd3P :=
  collisionFree_of (by unfold deployment; decide +kernel)
theorem collisionFree_dep3 : TransactAddressesDistinct deployment dep3P :=
  collisionFree_of (by unfold deployment; decide +kernel)

/-- **Every hypothesis of `run_sound` holds for the example code run**, the program is
    initialized at its end, and its facts for the `transact` instructions after it hold. -/
theorem fullRun_hyps :
    ∃ (s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ : State) (e₅ e₆ e₈ e₉ : List CommitmentData),
      Genesis deployment.programId exS0
      ∧ CodeRun deployment exS0 (fullSteps s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ e₅ e₆ e₈ e₉) s₉
      ∧ RunFacts deployment (eventsOf (fullSteps s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ e₅ e₆ e₈ e₉))
      ∧ ¬ AddressCollision deployment
          (proofsIn (fullSteps s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ e₅ e₆ e₈ e₉))
      ∧ (∀ tx ix em, Event.program tx ix em ∈
          eventsOf (fullSteps s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ e₅ e₆ e₈ e₉) →
          SameRent rent tx.minimumBalance)
      ∧ Initialized deployment s₉ ∧ WellFormed deployment s₉ ∧ Reachable deployment s₉
      ∧ (s₄ tokenA).lamports.val = 43 ∧ (s₄ dep1A.nullifier0).lamports.val = 3
      ∧ (s₄ dep1A.nullifier1).lamports.val = 0
      ∧ (s₆ dep1A.nullifier0).lamports.val = 10 ∧ (s₇ dep1A.nullifier0).lamports.val = 11
      ∧ (s₇ dep2A.nullifier0).lamports.val = 12
      ∧ (∃ s e, step deployment s₉ txEnv wd3Ix = .ok (s, e))
      ∧ (∃ s e, step deployment s₉ txEnv dep3Ix = .ok (s, e))
      ∧ PdasOnlyByProgram deployment s₉ ∧ s₉ (pk 1#u8) = ⟨9926#u64, systemProgram, .empty⟩
      ∧ (∃ config : admin.GlobalConfig,
          s₉ configA = ⟨49#u64, deployment.programId, .globalConfig config⟩ ∧
          config.deposit_fee_rate.val = 0 ∧ config.withdrawal_fee_rate.val = 5000 ∧
          config.fee_error_margin.val = 0)
      ∧ (∃ tree : merkle_tree.MerkleTreeAccount,
          s₉ treeA = ⟨4137#u64, deployment.programId, .treeAccount tree⟩ ∧
          tree.max_deposit_amount.val = 7)
      ∧ step deployment s₄ txEnv dep1Ix = .ok (s₅, e₅)
      ∧ step deployment s₅ txEnv wd1Ix = .ok (s₆, e₆)
      ∧ Reachable deployment s₄ ∧ Reachable deployment s₅ := by
  obtain ⟨s₁, s₂, s₃, s₄, s₅, s₆, s₇, s₈, s₉, e₅, e₆, e₈, e₉, h1, h2, h3, h4, h5, h6, h7, h8,
    h9, hpool₄, hnf₄, hz₄, hn₆, hn₇, hm₇, hwd, hdep, pp₉, hP₉, hcfg₉, htree₉⟩ := fullRun_ok
  have hpid : deployment.programId ≠ systemProgram := by unfold deployment; decide +kernel
  -- the code run, as the Code Model's `Run`, up to each state
  have r1 : Run deployment exS0 [.program adminEnv (.initialize exInitA) []] s₁ :=
    .program h1 adminTx_rentPositive (.nil _)
  have r2 : Run deployment exS0 [.program adminEnv (.initialize exInitA) [],
      .program adminEnv udlIx []] s₂ :=
    .program h1 adminTx_rentPositive (.program h2 adminTx_rentPositive (.nil _))
  have r4 : Run deployment exS0 [.program adminEnv (.initialize exInitA) [],
      .program adminEnv udlIx [], .program adminEnv ugcIx [], .env] s₄ :=
    .program h1 adminTx_rentPositive (.program h2 adminTx_rentPositive
      (.program h3 adminTx_rentPositive (.env h4 (.nil _))))
  have r5 : Run deployment exS0 [.program adminEnv (.initialize exInitA) [],
      .program adminEnv udlIx [], .program adminEnv ugcIx [], .env, .program txEnv dep1Ix e₅]
      s₅ :=
    .program h1 adminTx_rentPositive (.program h2 adminTx_rentPositive
      (.program h3 adminTx_rentPositive (.env h4 (.program h5 exTx_rentPositive (.nil _)))))
  have r7 : Run deployment exS0 [.program adminEnv (.initialize exInitA) [],
      .program adminEnv udlIx [], .program adminEnv ugcIx [], .env, .program txEnv dep1Ix e₅,
      .program txEnv wd1Ix e₆, .env] s₇ :=
    .program h1 adminTx_rentPositive (.program h2 adminTx_rentPositive
      (.program h3 adminTx_rentPositive (.env h4 (.program h5 exTx_rentPositive
        (.program h6 exTx_rentPositive (.env h7 (.nil _)))))))
  have r8 : Run deployment exS0 [.program adminEnv (.initialize exInitA) [],
      .program adminEnv udlIx [], .program adminEnv ugcIx [], .env, .program txEnv dep1Ix e₅,
      .program txEnv wd1Ix e₆, .env, .program txEnv dep2Ix e₈] s₈ :=
    .program h1 adminTx_rentPositive (.program h2 adminTx_rentPositive
      (.program h3 adminTx_rentPositive (.env h4 (.program h5 exTx_rentPositive
        (.program h6 exTx_rentPositive (.env h7 (.program h8 exTx_rentPositive (.nil _))))))))
  have r9 : Run deployment exS0 [.program adminEnv (.initialize exInitA) [],
      .program adminEnv udlIx [], .program adminEnv ugcIx [], .env, .program txEnv dep1Ix e₅,
      .program txEnv wd1Ix e₆, .env, .program txEnv dep2Ix e₈, .program txEnv wd2Ix e₉] s₉ :=
    .program h1 adminTx_rentPositive (.program h2 adminTx_rentPositive
      (.program h3 adminTx_rentPositive (.env h4 (.program h5 exTx_rentPositive
        (.program h6 exTx_rentPositive (.env h7 (.program h8 exTx_rentPositive
          (.program h9 exTx_rentPositive (.nil _)))))))))
  have wf₁ := wf_reachable exGenesis r1 hpid exHashesAgree
  have wf₂ := wf_reachable exGenesis r2 hpid exHashesAgree
  have wf₄ := wf_reachable exGenesis r4 hpid exHashesAgree
  have wf₅ := wf_reachable exGenesis r5 hpid exHashesAgree
  have wf₇ := wf_reachable exGenesis r7 hpid exHashesAgree
  have wf₈ := wf_reachable exGenesis r8 hpid exHashesAgree
  -- the program stays initialized
  obtain ⟨s₁', -, -, -, hinit, -⟩ := ex_init_ok
  have hs₁ : s₁ = s₁' := by
    have h1' : step deployment exS0 adminEnv (.initialize exInitA) = .ok (s₁', []) := by
      show (do let s' ← execInitialize deployment exS0 adminEnv exInitA; pure (s', [])) = _
      rw [hinit]; rfl
    exact (Prod.mk.inj (Except.ok.inj (h1.symm.trans h1'))).1
  obtain ⟨hi₁, -⟩ := init_between (rent := rent)
    (singleton_pdas_distinct_of _ _ _ ex_fixed_addresses) hpid rfl (adminTx_rentPositive _ rfl)
    (fun k h => exGenesis k h.1) exHashesAgree.zeroBytes_agree (hs₁ ▸ hinit)
  obtain ⟨s₂', h2', h2e⟩ := PrivacyCash.Model.Except.bind_ok h2
  cases h2e
  obtain ⟨hi₂, -, -⟩ := udl_between (rent := rent) wf₁ hi₁ h2'
  obtain ⟨s₃', h3', h3e⟩ := PrivacyCash.Model.Except.bind_ok h3
  cases h3e
  obtain ⟨hi₃, -, -⟩ := ugc_between (rent := rent) wf₂ hi₂ h3'
  have hi₄ := env_initialized h4 hi₃
  have hi₆ := transact_initialized wf₅ (transact_initialized wf₄ hi₄ h5) h6
  have hi₉ := transact_initialized wf₈ (transact_initialized wf₇ (env_initialized h7 hi₆) h8) h9
  -- the events of the code run
  have hev : eventsOf (fullSteps s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ e₅ e₆ e₈ e₉) =
      [.program adminEnv (.initialize exInitA) [], .program adminEnv udlIx [],
       .program adminEnv ugcIx [], .env, .program txEnv dep1Ix e₅, .program txEnv wd1Ix e₆, .env,
       .program txEnv dep2Ix e₈, .program txEnv wd2Ix e₉] := rfl
  refine ⟨s₁, s₂, s₃, s₄, s₅, s₆, s₇, s₈, s₉, e₅, e₆, e₈, e₉, exGenesis,
    .program h1 adminTx_rentPositive (.program h2 adminTx_rentPositive
      (.program h3 adminTx_rentPositive (.env h4 (.program h5 exTx_rentPositive
        (.program h6 exTx_rentPositive (.env h7 (.program h8 exTx_rentPositive
          (.program h9 exTx_rentPositive (.nil _))))))))),
    ⟨ex_fixed_addresses, ?_⟩, noRunCollision ex_fixed_addresses ?_, ?_, hi₉,
    wf_reachable exGenesis r9 hpid exHashesAgree, ⟨_, _, exGenesis, r9⟩, hpool₄, hnf₄, hz₄, hn₆,
    hn₇, hm₇, hwd, hdep, fun _ => pp₉ _, hP₉, hcfg₉, htree₉, h5, h6, ⟨_, _, exGenesis, r4⟩,
    ⟨_, _, exGenesis, r5⟩⟩
  · intro tx ix em hm
    rw [hev] at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h | h | h | h | h | h | h <;> cases h
    · trivial
    · trivial
    · trivial
    · exact ⟨txAssumptions_of (by decide +kernel), newAddresses_of addrs_dep1⟩
    · exact ⟨txAssumptions_of (by decide +kernel), newAddresses_of addrs_wd1⟩
    · exact ⟨txAssumptions_of (by decide +kernel), newAddresses_of addrs_dep2⟩
    · exact ⟨txAssumptions_of (by decide +kernel), newAddresses_of addrs_wd2⟩
  · intro tx a proof ext fee out1 out2 em hm
    rw [hev] at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h | h | h | h | h | h | h <;> cases h
    · exact collisionFree_dep1
    · exact collisionFree_wd1
    · exact collisionFree_dep2
    · exact collisionFree_wd2
  · intro tx ix em hm
    rw [hev] at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h | h | h | h | h | h | h <;> cases h <;> rfl

/-! ## The circuit witnesses (spec side)

A note's commitment is `amt + 2 pk + 3 r` with `pk = sk + 7`, an input's nullifier is
`c + 2 pos + 3 (sk + 2 c + 3 pos)`. Dummy (zero-amount) inputs open position 0 with an empty
path; real inputs open their note with the real Merkle path (`canonicalOpening`). -/

/-- The first deposit: two dummy inputs (keys 1 and 2, nullifiers 136 and 153); outputs A and B,
    the same note twice: 2 lamports owned by the key 10 (public key 17), blinding 1 (commitment
    39). -/
def dep1Wit : Spec.Witness where
  mint := 0
  inAmt := 0
  inSk := ![1, 2]
  inR := ![1, 1]
  openings := fun _ => ⟨0, 0⟩
  outAmt := ![2, 2]
  outPk := ![17, 17]
  outR := ![1, 1]

/-- The first withdrawal: spends A (leaf 0) and B (leaf 1) with their key (nullifiers 303, 314:
    the same note at two positions); outputs the change note C of 2 lamports for the key 12
    (public key 19; commitment 43) and an empty note (commitment 46). -/
def wd1Wit : Spec.Witness where
  mint := 0
  inAmt := ![2, 2]
  inSk := ![10, 10]
  inR := ![1, 1]
  openings := ![Spec.canonicalOpening (leavesF leaves₂) 0, Spec.canonicalOpening (leavesF leaves₂) 1]
  outAmt := ![2, 0]
  outPk := ![19, 20]
  outR := ![1, 2]

/-- The second deposit: two dummy inputs (keys 3 and 4, nullifiers 170 and 187); outputs D of
    2 lamports for the key 14 (public key 21; commitment 50) and an empty note (commitment 47). -/
def dep2Wit : Spec.Witness where
  mint := 0
  inAmt := 0
  inSk := ![3, 4]
  inR := ![1, 1]
  openings := fun _ => ⟨0, 0⟩
  outAmt := ![2, 0]
  outPk := ![21, 22]
  outR := ![2, 1]

/-- The second withdrawal: spends C (leaf 2) with its key, opened in the tree of the first four
    leaves (an older root), and a dummy input (key 5, nullifier 204); both outputs are empty
    notes (commitments 52, 51). -/
def wd2Wit : Spec.Witness where
  mint := 0
  inAmt := ![2, 0]
  inSk := ![12, 5]
  inR := ![1, 1]
  openings := ![Spec.canonicalOpening (leavesF leaves₄) 2, ⟨0, 0⟩]
  outAmt := 0
  outPk := ![23, 24]
  outR := ![2, 1]

/-- G3's withdrawal: spends D (leaf 4) with its key, opened in the tree of the first six leaves
    (an older root), and a dummy input (key 6, nullifier 221); both outputs are empty notes
    (commitments 53, 55). -/
def wd3Wit : Spec.Witness where
  mint := 0
  inAmt := ![2, 0]
  inSk := ![14, 6]
  inR := ![2, 1]
  openings := ![Spec.canonicalOpening (leavesF leaves₆) 4, ⟨0, 0⟩]
  outAmt := 0
  outPk := ![25, 26]
  outR := ![1, 1]

/-- The deposit for completeness after the run: two dummy inputs (keys 7 and 8, nullifiers 238
    and 255); outputs a note of 2 lamports for the public key 27, blinding 1 (commitment 59), and
    an empty note (commitment 62). -/
def dep3Wit : Spec.Witness where
  mint := 0
  inAmt := 0
  inSk := ![7, 8]
  inR := ![1, 1]
  openings := fun _ => ⟨0, 0⟩
  outAmt := ![2, 0]
  outPk := ![27, 28]
  outR := ![1, 2]

/-- The witnesses of the run's four spec transactions. -/
def runWit : ℕ → Spec.Witness
  | 0 => dep1Wit
  | 1 => wd1Wit
  | 2 => dep2Wit
  | _ => wd2Wit

/-- The run's spec transactions, and G3's withdrawal. -/
abbrev dep1In : Spec.TxInputs := toInputs ⟨txEnv.toTxContext, dep1A, ⟨dep1P, 5#i64, 1#u64,
  emptySlice, emptySlice⟩⟩
abbrev wd1In : Spec.TxInputs := toInputs ⟨txEnv.toTxContext, wd1A, ⟨wd1P, (-1)#i64, 1#u64,
  emptySlice, emptySlice⟩⟩
abbrev dep2In : Spec.TxInputs := toInputs ⟨txEnv.toTxContext, dep2A, ⟨dep2P, 2#i64, 0#u64,
  emptySlice, emptySlice⟩⟩
abbrev wd2In : Spec.TxInputs := toInputs ⟨txEnv.toTxContext, wd2A, ⟨wd2P, (-1)#i64, 1#u64,
  emptySlice, emptySlice⟩⟩
abbrev wd3In : Spec.TxInputs := toInputs ⟨txEnv.toTxContext, wd3A, ⟨wd3P, (-1)#i64, 1#u64,
  emptySlice, emptySlice⟩⟩
abbrev dep3In : Spec.TxInputs := toInputs ⟨txEnv.toTxContext, dep3A, ⟨dep3P, 3#i64, 1#u64,
  emptySlice, emptySlice⟩⟩

/-- The simp set for the witnesses' arithmetic. -/
local macro "wit_simp" : tactic => `(tactic| simp (disch := decide) [toInputs,
  Spec.TxInputs.pubInputs, txProof, toF_encS, toF_zeros32, Spec.commit, Spec.nullifier,
  Spec.Witness.sign, Spec.signature, Spec.Witness.inC, Spec.Witness.inPk, ex_H1, ex_H3, ex_H4,
  Spec.canonicalOpening, toF_minus])

theorem two_val : ZMod.val (2 : Spec.F) = 2 := by
  have := ZMod.val_natCast_of_lt (n := Spec.p) (a := 2) (by unfold Spec.p; norm_num)
  exact_mod_cast this
theorem one_val : ZMod.val (1 : Spec.F) = 1 := by
  have := ZMod.val_natCast_of_lt (n := Spec.p) (a := 1) (by unfold Spec.p; norm_num)
  exact_mod_cast this

theorem dep1_relation : Spec.RelationS dep1In.pubInputs dep1Wit where
  outputCommitmentIntegrity := by intro j; fin_cases j <;> (simp only [dep1Wit]; wit_simp) <;> norm_num
  nullifierCorrectness := by intro i; fin_cases i <;> (simp only [dep1Wit]; wit_simp) <;> norm_num
  noDuplicateNullifiers := by
    show toF (enc 136) ≠ toF (enc 153); exact toF_encS_ne (by decide) (by decide) (by decide)
  correctOpenings := by intro i hi; simp [dep1Wit] at hi
  amountConservation := by (simp only [dep1Wit]; wit_simp); norm_num
  outputRangeChecks := by intro j; fin_cases j <;> simp [dep1Wit, two_val]

/-- A real input opens its leaf with the real path: it reaches the root of its tree. -/
theorem canonical_valid (cs : List ℕ) (k : Fin (2 ^ 26)) (c : Spec.F)
    (hc : c = (cs.getD k.val 0 : Spec.F)) :
    (Spec.canonicalOpening (leavesF cs) k).Valid c ((rootNat cs : ℕ) : Spec.F) := by
  unfold Spec.Opening.Valid
  rw [hc, ← leafAt_leavesF, Spec.calcRoot_canonicalOpening, treeHash_leavesF]
  unfold rootNat; rfl

theorem wd1_relation : Spec.RelationS wd1In.pubInputs wd1Wit where
  outputCommitmentIntegrity := by intro j; fin_cases j <;> (simp only [wd1Wit]; wit_simp) <;> norm_num
  nullifierCorrectness := by intro i; fin_cases i <;> (simp only [wd1Wit]; wit_simp) <;> norm_num
  noDuplicateNullifiers := by
    show toF (enc 303) ≠ toF (enc 314); exact toF_encS_ne (by decide) (by decide) (by decide)
  correctOpenings := by
    intro i _
    show (wd1Wit.openings i).Valid _ (toF (enc (rootNat leaves₂)))
    rw [toF_enc (rootNat_lt (by simp [leaves₂]))]
    fin_cases i
    · exact canonical_valid leaves₂ 0 _ (by simp only [wd1Wit, leaves₂]; wit_simp; try norm_num)
    · exact canonical_valid leaves₂ 1 _ (by simp only [wd1Wit, leaves₂]; wit_simp; try norm_num)
  amountConservation := by simp only [wd1Wit]; wit_simp; try norm_num
  outputRangeChecks := by intro j; fin_cases j <;> simp [wd1Wit, two_val]

theorem dep2_relation : Spec.RelationS dep2In.pubInputs dep2Wit where
  outputCommitmentIntegrity := by intro j; fin_cases j <;> (simp only [dep2Wit]; wit_simp) <;> norm_num
  nullifierCorrectness := by intro i; fin_cases i <;> (simp only [dep2Wit]; wit_simp) <;> norm_num
  noDuplicateNullifiers := by
    show toF (enc 170) ≠ toF (enc 187); exact toF_encS_ne (by decide) (by decide) (by decide)
  correctOpenings := by intro i hi; simp [dep2Wit] at hi
  amountConservation := by simp only [dep2Wit]; wit_simp
  outputRangeChecks := by intro j; fin_cases j <;> simp [dep2Wit, two_val]

theorem wd2_relation : Spec.RelationS wd2In.pubInputs wd2Wit where
  outputCommitmentIntegrity := by intro j; fin_cases j <;> (simp only [wd2Wit]; wit_simp) <;> norm_num
  nullifierCorrectness := by intro i; fin_cases i <;> (simp only [wd2Wit]; wit_simp) <;> norm_num
  noDuplicateNullifiers := by
    show toF (enc 359) ≠ toF (enc 204); exact toF_encS_ne (by decide) (by decide) (by decide)
  correctOpenings := by
    intro i hi
    fin_cases i
    · show (wd2Wit.openings 0).Valid _ (toF (enc (rootNat leaves₄)))
      rw [toF_enc (rootNat_lt (by simp [leaves₄]))]
      exact canonical_valid leaves₄ 2 _ (by simp only [wd2Wit, leaves₄]; wit_simp; try norm_num)
    · simp [wd2Wit] at hi
  amountConservation := by simp only [wd2Wit]; wit_simp
  outputRangeChecks := by intro j; simp [wd2Wit]

theorem wd3_relation : Spec.RelationS wd3In.pubInputs wd3Wit where
  outputCommitmentIntegrity := by intro j; fin_cases j <;> (simp only [wd3Wit]; wit_simp) <;> norm_num
  nullifierCorrectness := by intro i; fin_cases i <;> (simp only [wd3Wit]; wit_simp) <;> norm_num
  noDuplicateNullifiers := by
    show toF (enc 436) ≠ toF (enc 221); exact toF_encS_ne (by decide) (by decide) (by decide)
  correctOpenings := by
    intro i hi
    fin_cases i
    · show (wd3Wit.openings 0).Valid _ (toF (enc (rootNat leaves₆)))
      rw [toF_enc (rootNat_lt (by simp [leaves₆]))]
      exact canonical_valid leaves₆ 4 _ (by simp only [wd3Wit, leaves₆]; wit_simp; try norm_num)
    · simp [wd3Wit] at hi
  amountConservation := by simp only [wd3Wit]; wit_simp
  outputRangeChecks := by intro j; simp [wd3Wit]

theorem dep3_relation : Spec.RelationS dep3In.pubInputs dep3Wit where
  outputCommitmentIntegrity := by
    intro j; fin_cases j <;> (simp only [dep3Wit]; wit_simp) <;> norm_num
  nullifierCorrectness := by intro i; fin_cases i <;> (simp only [dep3Wit]; wit_simp) <;> norm_num
  noDuplicateNullifiers := by
    show toF (enc 238) ≠ toF (enc 255); exact toF_encS_ne (by decide) (by decide) (by decide)
  correctOpenings := by intro i hi; simp [dep3Wit] at hi
  amountConservation := by simp only [dep3Wit]; wit_simp
  outputRangeChecks := by intro j; fin_cases j <;> simp [dep3Wit, two_val]

/-- An attacker's statement for G2b: the withdrawal's public inputs, with the first output
    commitment changed from 43 to 46. -/
def attackerInputs : Spec.PubInputs :=
  ⟨((rootNat leaves₂ : ℕ) : Spec.F), -2, toF (extHashOf (pk 5#u8) (pk 6#u8) (-1)#i64 1#u64),
    ![303, 314], ![46, 46]⟩

/-- The attacker's witness: the withdrawal's, with the first output blinded by 2 instead of 1. -/
def attackerWit : Spec.Witness := { wd1Wit with outR := ![2, 2] }

theorem attacker_relation : Spec.RelationS attackerInputs attackerWit where
  outputCommitmentIntegrity := by
    intro j; fin_cases j <;> simp [attackerInputs, attackerWit, wd1Wit, Spec.commit, ex_H4] <;>
      norm_num
  nullifierCorrectness := by
    intro i; fin_cases i <;> simp only [attackerInputs, attackerWit, wd1Wit] <;> wit_simp <;>
      norm_num
  noDuplicateNullifiers := by
    show (303 : Spec.F) ≠ 314
    intro h
    exact absurd (natCast_inj_lt (a := 303) (b := 314) (by unfold Spec.p; omega)
      (by unfold Spec.p; omega) (by exact_mod_cast h)) (by decide)
  correctOpenings := by
    intro i _
    fin_cases i
    · exact canonical_valid leaves₂ 0 _
        (by simp only [attackerWit, wd1Wit, leaves₂]; wit_simp; try norm_num)
    · exact canonical_valid leaves₂ 1 _
        (by simp only [attackerWit, wd1Wit, leaves₂]; wit_simp; try norm_num)
  amountConservation := by simp [attackerInputs, attackerWit, wd1Wit]; try norm_num
  outputRangeChecks := by intro j; fin_cases j <;> simp [attackerWit, wd1Wit, two_val]

/-! ## The code run's spec run -/

section
attribute [local instance] specGroups specG1Group specG1Module specGTGroup specPairing
  specDeployment

/-- **The spec run of the example code run** has its four spec transactions and ends in the world
    of the run's last state. Its outside steps: SOL sent to the pool (donated); to the address of
    the first deposit's first nullifier account before it (less than the rent) and to the second
    deposit's (at least the rent), while the first deposit's second address holds nothing; and to
    the first deposit's first nullifier account before the second deposit. It records both admin
    changes. -/
theorem fullRun_specRun {s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ : State} {e₅ e₆ e₈ e₉ : List CommitmentData}
    (hpool₄ : (s₄ tokenA).lamports.val = 43) (hnf₄ : (s₄ dep1A.nullifier0).lamports.val = 3)
    (hz₄ : (s₄ dep1A.nullifier1).lamports.val = 0)
    (hn₆ : (s₆ dep1A.nullifier0).lamports.val = 10) (hn₇ : (s₇ dep1A.nullifier0).lamports.val = 11)
    (hm₇ : (s₇ dep2A.nullifier0).lamports.val = 12)
    {params : Spec.InitParams} {r : Spec.Run (Spec.initWorld params)}
    (hr : r.IsSpecRunOf deployment rent (fullSteps s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ e₅ e₆ e₈ e₉)) :
    r.txs = [dep1In, wd1In, dep2In, wd2In] ∧ r.final = toWorld deployment rent s₉
    ∧ 0 < r.donated
    -- SOL sent to the address of a nullifier account before the transaction creating it
    ∧ (∃ j, ∃ (h : j < r.txs.length), ∃ i : Fin 2,
        0 < (r.updatedValues j).balances ((r.ws j).state.newNullifierAccount r.txs[j] i))
    -- SOL sent to a nullifier account an earlier transaction created
    ∧ (∃ j' j, ∃ (h' : j' < r.txs.length), j' < j ∧ j < r.txs.length ∧ ∃ i : Fin 2,
        (r.ws j).balances ((r.ws j').state.newNullifierAccount r.txs[j'] i)
          < (r.updatedValues j).balances ((r.ws j').state.newNullifierAccount r.txs[j'] i))
    ∧ (∃ ch ∈ r.adminChangesUpTo r.txs.length, ∃ l, ch.action = .depositLimit l)
    ∧ (∃ ch ∈ r.adminChangesUpTo r.txs.length, ∃ d w m, ch.action = .feeSettings d w m)
    -- the addresses of new nullifier accounts: holding nothing, less than the rent, at least it
    ∧ (∃ j, ∃ (h : j < r.txs.length), ∃ i : Fin 2,
        (r.updatedValues j).balances ((r.ws j).state.newNullifierAccount r.txs[j] i) = 0)
    ∧ (∃ j, ∃ (h : j < r.txs.length), ∃ i : Fin 2,
        0 < (r.updatedValues j).balances ((r.ws j).state.newNullifierAccount r.txs[j] i)
        ∧ (r.updatedValues j).balances ((r.ws j).state.newNullifierAccount r.txs[j] i)
          < (r.ws j).nullifierRent)
    ∧ (∃ j, ∃ (h : j < r.txs.length), ∃ i : Fin 2,
        (r.ws j).nullifierRent
          ≤ (r.updatedValues j).balances ((r.ws j).state.newNullifierAccount r.txs[j] i)) := by
  have htxs : r.txs = [dep1In, wd1In, dep2In, wd2In] := hr.txs_eq
  have hlen : r.txs.length = 4 := by rw [htxs]; rfl
  have h0 : 0 < r.txs.length := by rw [hlen]; decide
  have h2 : 2 < r.txs.length := by rw [hlen]; decide
  -- both admin changes are made before the first spec transaction
  have hadm : ∀ P : Spec.AdminChange → Prop,
      (∃ ch ∈ adminChangesBefore deployment
        (fullSteps s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ e₅ e₆ e₈ e₉) 0, P ch) →
      ∃ ch ∈ r.adminChangesUpTo r.txs.length, P ch := by
    rintro P ⟨ch, hch, hp⟩
    refine ⟨ch, List.mem_flatMap.mpr ⟨0, by rw [hlen]; simp, ?_⟩, hp⟩
    rw [hr.updatedValues_eq s₉ 0 h0]
    exact hch
  -- the nullifier addresses of the first and the second deposit
  have e0 : r.txs[0]'h0 = dep1In := by rw [List.getElem_of_eq htxs h0]; rfl
  have e2 : r.txs[2]'h2 = dep2In := by rw [List.getElem_of_eq htxs h2]; rfl
  have haddr : ∀ i : Fin 2, (r.ws 0).state.newNullifierAccount r.txs[0] i =
      toPubkey (![dep1A.nullifier0, dep1A.nullifier1] i) := by
    intro i
    rw [e0, r.start]
    show params.nullifierAddr i _ = _
    rw [deployment_nullifierAddr hr.deployment]
    have h := newNullifierAccount_toWorld deployment rent s₄ txEnv.signers dep1A dep1P 5#i64
      1#u64 emptySlice emptySlice
    fin_cases i
    · exact h.1
    · exact h.2
  have hws2 : r.ws 2 = toWorld deployment rent s₆ := by
    rw [hr.ws_eq 2 (by rw [hlen]; decide)]; rfl
  have haddr2 : (r.ws 2).state.newNullifierAccount r.txs[2] 0 = toPubkey dep2A.nullifier0 := by
    rw [e2, hws2]
    exact (newNullifierAccount_toWorld deployment rent s₆ txEnv.signers dep2A dep2P 2#i64 0#u64
      emptySlice emptySlice).1
  have hrent0 : (r.ws 0).nullifierRent = 10 := by
    rw [r.start]
    show params.nullifierRent = 10
    rw [deployment_nullifierRent hr.deployment, rent_nullifier]
  have hrent2 : (r.ws 2).nullifierRent = 10 := by rw [hws2]; exact rent_nullifier
  have hb0 : ∀ k, (r.updatedValues 0).balances (toPubkey k) = (s₄ k).lamports.val := by
    intro k
    rw [hr.updatedValues_eq s₉ 0 h0]
    show (s₄ (fromPubkey (toPubkey k))).lamports.val = _
    rw [fromPubkey_toPubkey]
  have hb2 : ∀ k, (r.updatedValues 2).balances (toPubkey k) = (s₇ k).lamports.val := by
    intro k
    rw [hr.updatedValues_eq s₉ 2 h2]
    show (s₇ (fromPubkey (toPubkey k))).lamports.val = _
    rw [fromPubkey_toPubkey]
  refine ⟨htxs, ?_, ?_, ⟨0, h0, 0, ?_⟩, ⟨0, 2, h0, by decide, h2, 0, ?_⟩, ?_, ?_,
    ⟨0, h0, 1, ?_⟩, ⟨0, h0, 0, ?_⟩, ⟨2, h2, 0, ?_⟩⟩
  · unfold Spec.Run.final
    rw [hlen, hr.ws_eq 4 (by rw [hlen])]
    rfl
  · -- the outside payment: 1 lamport above the pool's rent before the first spec transaction
    have hpool : params.pool = _ := deployment_pool hr.deployment
    have hrent : params.rentExemptMin = _ := deployment_rentExemptMin hr.deployment
    have h0 : (r.updatedValues 0).balances params.pool =
        (s₄ deployment.poolAddress).lamports.val := by
      rw [hpool]; exact hb0 _
    have hd0 : r.donations 0 = 1 := by
      unfold Spec.Run.donations
      rw [r.start]
      simp only [Spec.World.poolBalance, Spec.initWorld, Function.update_self]
      rw [h0, hrent, show deployment.poolAddress = tokenA from rfl, hpool₄]
      show 43 - (rent treeTokenAccountSpace).val = 1
      rw [rent_pool]
    unfold Spec.Run.donated
    rw [hlen]
    calc 0 < r.donations 0 := by rw [hd0]; decide
      _ ≤ ∑ j ∈ Finset.range 4, r.donations j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (by simp)
  · rw [haddr 0, hb0]; show 0 < (s₄ dep1A.nullifier0).lamports.val; rw [hnf₄]; decide
  · rw [haddr 0, hb2, hws2]
    show (s₆ (fromPubkey (toPubkey dep1A.nullifier0))).lamports.val
      < (s₇ dep1A.nullifier0).lamports.val
    rw [fromPubkey_toPubkey, hn₆, hn₇]; decide
  · apply hadm
    simp [adminChangesBefore, stepsBetweenTransacts, RunStep.isTransact, adminChangesOf,
      toMappedStepKind, fullSteps]
  · apply hadm
    simp [adminChangesBefore, stepsBetweenTransacts, RunStep.isTransact, adminChangesOf,
      toMappedStepKind, fullSteps]
  · rw [haddr 1, hb0]; show (s₄ dep1A.nullifier1).lamports.val = 0; rw [hz₄]
  · rw [haddr 0, hb0, hrent0]
    show 0 < (s₄ dep1A.nullifier0).lamports.val ∧ (s₄ dep1A.nullifier0).lamports.val < 10
    rw [hnf₄]; decide
  · rw [haddr2, hb2, hrent2, hm₇]; decide

/-- The run's leaves, as the spec reads them from its spec transactions, and their first two,
    four and six. -/
theorem leaves_run : Spec.leaves [dep1In, wd1In, dep2In, wd2In] = leavesF leaves₈ := by
  simp (disch := decide) [Spec.leaves, toInputs, txProof, toF_encS, leaves₈, leavesF]

theorem leaves_take1 : Spec.leaves ([dep1In, wd1In, dep2In, wd2In].take 1) = leavesF leaves₂ := by
  simp (disch := decide) [Spec.leaves, toInputs, txProof, toF_encS, leaves₂, leavesF]

theorem leaves_take3 : Spec.leaves ([dep1In, wd1In, dep2In, wd2In].take 3) = leavesF leaves₆ := by
  simp (disch := decide) [Spec.leaves, toInputs, txProof, toF_encS, leaves₆, leavesF]

/-- The tree of the run's first `k` leaves has the root `rootNat` of them. -/
theorem firstLeaves_root {params : Spec.InitParams} {r : Spec.Run (Spec.initWorld params)}
    (htxs : r.txs = [dep1In, wd1In, dep2In, wd2In]) (k : ℕ) (cs : List ℕ)
    (hcs : (leavesF leaves₈).take k = leavesF cs) (hcap : (leavesF cs).length < 2 ^ 26) :
    (Spec.foldAppend (r.firstLeaves k) Spec.initTree).root = ((rootNat cs : ℕ) : Spec.F) := by
  rw [Spec.Run.firstLeaves, htxs, leaves_run, hcs, (Spec.foldAppend_spec _ hcap).2.1,
    treeHash_leavesF]
  unfold rootNat; rfl

/-- The second withdrawal's real input, opened in the tree of the first four leaves, has no
    `PathCollision` against the tree of any first `k` of the six leaves before it. -/
theorem wd2_no_pathCollision (k : ℕ) :
    ¬ Spec.PathCollision ((leavesF leaves₆).take k) (Spec.canonicalOpening (leavesF leaves₄) 2)
      (Spec.leafAt (leavesF leaves₄) 2) := by
  have htake : (leavesF leaves₆).take k = leavesF (leaves₆.take k) := by
    unfold leavesF; rw [List.map_take]
  rw [htake]
  refine no_pathCollision_of_mono leaves₄ (leaves₆.take k) 100 (by simp [leaves₄])
    (fun c hc => by
      have := List.mem_of_mem_take hc; simp [leaves₆] at this; omega)
    (by unfold Spec.p; norm_num) ?_ 2
  by_cases hk : k ≤ 4
  · left
    have e : leaves₆.take k = leaves₄.take k := by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with
        rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [e]; exact natTH_take_le leaves₄ k
  · right
    intro h i
    have := natTH_take_le (leaves₆.take k) 4 h i
    have e : (leaves₆.take k).take 4 = leaves₄ := by
      rw [List.take_take, min_eq_left (by omega)]; rfl
    rwa [e] at this

/-- **No hash break occurs in the example run**: its real spends, the first withdrawal's two
    inputs and the second withdrawal's first, open their notes with the real Merkle path of the
    tree whose root they use, their commitments are not zero, and they state the stored notes;
    no two real spends open the same position. -/
theorem run_no_break {params : Spec.InitParams} {r : Spec.Run (Spec.initWorld params)}
    (htxs : r.txs = [dep1In, wd1In, dep2In, wd2In]) : ¬ Spec.BreakInSomeSpend r runWit := by
  have hlen : r.txs.length = 4 := by rw [htxs]; rfl
  rintro (⟨j, hj, i, hne, hb⟩ | ⟨j, -, j', -, i, i', -, hc⟩)
  · rw [hlen] at hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl
    · exact hne (by simp [runWit, dep1Wit])
    · rcases hb with ⟨k, -, hp⟩ | hz | hcol
      · rw [htxs, leaves_take1] at hp
        fin_cases i
        · exact no_pathCollision leaves₂ 100 (by simp [leaves₂])
            (by unfold Spec.p; norm_num) k 0
            (by convert hp using 2 <;> rfl)
        · exact no_pathCollision leaves₂ 100 (by simp [leaves₂])
            (by unfold Spec.p; norm_num) k 1
            (by convert hp using 2 <;> rfl)
      · have h := hz.preimage
        fin_cases i <;> simp [runWit, wd1Wit, Spec.Witness.inNote, Spec.Witness.inPk, ex_H1,
          ex_H4] at h <;> norm_num at h <;> exact absurd h (by decide)
      · apply hcol.ne
        fin_cases i <;> simp [runWit, wd1Wit, dep1Wit, Spec.Witness.inNote, Spec.leafNote,
          Spec.openedPos, Spec.Witness.outNote, Spec.Witness.openedPos, Spec.canonicalOpening,
          Spec.Witness.inPk, ex_H1] <;> norm_num
    · exact hne (by simp [runWit, dep2Wit])
    · fin_cases i
      · rcases hb with ⟨k, -, hp⟩ | hz | hcol
        · rw [htxs, leaves_take3] at hp
          exact wd2_no_pathCollision k (by convert hp using 2 <;> rfl)
        · have h := hz.preimage
          simp [runWit, wd2Wit, Spec.Witness.inNote, Spec.Witness.inPk, ex_H1, ex_H4] at h
          norm_num at h
          exact absurd h (by decide)
        · apply hcol.ne
          simp [runWit, wd2Wit, wd1Wit, Spec.Witness.inNote, Spec.leafNote, Spec.openedPos,
            Spec.Witness.outNote, Spec.Witness.openedPos, Spec.canonicalOpening, Spec.Witness.inPk,
            ex_H1]
          norm_num
      · exact hne (by simp [runWit, wd2Wit])
  · apply hc.ne
    have := hc.collision
    simpa [ex_H1] using this

/-- **G3's withdrawal is an honest spend after the run**, when the run has the example's four
    spec transactions and the spec's preconditions hold for the withdrawal in its final world:
    it spends D (leaf 4) and a dummy input with the root of the first six leaves (an older root),
    and no limit blocks it. -/
theorem honest_withdrawal {params : Spec.InitParams} (r : Spec.Run (Spec.initWorld params))
    (htxs : r.txs = [dep1In, wd1In, dep2In, wd2In])
    (hpre : Spec.transactPreconditions wd3In r.final) :
    Spec.HonestSpend r runWit wd3In wd3Wit 6 ∧ Spec.LimitsNotHit r.final wd3In := by
  have hlen : r.txs.length = 4 := by rw [htxs]; rfl
  refine ⟨{
      genuine := by
        intro i hi
        fin_cases i
        · refine ⟨by show 4 < 6; norm_num, ?_, ?_⟩
          · show (dep2Wit.outNote 0).ownerPk = _
            simp [dep2Wit, wd3Wit, Spec.Witness.outNote, ex_H1]; norm_num
          · simp [Spec.leafNote, runWit, dep2Wit, wd3Wit, Spec.Witness.outNote,
              Spec.Witness.openedPos, Spec.canonicalOpening]
        · simp [wd3Wit] at hi
      notDoubleSpend := fun h => absurd h.2.1 (by simp [wd3Wit])
      inputNotUsedBefore := by
        rintro i ⟨j, hj, e, hC, hP⟩
        rw [hlen] at hj
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;>
          fin_cases i <;> fin_cases e <;>
          simp [runWit, dep1Wit, wd1Wit, dep2Wit, wd2Wit, wd3Wit, Spec.Witness.openedPos,
            Spec.canonicalOpening] at hP <;>
          simp [runWit, dep1Wit, wd1Wit, dep2Wit, wd2Wit, wd3Wit, Spec.Witness.inC,
            Spec.Witness.inPk, Spec.commit, ex_H1, ex_H4] at hC <;> norm_num at hC <;>
          exact absurd hC (by decide)
      root := {
        isPrefix := by rw [hlen]; norm_num
        isPrefixRoot := by
          show toF (enc (rootNat leaves₆)) = _
          rw [toF_enc (rootNat_lt (by simp [leaves₆])),
            firstLeaves_root htxs 6 leaves₆ (by simp [leaves₈, leaves₆, leavesF])
              (by simp [leaves₆])] }
      circuit := wd3_relation
      wellFormed := ⟨hpre.validZKP, hpre.externalDataBinding, hpre.pubAmtConsistency,
        hpre.amountRange, hpre.encOutLength, hpre.canonicalInputs, hpre.poolNotRecipient,
        hpre.signerSignature, hpre.solMint⟩
      signerCanPay := hpre.signerSolvency
      signerNotPoolNotNullifiers := hpre.signerNotPoolNotNullifiers }, ?_⟩
  refine ⟨?_, hpre.treeNotFull, hpre.balancesFit, hpre.minimumFee, hpre.depositLimit⟩
  have h := hpre.knownRoot.2.2.1
  rw [(hpre.canonicalInputs 0).2.2] at h
  exact h

/-- **The deposit for completeness is an honest spend after the run**, when the run has the
    example's four spec transactions and the spec's preconditions hold for the deposit in its
    final world: it spends two dummy inputs, with the root of all eight leaves. -/
theorem honest_deposit_spend {params : Spec.InitParams} (r : Spec.Run (Spec.initWorld params))
    (htxs : r.txs = [dep1In, wd1In, dep2In, wd2In])
    (hpre : Spec.transactPreconditions dep3In r.final) :
    Spec.HonestSpend r runWit dep3In dep3Wit 8 := by
  have hlen : r.txs.length = 4 := by rw [htxs]; rfl
  exact {
    genuine := by intro i hi; simp [dep3Wit] at hi
    notDoubleSpend := fun h => h.1 (by simp [dep3Wit])
    inputNotUsedBefore := by
      rintro i ⟨j, hj, e, hC, hP⟩
      rw [hlen] at hj
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;>
        fin_cases i <;> fin_cases e <;>
        simp [runWit, dep1Wit, wd1Wit, dep2Wit, wd2Wit, dep3Wit, Spec.Witness.openedPos,
          Spec.canonicalOpening] at hP <;>
        simp [runWit, dep1Wit, wd1Wit, dep2Wit, wd2Wit, dep3Wit, Spec.Witness.inC,
          Spec.Witness.inPk, Spec.commit, ex_H1, ex_H4] at hC <;> norm_num at hC <;>
        exact absurd hC (by decide)
    root := {
      isPrefix := by simp [hlen]
      isPrefixRoot := by
        show toF (enc (rootNat leaves₈)) = _
        rw [toF_enc (rootNat_lt (by simp [leaves₈])),
          firstLeaves_root htxs 8 leaves₈ (by simp [leaves₈, leavesF]) (by simp [leaves₈])] }
    circuit := dep3_relation
    wellFormed := ⟨hpre.validZKP, hpre.externalDataBinding, hpre.pubAmtConsistency,
      hpre.amountRange, hpre.encOutLength, hpre.canonicalInputs, hpre.poolNotRecipient,
      hpre.signerSignature, hpre.solMint⟩
    signerCanPay := hpre.signerSolvency
    signerNotPoolNotNullifiers := hpre.signerNotPoolNotNullifiers }

end

/-! ## The spec run's proofs, read as the code's -/

/-- Bytes read back from a code array are that array. -/
theorem bytesToArray_toBytes {n : Usize} (a : Std.Array U8 n) :
    bytesToArray n (toBytes a.val) = a := by
  apply Std.Array.ext
  apply toBytes_inj
  rw [toBytes_bytesToArray (by simp [toBytes])]

/-- A spec transaction's proof, read back as the code's, derives the addresses the code
    instruction's proof derives: they have the same input nullifiers. -/
theorem distinct_fromSpec {ctx : TxContext} {a : TransactAccounts} {q : transact.Proof}
    {ext : I64} {fee : U64} {o1 o2 : Slice U8} (h : TransactAddressesDistinct deployment q) :
    TransactAddressesDistinct deployment
      (fromSpecProofOrZero (toInputs ⟨ctx, a, ⟨q, ext, fee, o1, o2⟩⟩)) := by
  have h0 : (fromSpecProofOrZero (toInputs ⟨ctx, a, ⟨q, ext, fee, o1, o2⟩⟩)).input_nullifiers.val[0]!
      = q.input_nullifiers.val[0]! := by
    show bytesToArray 32#usize (toBytes q.input_nullifiers.val[0]!.val) = _
    exact bytesToArray_toBytes _
  have h1 : (fromSpecProofOrZero (toInputs ⟨ctx, a, ⟨q, ext, fee, o1, o2⟩⟩)).input_nullifiers.val[1]!
      = q.input_nullifiers.val[1]! := by
    show bytesToArray 32#usize (toBytes q.input_nullifiers.val[1]!.val) = _
    exact bytesToArray_toBytes _
  unfold TransactAddressesDistinct transactSeeds
  rw [h0, h1]
  exact h

end Connection.Example
