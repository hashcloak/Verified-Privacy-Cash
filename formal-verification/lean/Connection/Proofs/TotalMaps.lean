import Connection.Mapping
open Aeneas Aeneas.Std

/-! # Proofs: the maps, total

NOT FOR REVIEW. The review surface maps code values into the spec partially (`toF?`,
`toWorld?`, `toInputs?`, …: `none` where a value has no spec counterpart). The proofs work with
these total versions, which use a default or reduce instead; bridging lemmas show that the
partial maps return them wherever the proofs use them. -/

namespace PrivacyCash.Model

/-- `s.treeAccount k`: the tree account data stored at `k`; the all-zero tree if `k` holds no
    tree. -/
def State.treeAccount (s : CodeModel.State) (k : CodeModel.Pubkey) :
    CodeModel.MerkleTreeAccount :=
  match (s k).data with
  | .treeAccount t => t
  | _ => CodeModel.zeroTree

/-- `s.configAccount k`: the config account data stored at `k`; the all-zero config if `k`
    holds no config. -/
def State.configAccount (s : CodeModel.State) (k : CodeModel.Pubkey) :
    CodeModel.GlobalConfig :=
  match (s k).data with
  | .globalConfig c => c
  | _ => ⟨Std.Array.repeat 32#usize 0#u8, 0#u16, 0#u16, 0#u16, 0#u8⟩

end PrivacyCash.Model

namespace Connection

/-- `toF b`: reads 32 bytes as a big-endian number and reduces it mod p. -/
def toF (b : Std.Array U8 32#usize) : Spec.F :=
  (Spec.natOfBE (toBytes b.val) : Spec.F)

/-- `Canonical b`: the 32 bytes, read as a big-endian number, are below p. -/
def Canonical (b : Std.Array U8 32#usize) : Prop :=
  Spec.natOfBE (toBytes b.val) < Spec.p

/-- `toF?` returns `toF` exactly on canonical bytes. -/
theorem toF?_eq_some_iff (b : Std.Array U8 32#usize) (x : Spec.F) :
    toF? b = some x ↔ Canonical b ∧ toF b = x := by
  unfold toF? Canonical toF
  split_ifs with h <;> simp [h]

theorem toF?_isSome_iff (b : Std.Array U8 32#usize) : (toF? b).isSome ↔ Canonical b := by
  unfold toF? Canonical
  split_ifs with h <;> simp [h]

/-- `toTree t`: the spec tree of `t`, with the root index reduced mod 100 and the field elements
    mod p. -/
def toTree (t : CodeModel.MerkleTreeAccount) : Spec.Tree where
  nextIndex := t.next_index.val
  subtrees i := toF (t.subtrees.val[i.val]!)
  root := toF t.root
  history i := toF (t.root_history.val[i.val]!)
  rootIndex := Fin.ofNat 100 t.root_index.val

/-- `toWorld d rent s`: the spec world of `s`, with the total readers and `toTree`. -/
def toWorld (d : CodeModel.Deployment) (rent : Nat → U64) (s : CodeModel.State) :
    Spec.World :=
  let dep := toDeploymentData d rent
  let tree := s.treeAccount d.treeAddress
  { state :=
      { tree := toTree tree
        nullifierAccounts := nullifierAccountsOf d s
        pool := dep.pool
        nullifierAddr := dep.nullifierAddr
        config := toConfig (s.configAccount d.configAddress) tree
        treeAccount := dep.treeAccount
        configAccount := dep.configAccount }
    balances x := s.lamports (fromPubkey x)
    rentExemptMin := dep.rentExemptMin
    nullifierRent := dep.nullifierRent }

/-- `toInputs tx`: the spec transaction of `tx`, with the public inputs reduced mod p. -/
def toInputs (tx : TransactTx) : Spec.TxInputs where
  R := toF tx.args.proof.root
  pubAmt := toF tx.args.proof.public_amount
  extDataHash := toF tx.args.proof.ext_data_hash
  k0 := toF tx.args.proof.input_nullifiers.val[0]!
  k1 := toF tx.args.proof.input_nullifiers.val[1]!
  outC0 := toF tx.args.proof.output_commitments.val[0]!
  outC1 := toF tx.args.proof.output_commitments.val[1]!
  extAmt := tx.args.extAmount.val
  f := tx.args.fee.val
  -- the account listed as `signer`, which pays deposits
  s := toPubkey tx.accounts.signer
  -- the keys that signed the Solana transaction, as the runtime reports them
  signers := tx.ctx.signers.map toPubkey
  A := toPubkey tx.accounts.recipient
  t := toPubkey tx.accounts.feeRecipientAccount
  encOut0 := toBytes tx.args.encryptedOutput1.val
  encOut1 := toBytes tx.args.encryptedOutput2.val
  π := ⟨toBytes tx.args.proof.proof_a.val, toBytes tx.args.proof.proof_b.val,
    toBytes tx.args.proof.proof_c.val⟩
  mintAddr := toPubkey CodeModel.SOL_ADDRESS
  pubInputBytes i := toBytes ((CodeModel.publicInputs tx.args.proof)[i.val]!).val

/-- `toMappedStepKind d step`: the kind of `step`, with the total readers. -/
def toMappedStepKind (d : CodeModel.Deployment) (step : RunStep) : MappedStepKind :=
  match step.event with
  | .program txEnv (.initialize a) _ =>
      .initialize (toPubkey a.authority) (txEnv.signers.map toPubkey)
  | .program txEnv (.transact a proof ext fee out1 out2) _ =>
      .tx (toInputs (transactTxOf txEnv a proof ext fee out1 out2))
  | .program txEnv (.updateDepositLimit _ newLimit) _ =>
      .admin ⟨txEnv.signers.map toPubkey, .depositLimit newLimit.val⟩
  | .program txEnv (.updateGlobalConfig _ dep wd margin) _ =>
      let c := step.before.configAccount d.configAddress
      .admin ⟨txEnv.signers.map toPubkey, .feeSettings (dep.getD c.deposit_fee_rate).val
        (wd.getD c.withdrawal_fee_rate).val (margin.getD c.fee_error_margin).val⟩
  | .env => .outside

/-- `toMappedStep d rent step`: `step` mapped, with the total maps. -/
def toMappedStep (d : CodeModel.Deployment) (rent : Nat → U64) (step : RunStep) : MappedStep :=
  ⟨toWorld d rent step.before, toMappedStepKind d step, toWorld d rent step.after⟩

/-- `adminChangesOf d steps`: the admin changes among `steps`, in order. -/
def adminChangesOf (d : CodeModel.Deployment) (steps : List RunStep) : List Spec.AdminChange :=
  steps.filterMap fun step =>
    match toMappedStepKind d step with
    | .admin change => some change
    | _ => none

/-- `split.specTxs`: the spec transactions of `split`, with `toInputs`. -/
def SplitRun.specTxs (split : SplitRun) : List Spec.TxInputs :=
  split.transacts.map (toInputs ·.tx)

/-- `split.specWorlds d rent params j`: world `j` of the spec run of `split`, with `toWorld`. -/
def SplitRun.specWorlds [Spec.PoseidonHashes] (split : SplitRun) (d : CodeModel.Deployment)
    (rent : Nat → U64) (params : Spec.InitParams) (j : ℕ) : Spec.World :=
  let worlds := Spec.initWorld params :: split.transacts.map (toWorld d rent ·.after)
  if h : j < worlds.length then worlds[j] else worlds.getLast (List.cons_ne_nil _ _)

/-- `split.specUpdatedValues d rent params j`: the changes before spec transaction `j` of the
    spec run of `split`, with `toWorld`. -/
def SplitRun.specUpdatedValues [Spec.PoseidonHashes] (split : SplitRun)
    (d : CodeModel.Deployment) (rent : Nat → U64) (params : Spec.InitParams) (j : ℕ) :
    Spec.UpdatedValuesBetweenTransacts :=
  match split.segments[j]? with
  | some seg => ⟨(toWorld d rent seg.transact.before).balances,
      (toWorld d rent seg.transact.before).state.config, adminChangesOf d seg.between⟩
  | none => ⟨(split.specWorlds d rent params j).balances,
      (split.specWorlds d rent params j).state.config, []⟩

end Connection
