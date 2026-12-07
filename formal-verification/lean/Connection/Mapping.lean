import PrivacyCash
import Spec.Statements
import Mathlib.Data.FinEnum
import Connection.Proofs.NatOfLE
open Aeneas Aeneas.Std

/-! # Mapping: code-model values to spec values

REVIEW SURFACE. How code values, chain states and code runs map to the spec's. The connection
theorems (`ConnectionTheorems.lean`) mean what these definitions say, so each is short.

A map that loses information makes a theorem weaker. A map that could lose information returns
`none` instead (`toF?`, `toWorld?`, `toInputs?`, …), and the theorems claim that it succeeds.

Names say where they come from:
- `Spec.…`: the spec.
- `CodeModel.…`: core-model (aliases, below).
- dot notation on a deployment `d` or a chain state `s` (`d.treeAddress`, `s.lamports k`): reads a
  value out of the code model; defined here (see "Readers"), the result is still a code value.
- no prefix: defined here, mostly maps between code and spec values (`toWorld?`, `fromPubkey`, …).
-/

/-! ## `CodeModel`: short names for the code model

Names for what the review files use from the Code Model (`PrivacyCash.Model`, `zkcash_core`),
so code types read `CodeModel.State` next to the spec's `Spec.World`. -/
namespace CodeModel
export PrivacyCash.Model (AltBn128 AltBn128Contracts CommitmentData Crypto Deployment EnvStep Event
  Event.env Event.program Genesis Groth16Sound HoldsGlobalConfig HoldsTree HoldsTreeToken
  Initializable InitializeAccounts Instruction PdaCollision Pubkey Reachable Run State
  TransactAccounts TxContext TxEnv UpdateDepositLimitAccounts UpdateGlobalConfigAccounts
  bn254ScalarModulus bytesAt globalConfigSeeds globalConfigSpace leBytes32 merkleTreeSeeds negateG1
  nullifier0Seeds nullifier1Seeds nullifierAccountSpace publicInputs step systemProgram
  syscallDecodeG1 treeAccountSpace treeTokenAccountSpace treeTokenSeeds zeroTree)
export zkcash_core.merkle_tree (MerkleTreeAccount)
export zkcash_core.admin (GlobalConfig)
export zkcash_core.transact (Proof SOL_ADDRESS)
export zkcash_core.verifying_key (VERIFYING_KEY)
end CodeModel

/-! ## Readers: values read out of the code model

Defined here, not in core-model, but in core-model's namespaces so they read as dot notation
on a deployment `d` or a chain state `s`. -/
namespace PrivacyCash.Model

/-- `d.treeAddress`: the SOL tree's address, the program's PDA with seeds `[b"merkle_tree"]`. -/
def Deployment.treeAddress (d : CodeModel.Deployment) : CodeModel.Pubkey :=
  d.pda CodeModel.merkleTreeSeeds
/-- `d.poolAddress`: the pool's address, the program's PDA with seeds `[b"tree_token"]`. -/
def Deployment.poolAddress (d : CodeModel.Deployment) : CodeModel.Pubkey :=
  d.pda CodeModel.treeTokenSeeds
/-- `d.configAddress`: the config's address, the program's PDA with seeds
    `[b"global_config"]`. -/
def Deployment.configAddress (d : CodeModel.Deployment) : CodeModel.Pubkey :=
  d.pda CodeModel.globalConfigSeeds
/-- `d.nullifierAddress i n`: the address of the nullifier account for nullifier `n` spent as
    input `i`, the program's PDA with seeds `[b"nullifier0", n]` for input 0 and
    `[b"nullifier1", n]` for input 1. -/
def Deployment.nullifierAddress (d : CodeModel.Deployment) (i : Fin 2)
    (n : Std.Array U8 32#usize) : CodeModel.Pubkey :=
  d.pda (if i = 0 then CodeModel.nullifier0Seeds n else CodeModel.nullifier1Seeds n)

/-- `s.treeAccount? k`: the tree account data stored at `k`; `none` if `k` holds no tree. -/
def State.treeAccount? (s : CodeModel.State) (k : CodeModel.Pubkey) :
    Option CodeModel.MerkleTreeAccount :=
  match (s k).data with
  | .treeAccount t => some t
  | _ => none

/-- `s.configAccount? k`: the config account data stored at `k`; `none` if `k` holds no
    config. -/
def State.configAccount? (s : CodeModel.State) (k : CodeModel.Pubkey) :
    Option CodeModel.GlobalConfig :=
  match (s k).data with
  | .globalConfig c => some c
  | _ => none

/-- `s.lamports k`: the lamport balance of the account at `k`, as a number. -/
def State.lamports (s : CodeModel.State) (k : CodeModel.Pubkey) : ℕ := (s k).lamports.val

/-- `d.IsNullifierAccount s k`: the account at `k` is owned by the program and holds
    nullifier data. -/
def Deployment.IsNullifierAccount (d : CodeModel.Deployment) (s : CodeModel.State)
    (k : CodeModel.Pubkey) : Prop :=
  (s k).owner = d.programId ∧ ∃ b, (s k).data = .nullifier b

/-- Decides `d.IsNullifierAccount s k` by comparing the owner and casing on the account data. -/
instance (d : CodeModel.Deployment) (s : CodeModel.State) (k : CodeModel.Pubkey) :
    Decidable (d.IsNullifierAccount s k) := by
  unfold Deployment.IsNullifierAccount
  cases (s k).data <;> simp <;> infer_instance

end PrivacyCash.Model

namespace Connection

/-! ## Values -/

/-- `toBytes l` (Code Model → spec): turns each code byte (`U8`) into its 8-bit vector, the
    spec's byte. -/
def toBytes (l : List U8) : Spec.Bytes := l.map (·.bv)

/-- `toF? b` (Code Model → spec): reads 32 bytes as a big-endian number, the spec's field
    element; `none` if the number is p or more. -/
def toF? (b : Std.Array U8 32#usize) : Option Spec.F :=
  if Spec.natOfBE (toBytes b.val) < Spec.p then some (Spec.natOfBE (toBytes b.val) : Spec.F)
  else none

/-- `toFs? a` (Code Model → spec): reads every 32-byte value of the array `a` as a field element
    (`toF?`); `none` if one of them is p or more. -/
def toFs? {n : Usize} (a : Std.Array (Std.Array U8 32#usize) n) : Option (Fin n.val → Spec.F) :=
  -- each element read as a field element (`toF?`); `'(by simp)` proves `i` is in range, as the
  -- array has `n` elements
  let fs : Fin n.val → Option Spec.F := fun i => toF? (a.val[i.val]'(by simp))
  -- `h` proves that every one is `some`, so `get` reads its value
  if h : ∀ i, (fs i).isSome then some fun i => (fs i).get (h i) else none

/-- `toArray? n bs` (spec → Code Model): turns each spec byte into a code byte and packs them
    into an `n`-byte code array; `none` if `bs` does not have exactly `n` bytes. -/
def toArray? (n : Usize) (bs : Spec.Bytes) : Option (Std.Array U8 n) :=
  if h : bs.length = n.val then
    some (Std.Array.from (bs.map (fun b => (⟨b⟩ : U8))) (by simp [h]))
  else none

-- comments. it should just have 1 separate comment explaining why the proof is there and generally how it is proven
/-- `toPubkey k` (Code Model → spec): reads the 32 bytes of a Solana address as a little-endian
    number, the spec's 256-bit address. Every such number fits: 32 bytes hold at most 2^256 − 1. -/
def toPubkey (k : CodeModel.Pubkey) : Spec.Pubkey :=
  -- proof given in `by` of `n < 2^256`, which `BitVec.ofNatLT n` takes: 32 bytes read as a
  -- little-endian number are below 256^32 = 2^256 (`Spec.natOfLE_lt`)
  BitVec.ofNatLT (Spec.natOfLE (toBytes k.val))
    (by simpa [toBytes] using Spec.natOfLE_lt (toBytes k.val))

/-- `fromPubkey x` (spec → Code Model): writes the spec's address (a 256-bit number) as 32
    little-endian bytes, a Solana address. -/
def fromPubkey (x : Spec.Pubkey) : CodeModel.Pubkey :=
  Std.Array.from (CodeModel.leBytes32 x.toNat) (by simp [CodeModel.leBytes32])

/-! ## The deployment

What the deployment fixes, whatever the chain state: the accounts' addresses, their rents and
the admin key. -/

/-- `nullifierAddrOf d i b` (Code Model → spec): the spec address of the nullifier account for
    the nullifier with bytes `b`, spent as input `i`: the program's derived address
    (`d.nullifierAddress`). It depends only on the deployment, not on the chain state. -/
def nullifierAddrOf (d : CodeModel.Deployment) (i : Fin 2) (b : Spec.Bytes) : Spec.Pubkey :=
  match toArray? 32#usize b with
  -- `b` is a nullifier (32 bytes): the address of its PDA
  | some n => toPubkey (d.nullifierAddress i n)
  -- `b` is not 32 bytes long: the address 0. No code nullifier has such bytes: the code's
  -- nullifiers are `[u8; 32]`.
  | none => 0

/-- `DeploymentData`: the part of the spec's start parameters (`Spec.InitParams`) that a
    deployment fixes: the accounts' addresses, their rents and the admin key. -/
structure DeploymentData where
  pool : Spec.Pubkey
  nullifierAddr : Fin 2 → Spec.Bytes → Spec.Pubkey
  treeAccount : Spec.Pubkey
  configAccount : Spec.Pubkey
  rentExemptMin : ℕ
  nullifierRent : ℕ
  treeRent : ℕ
  configRent : ℕ
  admin : Option Spec.Pubkey

/-- `toDeploymentData d rent` (Code Model → spec): maps the deployment `d` to the spec's
    deployment data. `rent` is Solana's rent-exempt minimum per account size (`SameRent` ties it
    to each Solana transaction).
    - the pool, tree and config accounts are the deployment's, and the nullifier accounts are at
      the program's derived addresses (`nullifierAddrOf`);
    - each rent is `rent` at the account's size;
    - the admin key is the deployment's (`ADMIN_PUBKEY`). -/
def toDeploymentData (d : CodeModel.Deployment) (rent : Nat → U64) : DeploymentData where
  pool := toPubkey d.poolAddress
  nullifierAddr := nullifierAddrOf d
  treeAccount := toPubkey d.treeAddress
  configAccount := toPubkey d.configAddress
  rentExemptMin := (rent CodeModel.treeTokenAccountSpace).val
  nullifierRent := (rent CodeModel.nullifierAccountSpace).val
  treeRent := (rent CodeModel.treeAccountSpace).val
  configRent := (rent CodeModel.globalConfigSpace).val
  -- maps `some val` to pub key, leaves `none` as is
  admin := d.adminPubkey.map toPubkey

/-- `params.deploymentData`: the part of the spec's start parameters `params` that a deployment
    fixes (`DeploymentData`): the accounts' addresses, their rents and the admin key. The
    statements compare it with `toDeploymentData`. -/
def _root_.Spec.InitParams.deploymentData (params : Spec.InitParams) : DeploymentData :=
  ⟨params.pool, params.nullifierAddr, params.treeAccount, params.configAccount,
    params.rentExemptMin, params.nullifierRent, params.treeRent, params.configRent, params.admin⟩

/-! ## Worlds -/

/-- `toTree? t` (Code Model → spec): from the tree account `t`, creates a spec tree;
     This returns `none` if:
      - its root index is 100 or more
      - a stored subtree, root or past root is not a field element (`toF?`). -/
def toTree? (t : CodeModel.MerkleTreeAccount) : Option Spec.Tree := do
  -- each `(← …)` makes the whole tree `none` if that value is `none`
  pure
    { nextIndex := t.next_index.val
      subtrees := (← toFs? t.subtrees)
      root := (← toF? t.root)
      history := (← toFs? t.root_history)
      rootIndex := (← if h : t.root_index.val < 100 then some ⟨_, h⟩ else none) }

/-- `toConfig c t` (Code Model → spec): from the config account `c` and the tree account `t`,
    creates a spec config. -/
def toConfig (c : CodeModel.GlobalConfig)
    (t : CodeModel.MerkleTreeAccount) : Spec.config where
  -- In the code, only the config account's authority may change the fee settings
  authority := toPubkey c.authority
  -- In the code, only the tree account's authority may change the deposit limit
  limitAuthority := toPubkey t.authority
  depositFeeRate := c.deposit_fee_rate.val
  withdrawalFeeRate := c.withdrawal_fee_rate.val
  feeErrorMargin := c.fee_error_margin.val
  maxDepositLimit := t.max_deposit_amount.val

/-- `nullifierAccountsOf d s` (Code Model → spec): collects every spec address `x` whose
    account (at `fromPubkey x`) is a nullifier account of the program in the chain state `s`. -/
def nullifierAccountsOf (d : CodeModel.Deployment) (s : CodeModel.State) :
    Finset Spec.Pubkey :=
  -- From every possible spec address we want the ones that are a nullifier account
  Finset.univ.filter fun x => d.IsNullifierAccount s (fromPubkey x)

/-- `toWorld? d rent s` (Code Model → spec): from the chain state `s`, creates a spec world; `none`
    if the program holds no tree or no config at their addresses, or the tree has no spec tree
    (`toTree?`). The addresses and rents are the deployment's (`toDeploymentData`). -/
def toWorld? (d : CodeModel.Deployment) (rent : Nat → U64) (s : CodeModel.State) :
    Option Spec.World := do
  let dep := toDeploymentData d rent
  let treeAccount ← s.treeAccount? d.treeAddress
  let configAccount ← s.configAccount? d.configAddress
  let tree ← toTree? treeAccount
  pure
    { state :=
        { tree
          nullifierAccounts := nullifierAccountsOf d s
          pool := dep.pool
          nullifierAddr := dep.nullifierAddr
          config := toConfig configAccount treeAccount
          treeAccount := dep.treeAccount
          configAccount := dep.configAccount }
      balances x := s.lamports (fromPubkey x)
      rentExemptMin := dep.rentExemptMin
      nullifierRent := dep.nullifierRent }

/-! ## `transact` instructions -/

/-- `TransactArgs`: the instruction data of a `transact` instruction, the arguments of
    `transact` in lib.rs after `ctx`: the proof, the external amount and fee
    (`ext_data_minified`), and the two encrypted outputs. -/
structure TransactArgs where
  /-- The Groth16 proof and its seven public inputs, as bytes. -/
  proof : CodeModel.Proof
  /-- The external amount: positive deposits, negative withdraws. -/
  extAmount : I64
  /-- The relayer's fee. -/
  fee : U64
  /-- The first encrypted output. -/
  encryptedOutput1 : Slice U8
  /-- The second encrypted output. -/
  encryptedOutput2 : Slice U8

/-- `TransactTx`: a `transact` instruction as the sender sends it: everything the sender
    chooses. -/
structure TransactTx where
  /-- Who signs the Solana transaction. -/
  ctx : CodeModel.TxContext
  /-- The accounts listed (the program's `Context<Transact>`). -/
  accounts : CodeModel.TransactAccounts
  /-- The instruction data. -/
  args : TransactArgs

/-- `tx.instruction`: packs `tx`'s accounts and instruction data into the code model's
    `transact` instruction. -/
abbrev TransactTx.instruction (tx : TransactTx) : CodeModel.Instruction :=
  .transact tx.accounts tx.args.proof tx.args.extAmount tx.args.fee tx.args.encryptedOutput1
    tx.args.encryptedOutput2

/-- `tx.env sysvarRent`: builds the environment the runtime gives `tx`: its signers, and the
    `Rent` sysvar as the runtime reads it (`sysvarRent`), which the sender does not choose. -/
abbrev TransactTx.env (tx : TransactTx) (sysvarRent : Option (Nat → U64)) : CodeModel.TxEnv :=
  { tx.ctx with minimumBalance := sysvarRent }

/-- `transactTxOf txEnv a proof ext fee out1 out2` (Code Model → `TransactTx`): the `transact`
    instruction of a program event with environment `txEnv`, accounts `a` and instruction data
    `proof ext fee out1 out2`, as the sender sent it. Every decoding of a `transact` event uses
    it. -/
abbrev transactTxOf (txEnv : CodeModel.TxEnv) (a : CodeModel.TransactAccounts)
    (proof : CodeModel.Proof) (ext : I64) (fee : U64) (out1 out2 : Slice U8) : TransactTx :=
  ⟨txEnv.toTxContext, a, ⟨proof, ext, fee, out1, out2⟩⟩

/-- `toInputs? tx` (Code Model → spec): from a `transact` instruction as sent, creates a spec
    transaction; `none` if one of its seven public inputs is not a field element (`toF?`). -/
def toInputs? (tx : TransactTx) : Option Spec.TxInputs := do
  let R ← toF? tx.args.proof.root
  let pubAmt ← toF? tx.args.proof.public_amount
  let extDataHash ← toF? tx.args.proof.ext_data_hash
  let k0 ← toF? tx.args.proof.input_nullifiers.val[0]!
  let k1 ← toF? tx.args.proof.input_nullifiers.val[1]!
  let outC0 ← toF? tx.args.proof.output_commitments.val[0]!
  let outC1 ← toF? tx.args.proof.output_commitments.val[1]!
  pure
    { R, pubAmt, extDataHash, k0, k1, outC0, outC1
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
      pubInputBytes i := toBytes ((CodeModel.publicInputs tx.args.proof)[i.val]!).val }

/-- `fromSpecProof? inputs` (spec → Code Model): the code's proof argument for the spec
    transaction `inputs`; `none` if a proof point or a public input has the wrong length.
    `run_complete_except_L1_A0` names the address collisions of the proofs obtained this way. -/
def fromSpecProof? (inputs : Spec.TxInputs) : Option CodeModel.Proof := do
  let a ← toArray? 64#usize inputs.π.A
  let b ← toArray? 128#usize inputs.π.B
  let c ← toArray? 64#usize inputs.π.C
  let root ← toArray? 32#usize (inputs.pubInputBytes 0)
  let publicAmount ← toArray? 32#usize (inputs.pubInputBytes 1)
  let extDataHash ← toArray? 32#usize (inputs.pubInputBytes 2)
  let nullifier0 ← toArray? 32#usize (inputs.pubInputBytes 3)
  let nullifier1 ← toArray? 32#usize (inputs.pubInputBytes 4)
  let commitment0 ← toArray? 32#usize (inputs.pubInputBytes 5)
  let commitment1 ← toArray? 32#usize (inputs.pubInputBytes 6)
  pure { proof_a := a, proof_b := b, proof_c := c, root := root, public_amount := publicAmount,
         ext_data_hash := extDataHash,
         input_nullifiers := Std.Array.make 2#usize [nullifier0, nullifier1],
         output_commitments := Std.Array.make 2#usize [commitment0, commitment1] }

/-! ## Code runs as lists of steps

A code run is a list of steps (`RunStep`). Each step is an event (the Code Model's `Event`: a
program instruction in a Solana transaction, or an outside action) together with the chain states
just before and just after it. That the steps form a run of the Code Model is `CodeRun`
(`ConnectionVocabulary.lean`). -/

/-- One step of a code run: `event` took the chain from state `before` to state `after`. -/
structure RunStep where
  /-- The chain state just before the event. -/
  before : CodeModel.State
  /-- The event: a program instruction or an outside action. -/
  event : CodeModel.Event
  /-- The chain state just after the event. -/
  after : CodeModel.State

/-! ## Each step of a code run, mapped into the spec

Every step of a code run maps to a `MappedStep` (`toMappedStep?`): the spec worlds right before
and right after it (`toWorld?`), and the kind of step the spec sees (`toMappedStepKind?`). No step is
dropped: an outside action maps to `outside`. -/

/-- `MappedStepKind`: the kind of step the spec sees, for a step of a code run. A connection
    type, like `MappedStep`. -/
inductive MappedStepKind where
  /-- `initialize`: the pool is set up by `initializer`, in a Solana transaction signed by
      `signers`. -/
  | initialize (initializer : Spec.Pubkey) (signers : List Spec.Pubkey)
  /-- A spec transaction. -/
  | tx (inputs : Spec.TxInputs)
  /-- An admin change. -/
  | admin (change : Spec.AdminChange)
  /-- An outside action: anything that happens outside the program. -/
  | outside

/-- `MappedStep`: a step of a code run, mapped into the spec: the spec worlds right before and
    right after it, and its kind. A connection type: the spec has no type for single steps (its
    runs are `Spec.Run`). -/
structure MappedStep where
  before : Spec.World
  kind : MappedStepKind
  after : Spec.World

/-- `toMappedStepKind? d step` (Code Model → `MappedStepKind`): maps the event of `step` to the
    kind of step the spec sees; `none` if a `transact` instruction has no spec transaction
    (`toInputs?`), or an `update_global_config` finds no config to read an omitted setting from. -/
def toMappedStepKind? (d : CodeModel.Deployment) (step : RunStep) : Option MappedStepKind :=
  match step.event with
  -- `initialize`: the authority it names, and the signers of its Solana transaction.
  | .program txEnv (.initialize a) _ =>
      some (.initialize (toPubkey a.authority) (txEnv.signers.map toPubkey))
  -- `transact`: its spec transaction.
  | .program txEnv (.transact a proof ext fee out1 out2) _ =>
      (toInputs? (transactTxOf txEnv a proof ext fee out1 out2)).map .tx
  -- `update_deposit_limit`: an admin change that sets the deposit limit, signed by the signers
  -- of its Solana transaction.
  | .program txEnv (.updateDepositLimit _ newLimit) _ =>
      some (.admin ⟨txEnv.signers.map toPubkey, .depositLimit newLimit.val⟩)
  -- `update_global_config`: an admin change that sets the fee settings, signed by the signers of
  -- its Solana transaction; a setting it omits keeps its value in the chain state before it.
  -- Reading that value from the chain state is safe: `MappedStep.AllowedBetweenTransacts` checks
  -- the world right after the step, so code that changed an omitted setting would fail there.
  | .program txEnv (.updateGlobalConfig _ dep wd margin) _ => do
      let c ← step.before.configAccount? d.configAddress
      pure (.admin ⟨txEnv.signers.map toPubkey, .feeSettings (dep.getD c.deposit_fee_rate).val
        (wd.getD c.withdrawal_fee_rate).val (margin.getD c.fee_error_margin).val⟩)
  -- An outside action.
  | .env => some .outside

/-- `toMappedStep? d rent step` (Code Model → `MappedStep`): maps `step` to its spec worlds right
    before and right after it (`toWorld?`), and its kind (`toMappedStepKind?`); `none` if one of
    them fails. -/
def toMappedStep? (d : CodeModel.Deployment) (rent : Nat → U64) (step : RunStep) :
    Option MappedStep := do
  pure ⟨← toWorld? d rent step.before, ← toMappedStepKind? d step, ← toWorld? d rent step.after⟩

/-! ## A code run cut at its `transact` instructions, mapped into a spec run

The steps after `initialize` are cut at their `transact` instructions (`splitAtTransacts`) and
mapped field by field into a `Spec.Run` (`SplitRun.specTxs?`, `specWorlds?`, `specUpdatedValues?`).
Between two spec transactions a spec run sees only the resulting balances and config, so the
single steps in between, and those after the last `transact` instruction, are not in it;
`run_sound` checks each of them on its own (part (iii)). -/

/-- `TransactStep`: a step of a code run that is a `transact` instruction, with its parts named:
    the chain state before it, the instruction as the sender sent it (`TransactTx`, the form 1a
    takes), and the chain state after it. The other two fields keep the rest of the step, so that
    it can be rebuilt (`toRunStep`). -/
structure TransactStep where
  /-- The chain state right before it. -/
  before : CodeModel.State
  /-- The instruction as sent: signers, accounts, data (as 1a takes it). -/
  tx : TransactTx
  /-- The `Rent` sysvar the runtime gave it. No statement reads it; it is kept so that the step
      can be rebuilt (`toRunStep`). -/
  sysvarRent : Option (Nat → U64)
  /-- The logs it emitted. -/
  emitted : List CodeModel.CommitmentData
  /-- The chain state right after it. -/
  after : CodeModel.State

/-- `t.toRunStep`: the step of the code run that `t` was decoded from. -/
def TransactStep.toRunStep (t : TransactStep) : RunStep :=
  ⟨t.before, .program (t.tx.env t.sysvarRent) t.tx.instruction t.emitted, t.after⟩

/-- `step.asTransact?`: `step` decoded as a `transact` instruction (`TransactStep`), if it is
    one. -/
def RunStep.asTransact? (step : RunStep) : Option TransactStep :=
  match step.event with
  | .program txEnv (.transact a proof ext fee out1 out2) emitted =>
      some ⟨step.before, transactTxOf txEnv a proof ext fee out1 out2, txEnv.minimumBalance,
        emitted, step.after⟩
  | _ => none

/-- `TransactSegment`: one `transact` instruction of a code run, with the steps since the previous
    one. -/
structure TransactSegment where
  /-- The steps since the previous `transact` instruction: admin instructions and outside
      actions. -/
  between : List RunStep
  /-- The `transact` instruction that ends the segment. -/
  transact : TransactStep

/-- `SplitRun`: a code run cut at its `transact` instructions. -/
structure SplitRun where
  /-- One segment for each `transact` instruction, in order (`TransactSegment`). -/
  segments : List TransactSegment
  /-- The steps after the last `transact` instruction; every step if there is none. -/
  trailing : List RunStep

/-- `split.join`: the pieces of `split` put back together, in order: each segment's steps, then
    its `transact` instruction, and at the end the trailing steps. -/
def SplitRun.join (split : SplitRun) : List RunStep :=
  split.segments.flatMap (fun seg => seg.between ++ [seg.transact.toRunStep]) ++ split.trailing

/-- `split.transacts`: the `transact` instructions of `split`, in order. -/
def SplitRun.transacts (split : SplitRun) : List TransactStep :=
  split.segments.map (·.transact)

/-- `split.others`: the steps of `split` that are not its `transact` instructions: every
    segment's steps before its `transact` instruction, then the trailing steps. -/
def SplitRun.others (split : SplitRun) : List RunStep :=
  split.segments.flatMap (·.between) ++ split.trailing

/-- `splitAtTransacts steps`: cuts `steps` at its `transact` instructions.
    `splitAtTransacts_correct` (`ConnectionTheorems.lean`) proves what the theorems need of it:
    joined, the pieces are `steps`, and only the segments' last steps are `transact`
    instructions. -/
def splitAtTransacts : List RunStep → SplitRun
  | [] => ⟨[], []⟩
  | step :: rest =>
    match step.asTransact?, splitAtTransacts rest with
    -- a `transact` instruction ends a new segment, with no steps before it yet
    | some t, ⟨segments, trailing⟩ => ⟨⟨[], t⟩ :: segments, trailing⟩
    -- any other step goes into the segment of the first `transact` instruction after it
    | none, ⟨seg :: segments, trailing⟩ =>
        ⟨⟨step :: seg.between, seg.transact⟩ :: segments, trailing⟩
    -- if no `transact` instruction follows, the step is trailing
    | none, ⟨[], trailing⟩ => ⟨[], step :: trailing⟩

/-- `adminChangesOf? d steps` (Code Model → spec): the admin changes made by `steps`, the steps
    between two `transact` instructions, in order. -/
def adminChangesOf? (d : CodeModel.Deployment) (steps : List RunStep) :
    Option (List Spec.AdminChange) := do
  -- the admin changes of each step, in order;
  -- if one step gives `none`, `adminChangesOf?` returns `none`
  let changesPerStep ← steps.mapM fun step => do
    match ← toMappedStepKind? d step with
    | .admin change => pure [change]
    | .outside => pure []
    -- cannot occur between two `transact` instructions
    | .initialize .. | .tx _ => none
  pure changesPerStep.flatten

/-- `split.specTxs?` (Code Model → spec): the spec run's spec transactions: the `transact`
    instructions of `split`, mapped (`toInputs?`); `none` if one fails. -/
def SplitRun.specTxs? (split : SplitRun) : Option (List Spec.TxInputs) :=
  split.transacts.mapM (toInputs? ·.tx)

/-- `split.specWorlds? d rent params j` (Code Model → spec): the spec run's world `j`. World 0 is
    `initWorld params`, and world `j + 1` is the chain state right after the `j`-th `transact`
    instruction of `split`, mapped (`toWorld?`). -/
def SplitRun.specWorlds? [Spec.PoseidonHashes] (split : SplitRun) (d : CodeModel.Deployment)
    (rent : Nat → U64) (params : Spec.InitParams) (j : ℕ) : Option Spec.World := do
  -- the world right after each `transact` instruction, in order, one per instruction;
  -- if one of them does not map, `specWorlds?` returns `none` (whatever `j` is)
  let after ← split.transacts.mapM (toWorld? d rent ·.after)
  -- worlds `0` to `split.transacts.length`
  let worlds := Spec.initWorld params :: after
  -- past the final world, the spec run stays in it (the spec constrains only worlds `0` to
  -- `txs.length`)
  pure (if h : j < worlds.length then worlds[j] else worlds.getLast (List.cons_ne_nil _ _))

-- the issue is adminChangesOf? because it just filters. However, this does not ensure us we're covering everything of the run, and we should
/-- `split.specUpdatedValues? d rent params j` (Code Model → spec): what changes between the spec
    run's world `j` and its spec transaction `j`: the balances and config right before the `j`-th
    `transact` instruction of `split` (`toWorld?`), and the admin changes before it
    (`adminChangesOf?`). -/
def SplitRun.specUpdatedValues? [Spec.PoseidonHashes] (split : SplitRun)
    (d : CodeModel.Deployment) (rent : Nat → U64) (params : Spec.InitParams) (j : ℕ) :
    Option Spec.UpdatedValuesBetweenTransacts := do
  match split.segments[j]? with
  -- the `j`-th `transact` instruction: the chain state right before it, and its segment's steps
  | some seg =>
      let w ← toWorld? d rent seg.transact.before
      let changes ← adminChangesOf? d seg.between
      pure ⟨w.balances, w.state.config, changes⟩
  -- past the last `transact` instruction: the final world, unchanged, with no admin changes
  | none =>
      let w ← split.specWorlds? d rent params j
      pure ⟨w.balances, w.state.config, []⟩

/-! ## The verifier: the spec instantiated by the syscalls and the program's key

For the verifier bridge: the spec's groups, decoding and pairing come from the syscall
contracts `C` (core-model's `AltBn128Contracts`), its key from the program's `VERIFYING_KEY`. -/

section
variable {G1 G2 GT : Type} [AddCommGroup G1] [Module Spec.F G1] [Inhabited G2]
  [CommGroup GT] {s : CodeModel.AltBn128}
open PrivacyCash.Proofs.Groth16 (ic)

/-- `syscallGroups C` (Code Model → spec): instantiates the spec's groups with the syscalls'
    `G1`, `G2`, `GT`, decoding a G1 point from 64 bytes with `C.decodeG1` and a G2 point from
    128 bytes with `C.decodeG2`; bytes of another length decode to no point. -/
@[reducible] def syscallGroups (C : CodeModel.AltBn128Contracts s G1 G2 GT) : Spec.Groups :=
  ⟨G1, G2, GT, fun bs => (toArray? 64#usize bs).bind C.decodeG1,
    fun bs => (toArray? 128#usize bs).bind C.decodeG2⟩

/-- `syscallPairing C` (Code Model → spec): instantiates the spec's pairing with the syscall's
    pairing `C.e`. -/
@[reducible] def syscallPairing (C : CodeModel.AltBn128Contracts s G1 G2 GT) :
    @Spec.Pairing (syscallGroups C) :=
  @Spec.Pairing.mk (syscallGroups C) C.e

/-- `programKey C` (Code Model → spec): decodes the program's constant `VERIFYING_KEY` with the
    syscalls into the spec's verification key. A point that does not decode becomes a default
    point (`0` in `G1`, `default` in `G2`). The default is harmless in both directions:
    - soundness: if a key point does not decode, the code's verifier rejects every proof
      (`programVerifier_groth16`), so no accepted `transact` meets the default;
    - completeness: the G1 points are proved to decode (`key_alpha_decodes`, `key_ic_decodes`),
      and the G2 points are assumed to (`KeyG2Decodes`). -/
@[reducible] def programKey (C : CodeModel.AltBn128Contracts s G1 G2 GT) :
    @Spec.Groth16.VerificationKey (syscallGroups C) :=
  letI : Spec.Groups := syscallGroups C
  let vk := CodeModel.VERIFYING_KEY
  { α := (C.decodeG1 vk.vk_alpha_g1).getD 0, β := (C.decodeG2 vk.vk_beta_g2).getD default,
    γ := (C.decodeG2 vk.vk_gamme_g2).getD default, δ := (C.decodeG2 vk.vk_delta_g2).getD default,
    IC := fun i => ic C vk i.val }

/-- `programDeployment C` (Code Model → spec): instantiates the spec's deployment with the
    program's key (`programKey C`) and its SOL mint address `SOL_ADDRESS`. -/
@[reducible] def programDeployment (C : CodeModel.AltBn128Contracts s G1 G2 GT) :
    @Spec.Deployment (syscallGroups C) :=
  @Spec.Deployment.mk (syscallGroups C) (programKey C) (toPubkey CodeModel.SOL_ADDRESS)

/-- `withSyscallSpec C in t`: the term `t`, with the spec instantiated by the syscalls `C` and
    the program's key (groups `syscallGroups C`, pairing `syscallPairing C`, deployment
    `programDeployment C`). Shorthand for the three `letI`s that set these instances. -/
macro "withSyscallSpec " C:term:max " in " t:term : term =>
  `(letI : Spec.Groups := syscallGroups $C
    letI : Spec.Pairing := syscallPairing $C
    letI : Spec.Deployment := programDeployment $C
    $t)

/-- `SpecRun C params`: the type of spec runs from `initWorld params`, with the spec
    instantiated by the syscalls and the program's key. -/
abbrev SpecRun (C : CodeModel.AltBn128Contracts s G1 G2 GT) [Spec.PoseidonHashes] [Spec.Sha]
    (params : Spec.InitParams) : Type :=
  withSyscallSpec C in
  Spec.Run (Spec.initWorld params)

/-- `specRun.txs`: the spec transactions of `specRun`, in order. Needed where no
    `withSyscallSpec` sets the spec instances: without it, `Spec.Run.txs specRun` fails to find
    `Spec.Groups`. Used by `run_sound`, `run_complete_except_L1_A0` and
    `run_complete_nonvacuous`. -/
abbrev SpecRun.txs {C : CodeModel.AltBn128Contracts s G1 G2 GT}
    [Spec.PoseidonHashes] [Spec.Sha] {params : Spec.InitParams} (specRun : SpecRun C params) :
    List Spec.TxInputs :=
  withSyscallSpec C in
  Spec.Run.txs specRun

end

end Connection
