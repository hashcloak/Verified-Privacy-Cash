import PrivacyCash
import Spec.Statements
import Mathlib.Data.FinEnum
open Aeneas Aeneas.Std

/-! # Mapping: code-model values to spec values

REVIEW SURFACE. How code values, chain states and code runs map to the spec's. The connection
theorems (`ConnectionTheorems.lean`) mean what these definitions say, so each is short.

A map that loses information makes a theorem weaker. Every map below is injective on the
values that matter, except where its docstring says otherwise (field elements are read mod p).

Names say where they come from:
- `Spec.…`: the spec.
- `CodeModel.…`: core-model (aliases, below).
- dot notation on a deployment `d` or a chain state `s` (`d.treeAddress`, `s.lamports k`): reads a
  value out of the code model; defined here (see "Readers"), the result is still a code value.
- no prefix: defined here, mostly maps between code and spec values (`toWorld`, `fromPubkey`, …).

Each map's docstring states its direction right after its name: (Code Model → spec) or
(spec → Code Model).
-/

/-! ## `CodeModel`: short names for the code model

Aliases for everything the review files use from core-model: its Solana and Anchor model
(`PrivacyCash.Model`) and the extracted program (`zkcash_core`). So code types read
`CodeModel.State` or `CodeModel.MerkleTreeAccount` next to the spec's `Spec.World`. They are
names only, not new definitions. -/
namespace CodeModel
export PrivacyCash.Model (AltBn128 AltBn128Contracts CommitmentData Crypto Deployment EnvStep Event
  Event.env Event.program Genesis Groth16Sound HoldsGlobalConfig HoldsTree HoldsTreeToken
  Initializable InitializeAccounts Instruction PdaCollision Pubkey Reachable Run State
  TransactAccounts TxContext TxEnv arkFr bn254ScalarModulus bytesAt globalConfigSeeds
  globalConfigSpace leBytes32 merkleTreeSeeds nullifier0Seeds nullifier1Seeds nullifierAccountSpace
  publicInputs step systemProgram treeAccountSpace treeTokenAccountSpace treeTokenSeeds zeroTree)
export zkcash_core.merkle_tree (MerkleTreeAccount)
export zkcash_core.admin (GlobalConfig)
export zkcash_core.transact (Proof SOL_ADDRESS)
export zkcash_core.utils (check_public_amount)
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

/-- `s.treeAccount k`: the tree account data stored at `k`; the all-zero tree if `k` holds no
    tree, which `WellFormed` rules out at the tree's address. -/
def State.treeAccount (s : CodeModel.State) (k : CodeModel.Pubkey) :
    CodeModel.MerkleTreeAccount :=
  match (s k).data with
  | .treeAccount t => t
  | _ => CodeModel.zeroTree

/-- `s.configAccount k`: the config account data stored at `k`; the all-zero config if `k`
    holds no config, which `WellFormed` rules out at the config's address. -/
def State.configAccount (s : CodeModel.State) (k : CodeModel.Pubkey) :
    CodeModel.GlobalConfig :=
  match (s k).data with
  | .globalConfig c => c
  | _ => ⟨Std.Array.repeat 32#usize 0#u8, 0#u16, 0#u16, 0#u16, 0#u8⟩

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

/-- `toF b` (Code Model → spec): reads 32 bytes as a big-endian number and reduces it mod p, the
    spec's field element. The reduction never applies where `toF` is used: public inputs of an
    accepted `transact` instruction are below p (the verifier rejects the rest,
    `verifyProof_canonical`), and so are the tree's stored roots and subtrees (invariant
    `WellFormed`). -/
def toF (b : Std.Array U8 32#usize) : Spec.F :=
  (Spec.natOfBE (toBytes b.val) : Spec.F)

/-- `Canonical b`: the 32 bytes, read as a big-endian number, are below p, so `toF b`
    does not reduce. With `toF b = x`, this is the spec's
    `canonicalEncoding (toBytes b.val) x`. -/
def Canonical (b : Std.Array U8 32#usize) : Prop :=
  Spec.natOfBE (toBytes b.val) < Spec.p

/-- `toArray n bs` (spec → Code Model): turns each spec byte into a code byte and packs them
    into an `n`-byte code array; `none` if `bs` does not have exactly `n` bytes. -/
def toArray (n : Usize) (bs : Spec.Bytes) : Option (Std.Array U8 n) :=
  if h : bs.length = n.val then
    some (Std.Array.from (bs.map (fun b => (⟨b⟩ : U8))) (by simp [h]))
  else none

/-- `bytesToArray n bs` (spec → Code Model): `toArray n bs`, or the all-zero array if `bs`
    does not have exactly `n` bytes, which `canonicalInputs` (32-byte public inputs) and the
    point decoding of `syscallGroups` (64/128-byte proof points) rule out in a spec run. -/
def bytesToArray (n : Usize) (bs : Spec.Bytes) : Std.Array U8 n :=
  (toArray n bs).getD (Std.Array.repeat n 0#u8)

/-- `toPubkey k` (Code Model → spec): reads the 32 bytes of a Solana address as a little-endian
    256-bit number, the spec's address. `BitVec.ofNat` reduces mod 2^256, which never applies: a
    number read from 32 bytes is at most 256^32 − 1 = 2^256 − 1 (all bytes 0xFF). -/
def toPubkey (k : CodeModel.Pubkey) : Spec.Pubkey :=
    BitVec.ofNat 256 (Spec.natOfLE (toBytes k.val))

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
  match toArray 32#usize b with
  -- `b` is a nullifier (32 bytes): the address of its PDA
  | some n => toPubkey (d.nullifierAddress i n)
  -- `b` is not 32 bytes long: does not occur, since the spec's `transact` requires 32-byte
  -- public inputs (precondition `canonicalInputs`) and the code's nullifiers are `[u8; 32]`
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

/-! ## Worlds -/

/-- `toTree t` (Code Model → spec): from the tree account `t`, creates a spec tree. The root
    index is reduced mod 100, which never applies: `WellFormed` keeps it below 100. -/
def toTree (t : CodeModel.MerkleTreeAccount) : Spec.Tree where
  nextIndex := t.next_index.val
  subtrees i := toF (t.subtrees.val[i.val]!)
  root := toF t.root
  history i := toF (t.root_history.val[i.val]!)
  rootIndex := Fin.ofNat 100 t.root_index.val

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

/-- `toWorld d rent s` (Code Model → spec): from the chain state `s`, creates a spec world. The
    addresses and rents are the deployment's (`toDeploymentData`). -/
def toWorld (d : CodeModel.Deployment) (rent : Nat → U64) (s : CodeModel.State) :
    Spec.World :=
  let dep := toDeploymentData d rent
  let tree := s.treeAccount d.treeAddress
  { state :=
      { tree := toTree tree -- ok
        nullifierAccounts := nullifierAccountsOf d s
        pool := dep.pool
        nullifierAddr := dep.nullifierAddr
        config := toConfig (s.configAccount d.configAddress) tree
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

/-- `toInputs tx` (Code Model → spec): from a `transact` instruction as sent, creates a spec
    transaction. `toF` reduces mod p, which never applies on an accepted `transact` instruction:
    the verifier rejects public inputs `≥ p` (`verifyProof_canonical`). -/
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

/-- `fromSpecProof inputs` (spec → Code Model): from a spec transaction, creates the code's
    proof argument; used for completeness over runs. `toInputs` undoes it (proved under the
    spec's preconditions); `run_complete_except_L1_A0` names the address collisions of the code
    proofs obtained this way. -/
def fromSpecProof (inputs : Spec.TxInputs) : CodeModel.Proof where
  proof_a := bytesToArray 64#usize inputs.π.A
  proof_b := bytesToArray 128#usize inputs.π.B
  proof_c := bytesToArray 64#usize inputs.π.C
  root := bytesToArray 32#usize (inputs.pubInputBytes 0)
  public_amount := bytesToArray 32#usize (inputs.pubInputBytes 1)
  ext_data_hash := bytesToArray 32#usize (inputs.pubInputBytes 2)
  input_nullifiers := Std.Array.make 2#usize
    [bytesToArray 32#usize (inputs.pubInputBytes 3), bytesToArray 32#usize (inputs.pubInputBytes 4)]
  output_commitments := Std.Array.make 2#usize
    [bytesToArray 32#usize (inputs.pubInputBytes 5), bytesToArray 32#usize (inputs.pubInputBytes 6)]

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

/-- `step.isInitialize`: the step's event is an `initialize` instruction. -/
def RunStep.isInitialize (step : RunStep) : Bool :=
  match step.event with
  | .program _ (.initialize _) _ => true
  | _ => false

/-- `step.isTransact`: the step's event is a `transact` instruction. -/
def RunStep.isTransact (step : RunStep) : Bool :=
  match step.event with
  | .program _ (.transact ..) _ => true
  | _ => false

/-- `stepsBetweenTransacts steps`: splits `steps` at its `transact` instructions: lists the steps
    before the first `transact` instruction, those between each two, and those after the last.
    Entry `j` holds the steps right before `transact` instruction `j` (and the last entry those
    after the last one); the `transact` steps themselves are in none. -/
def stepsBetweenTransacts : List RunStep → List (List RunStep)
  | [] => [[]]
  | step :: rest =>
    if step.isTransact then [] :: stepsBetweenTransacts rest
    else match stepsBetweenTransacts rest with
      | first :: others => (step :: first) :: others
      | [] => [[step]]

/-! ## A code run, mapped into the spec

A code run maps to a spec run (`toSpecRunData`): `initialize` to its start parameters
(`toInitParamsData`), the `transact` instructions to its spec transactions (`toTxInputs`), and the
admin instructions to its admin changes (`adminChanges`). Every world of the spec run is
`toWorld` of a chain state of the code run. The start world is the chain state right after `initialize`, with the three
accounts `initialize` creates at their rent, as the spec's `initWorld` has it. -/

/-- `InitParamsData`: the data of the spec's start parameters (`Spec.InitParams`), without the
    spec's rules for them and without the balances, which the spec run's world 0 holds. -/
structure InitParamsData where
  deployment : DeploymentData
  cfg : Spec.config
  initializer : Spec.Pubkey
  signers : List Spec.Pubkey

/-- `toInitParamsData d rent txEnv a after` (Code Model → spec): maps an `initialize`
    instruction (accounts `a`, in the Solana transaction's environment `txEnv`), with `after` the
    chain state right after it, to the spec's start parameters:
    - the deployment data is the deployment's (`toDeploymentData`);
    - the config is the one in the config account right after `initialize` (`toWorld after`):
      `initialize` writes the config.
    - the initializer is the authority `initialize` named, and the signers are those of its
      Solana transaction.
    The balances are not part of it: the spec run's world 0 (`startWorldOf`) holds them. -/
def toInitParamsData (d : CodeModel.Deployment) (rent : Nat → U64) (txEnv : CodeModel.TxEnv)
    (a : CodeModel.InitializeAccounts) (after : CodeModel.State) : InitParamsData where
  deployment := toDeploymentData d rent
  cfg := (toWorld d rent after).state.config
  initializer := toPubkey a.authority
  signers := txEnv.signers.map toPubkey

/-- `toTxInputs steps` (Code Model → spec): maps the `transact` instructions among `steps` to
    spec transactions (`toInputs`), in order. Every other kind of step returns none -/
def toTxInputs (steps : List RunStep) : List Spec.TxInputs :=
  steps.filterMap fun step =>
    match step.event with
    -- `transact`: its spec transaction.
    | .program txEnv (.transact a proof ext fee out1 out2) _ =>
      some (toInputs ⟨txEnv.toTxContext, a, ⟨proof, ext, fee, out1, out2⟩⟩)
    -- other
    | _ => none

/-- `adminChanges d steps` (Code Model → spec): maps the admin instructions among `steps` to
    spec admin changes, in order. Every other kind of step returns none -/
def adminChanges (d : CodeModel.Deployment) (steps : List RunStep) : List Spec.AdminChange :=
  steps.filterMap fun step =>
    match step.event with
    -- `update_deposit_limit`: an admin change that sets the deposit limit.
    | .program txEnv (.updateDepositLimit _ newLimit) _ =>
        some ⟨txEnv.signers.map toPubkey, .depositLimit newLimit.val⟩
    -- `update_global_config`: an admin change that sets the fee settings; a setting it omits
    -- keeps its value in the chain state before it.
    | .program txEnv (.updateGlobalConfig _ dep wd margin) _ =>
      let c := step.before.configAccount d.configAddress
      some ⟨txEnv.signers.map toPubkey, .feeSettings (dep.getD c.deposit_fee_rate).val
        (wd.getD c.withdrawal_fee_rate).val (margin.getD c.fee_error_margin).val⟩
    -- other
    | _ => none

/-- `adminChangesBefore d steps j` (Code Model → spec): lists the admin changes between
    `transact` instruction `j - 1` and `j` (or after the last one). -/
def adminChangesBefore (d : CodeModel.Deployment) (steps : List RunStep) (j : ℕ) :
    List Spec.AdminChange :=
  adminChanges d ((stepsBetweenTransacts steps)[j]?.getD [])

/-- `startWorldOf d rent after` (Code Model → spec): the spec run's start world, from the chain
    state `after` right after `initialize`: `toWorld after`, with the tree's, the config's and the
    pool's accounts at their rent, in the order of the spec's `initWorld`. SOL sent to these
    addresses before `initialize` is above their rent; the spec counts it as a change before the
    first spec transaction. -/
def startWorldOf (d : CodeModel.Deployment) (rent : Nat → U64) (after : CodeModel.State) :
    Spec.World :=
  let dep := toDeploymentData d rent
  let w := toWorld d rent after
  let atRent := Function.update (Function.update (Function.update w.balances
    dep.treeAccount dep.treeRent) dep.configAccount dep.configRent) dep.pool dep.rentExemptMin
  { w with balances := atRent }


/-- `worldAfterTransacts d rent w₀ steps j` (Code Model → spec): the spec run's world `j`, after
    `j` `transact` instructions. World 0 is the start world `w₀`; world `j + 1` is `toWorld` of
    the chain state right after the code run's `j`-th `transact` instruction. -/
def worldAfterTransacts (d : CodeModel.Deployment) (rent : Nat → U64) (w₀ : Spec.World)
    (steps : List RunStep) : ℕ → Spec.World
  | 0 => w₀
  | j + 1 =>
    match (steps.filter RunStep.isTransact)[j]? with
    | some step => toWorld d rent step.after
    | none => w₀

/-- `worldBeforeTransact d rent steps sₙ j` (Code Model → spec): the world right before the code
    run's `j`-th `transact` instruction: `toWorld` of the chain state just before it, or of the
    last chain state `sₙ` when `j` is past the last `transact` instruction. -/
def worldBeforeTransact (d : CodeModel.Deployment) (rent : Nat → U64) (steps : List RunStep)
    (sₙ : CodeModel.State) (j : ℕ) : Spec.World :=
  match (steps.filter RunStep.isTransact)[j]? with
  | some step => toWorld d rent step.before
  | none => toWorld d rent sₙ

/-- `SpecRunData`: the data of a spec run (`Spec.Run`), without the spec's rules for it: its
    start parameters, its spec transactions, its worlds, and its changes between spec
    transactions. -/
structure SpecRunData where
  params : InitParamsData
  txs : List Spec.TxInputs
  ws : ℕ → Spec.World
  updatedValues : ℕ → Spec.UpdatedValuesBetweenTransacts

/-- `toSpecRunData d rent steps sₙ` (Code Model → spec): maps the code run `steps`, ending in
    `sₙ`, to the data of a spec run. If the code run does not have exactly one `initialize`
    instruction, it returns `none`.

    From the code run's steps, it keeps the spec transactions (`toTxInputs`) and the admin
    changes (`adminChanges`): all the spec knows of them. The other steps (outside actions)
    are not dropped unchecked: the spec run's worlds are the chain states of the code run, and
    `ChainChangesAllowed` (`ConnectionVocabulary.lean`) compares the chain states between
    spec transactions with them, so nothing the spec does not allow can happen there. -/
def toSpecRunData (d : CodeModel.Deployment) (rent : Nat → U64) (steps : List RunStep)
    (sₙ : CodeModel.State) : Option SpecRunData :=
  match steps.filter RunStep.isInitialize with
  -- Exactly one `initialize` instruction: the spec run starts right after it.
  | [⟨_, .program txEnv (.initialize a) _, after⟩] =>
    some { params := toInitParamsData d rent txEnv a after
          -- filter out the `transaction` steps and map them to the Spec equivalent
           txs := toTxInputs steps
           ws := worldAfterTransacts d rent (startWorldOf d rent after) steps
           updatedValues := fun j =>
             let w := worldBeforeTransact d rent steps sₙ j
             ⟨w.balances, w.state.config, adminChangesBefore d steps j⟩ }
  -- No or several `initialize` instructions: not a valid spec run.
  | _ => none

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
  ⟨G1, G2, GT, fun bs => (toArray 64#usize bs).bind C.decodeG1,
    fun bs => (toArray 128#usize bs).bind C.decodeG2⟩

/-- `syscallPairing C` (Code Model → spec): instantiates the spec's pairing with the syscall's
    pairing `C.e`. -/
@[reducible] def syscallPairing (C : CodeModel.AltBn128Contracts s G1 G2 GT) :
    @Spec.Pairing (syscallGroups C) :=
  @Spec.Pairing.mk (syscallGroups C) C.e

/-- `programKey C` (Code Model → spec): decodes the program's constant `VERIFYING_KEY` with the
    syscalls into the spec's verification key. A point that does not decode becomes the default
    point, which never applies: whenever the verifier accepts, every key point decodes
    (`programVerifier_groth16`). -/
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

/-- `specRun.txs`: the spec transactions of `specRun`, in order. -/
abbrev SpecRun.txs {C : CodeModel.AltBn128Contracts s G1 G2 GT}
    [Spec.PoseidonHashes] [Spec.Sha] {params : Spec.InitParams} (specRun : SpecRun C params) :
    List Spec.TxInputs :=
  withSyscallSpec C in
  Spec.Run.txs specRun

end

end Connection
