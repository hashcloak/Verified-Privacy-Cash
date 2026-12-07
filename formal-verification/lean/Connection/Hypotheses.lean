import Connection.CodeModelAssumptions
import Connection.AddressCollision
open Aeneas Aeneas.Std Result

/-! # The hypotheses that link the code to the spec

REVIEW SURFACE. The connection theorems (`ConnectionTheorems.lean`) take hypotheses from three
places:
- about the spec: its trusted assumptions T0–T3 (`Spec/Statements.lean`);
- about the code alone: `CodeModelAssumptions.lean`, and core-model's own (`core-model/README.md`);
- linking the two: this file.

First the links every theorem needs, then the premises only completeness needs, then each
connection theorem's hypotheses bundled into one structure (for the example code runs).

No code/spec difference and no Solana detail is excluded from `transact_sound` or
`run_sound`. G3a for the code excludes L1 and A0 by name, G3b excludes A0
(`Findings.lean`).

Relied on, though not a hypothesis: core-model's `EnvStep` lets no outside action change the
owner or data of a program account, and the program closes none. Double-spend protection rests
on it: a nullifier account, once created, stays (`core-model/PrivacyCash/Model/Execution.lean`).
-/

namespace Connection

variable [Spec.PoseidonHashes] [Spec.Sha]

/-! ## For every theorem -/

/-- `HashesAgree d` (assumption): the spec's hash functions are the program's. The spec leaves `H2`
    and `sha256` abstract; this fixes them. Poseidon is constrained only on inputs that are field
    elements (`toF?`): nothing is assumed about bytes `≥ p`. -/
structure HashesAgree (d : CodeModel.Deployment) : Prop where
  /-- Poseidon of two field elements is the field element the spec's `H2` gives.
      Why the assumption holds: `light-poseidon` computes in `ark_bn254::Fr` (modulus `p`) and
      writes canonical bytes. -/
  poseidon : ∀ a b h x y, toF? a = some x → toF? b = some y →
    d.crypto.hasher.hash_pair a b = ok h → toF? h = some (Spec.PoseidonHashes.H2 x y)
  /-- The program's zero hashes `0, …, 26` are the spec's `Z 0, …, Z 26`.
      Why the assumption holds: they are Poseidon outputs (checked by the fork's
      `zero_bytes_are_empty_subtree_roots` test), and entry 0 is zero. -/
  zeroBytes : ∃ z, d.crypto.hasher.zero_bytes = ok z ∧
    ∀ i, i ≤ 26 → toF? z.val[i]! = some (Spec.Z i)
  /-- The program's SHA-256 is the spec's `sha256` (used for the external data hash). -/
  sha256 : ∀ x h, d.crypto.sha256.hash x = ok h → toBytes h.val = Spec.Sha.sha256 (toBytes x.val)

/-- `SameRent rent sysvarRent` (assumption): the code and the spec use the same rent. The spec
    takes its rent amounts as given (`toWorld?` reads them from `rent`); the code reads Solana's
    `Rent` sysvar (`sysvarRent`, the runtime's, not the sender's). Ruled out: a Solana transaction
    that sees a different rent, or none. `transact_sound` takes it for its `transact`
    instruction, `run_sound` for every program instruction (`SameRentInRun`). -/
def SameRent (rent : Nat → U64) (sysvarRent : Option (Nat → U64)) : Prop := sysvarRent = some rent

/-- `SameRentInRun rent steps` (assumption, for a code run): every program instruction of the
    code run `steps` sees the spec's rent (`SameRent`). -/
def SameRentInRun (rent : Nat → U64) (steps : List RunStep) : Prop :=
  ∀ step ∈ steps, ∀ txEnv ix emitted, step.event = .program txEnv ix emitted →
    SameRent rent txEnv.minimumBalance

/-! ## For completeness, and G3a and G3b for the code: the `transact` instruction as submitted

These describe only the `transact` instruction as submitted.
That Anchor's account checks then pass is proved, not assumed. -/

/-- `AccountsListed d a proof` (premise): the `transact` instruction lists the right accounts:
    the tree, the pool, the config, the four nullifier addresses of the proof's nullifiers, and
    the System Program. Why a premise: a spec transaction has no account list, so the spec cannot
    require the right one. Nothing is lost: Anchor rejects a `transact` instruction that lists
    any other account. -/
structure AccountsListed (d : CodeModel.Deployment) (a : CodeModel.TransactAccounts)
    (proof : CodeModel.Proof) : Prop where
  /-- The tree's account (the program's `tree_account`, seed `"merkle_tree"`). -/
  tree : a.treeAccount = d.treeAddress
  /-- The pool, which the program calls `tree_token_account` (seed `"tree_token"`). -/
  pool : a.treeTokenAccount = d.poolAddress
  /-- The config (the program's `global_config`, seed `"global_config"`). -/
  config : a.globalConfig = d.configAddress
  /-- Nullifier 0's new account (slot 0). -/
  nullifier0 : a.nullifier0 = d.pda (CodeModel.nullifier0Seeds proof.input_nullifiers.val[0]!)
  /-- Nullifier 1's new account (slot 1). -/
  nullifier1 : a.nullifier1 = d.pda (CodeModel.nullifier1Seeds proof.input_nullifiers.val[1]!)
  /-- Nullifier 1's other slot (slot 0); Anchor checks it is unused. -/
  nullifier2 : a.nullifier2 = d.pda (CodeModel.nullifier0Seeds proof.input_nullifiers.val[1]!)
  /-- Nullifier 0's other slot (slot 1); Anchor checks it is unused. -/
  nullifier3 : a.nullifier3 = d.pda (CodeModel.nullifier1Seeds proof.input_nullifiers.val[0]!)
  /-- The System Program, which `init` calls to create the nullifier accounts. -/
  systemProg : a.systemProgram = CodeModel.systemProgram

/-- `SignerIsPlain s a` (by design: not modelled in the spec): the signer is owned by the System
    Program and holds no data. On Solana only such an account can pay; the spec does not model
    account owners.

    The signer pays (deposit, nullifier rent) by System Program transfer, which requires exactly
    this (`systemTransferBalances`). This premise is not needed when the signer pays nothing (a
    withdrawal whose nullifier addresses already hold the rent). The code accepts those
    `transact` instructions anyway, so excluding them hides no difference. -/
def SignerIsPlain (s : CodeModel.State) (a : CodeModel.TransactAccounts) : Prop :=
  -- plain: owned by the System Program (only the owner may debit) and holding no data
  (s a.signer).owner = CodeModel.systemProgram ∧ (s a.signer).data.isEmpty

/-- `ReachesProgram d s a proof`: what G3a and G3b for the code take about the `transact`
    instruction as the honest owner submits it. With these, `SameRent` and the spec's preconditions,
    Anchor's account checks pass (proved in `transact_complete_except_L1_A0`, which takes the same
    conditions). -/
structure ReachesProgram (d : CodeModel.Deployment) (s : CodeModel.State)
    (a : CodeModel.TransactAccounts) (proof : CodeModel.Proof) : Prop where
  /-- The `transact` instruction lists the right accounts. -/
  accounts : AccountsListed d a proof
  /-- The signer is a plain system account. -/
  signerPlain : SignerIsPlain s a

/-! ## Every hypothesis of a connection theorem, bundled

Each connection theorem (`ConnectionTheorems.lean`) takes one structure below: its own
hypotheses, one field per hypothesis, with the label and comment it had as a binder. The
hypotheses every theorem shares (`ProgramNotSystem`, `PairingLaws`, `HashesAgree`) are stated
once, as the section variables of `ConnectionTheorems.lean`. The theorem's inputs (`d`, `rent`,
`C`, the instruction, the states) are the structure's parameters; the findings' exclusions (L1,
A0) stay on the theorems. The statements about example code runs
(`NonVacuityStatements.lean`, `Findings.lean`, `CodeModelStatements.lean`) claim the same
structures and the shared hypotheses, so they claim exactly the theorems' hypotheses. -/

section
variable {G1 G2 GT : Type} [AddCommGroup G1] [Module Spec.F G1] [Inhabited G2] [CommGroup GT]

/-- `TransactSoundHypotheses d rent C tx sysvarRent oldState`: the hypotheses of `transact_sound`
    for the `transact` instruction `tx`, with the `Rent` sysvar `sysvarRent`, in the chain state
    `oldState`. -/
structure TransactSoundHypotheses (d : CodeModel.Deployment) (rent : Nat → U64)
    (C : CodeModel.AltBn128Contracts d.crypto.altBn128 G1 G2 GT) (tx : TransactTx)
    (sysvarRent : Option (Nat → U64)) (oldState : CodeModel.State) : Prop where
  /-- [assumption] Positive rent. -/
  rentPositive : RentIsPositive rent
  /-- [assumption] No PDA signs; the circuit keeps the nullifiers distinct. -/
  txAssumptions : TransactAssumptions d tx.ctx tx.args.proof
  /-- [assumption] Same rent as the spec. -/
  sameRent : SameRent rent sysvarRent
  /-- [premise] A code run reached `oldState`, starting where the program owns no account. -/
  reachable : CodeModel.Reachable d oldState

/-- `RunSoundHypotheses d rent C s₀ steps sₙ`: the hypotheses of `run_sound` for the code run
    `steps` from `s₀` to `sₙ`. -/
structure RunSoundHypotheses (d : CodeModel.Deployment) (rent : Nat → U64)
    (C : CodeModel.AltBn128Contracts d.crypto.altBn128 G1 G2 GT) (s₀ : CodeModel.State)
    (steps : List RunStep) (sₙ : CodeModel.State) : Prop where
  /-- [assumption] As in `transact_sound`, for every `transact` instruction of the code run. -/
  everyTxAssumptions : TransactAssumptionsInRun d steps
  /-- [assumption] Every instruction sees the spec's rent. -/
  sameRent : SameRentInRun rent steps
  /-- [premise] At `s₀` the program owns no account. -/
  genesis : CodeModel.Genesis d.programId s₀
  /-- [premise] `steps` is a code run from `s₀` to `sₙ` (the Code Model's `Run`, with its
      states). -/
  codeRun : CodeRun d s₀ steps sₙ

/-- `TransactCompleteHypotheses d rent C tx sysvarRent oldState`: the hypotheses of
    `transact_complete_except_L1_A0` for the `transact` instruction `tx`, with the `Rent` sysvar
    `sysvarRent`, in the chain state `oldState`, except the exclusions of L1 and A0. -/
structure TransactCompleteHypotheses (d : CodeModel.Deployment) (rent : Nat → U64)
    (C : CodeModel.AltBn128Contracts d.crypto.altBn128 G1 G2 GT) (tx : TransactTx)
    (sysvarRent : Option (Nat → U64)) (oldState : CodeModel.State) : Prop where
  /-- [assumption] The hash and syscalls return values. -/
  crypto : CryptoSucceeds d.crypto C
  /-- [assumption] 64-bit `usize`, positive rent. -/
  runtime : RuntimeFacts rent
  /-- [assumption] Only the program creates accounts at its addresses. -/
  pdas : PdasOnlyByProgram d oldState
  /-- [assumption] Same rent as the spec. -/
  sameRent : SameRent rent sysvarRent
  /-- [design: not modelled] The signer is a plain system account, so it can pay. -/
  signerPlain : SignerIsPlain oldState tx.accounts
  /-- [premise] The program is initialized. -/
  initialized : Initialized d oldState
  /-- [premise] A code run reached `oldState`, starting where the program owns no account. -/
  reachable : CodeModel.Reachable d oldState
  /-- [premise] The right accounts are listed in the instruction's account slots. -/
  accounts : AccountsListed d tx.accounts tx.args.proof

/-- `RunCompleteHypotheses d rent C params`: the hypotheses of `run_complete_except_L1_A0` for
    spec runs from `initWorld params`, except the exclusions of L1 and A0. -/
structure RunCompleteHypotheses (d : CodeModel.Deployment) (rent : Nat → U64)
    (C : CodeModel.AltBn128Contracts d.crypto.altBn128 G1 G2 GT) (params : Spec.InitParams) :
    Prop where
  /-- [assumption] The hash and syscalls return values. -/
  crypto : CryptoSucceeds d.crypto C
  /-- [assumption] 64-bit `usize`, positive rent. -/
  runtime : RuntimeFacts rent
  /-- [premise] `params` are this deployment's, mapped (`toDeploymentData`). -/
  deployment : params.deploymentData = toDeploymentData d rent

/-- `LivenessCodeHypotheses d rent C s`: the hypotheses that G3a and G3b for the code
    (`CodeModelStatements.lean`) take about the deployment and the chain state `s`. Those about
    the `transact` instruction are named in their statements. -/
structure LivenessCodeHypotheses (d : CodeModel.Deployment) (rent : Nat → U64)
    (C : CodeModel.AltBn128Contracts d.crypto.altBn128 G1 G2 GT) (s : CodeModel.State) : Prop
    where
  /-- The program is not the System Program. -/
  notSystem : ProgramNotSystem d
  /-- The pairing laws hold. -/
  laws : PairingLaws C.e
  /-- The hashes are the spec's. -/
  hashes : HashesAgree d
  /-- The hash and the syscalls return values. -/
  crypto : CryptoSucceeds d.crypto C
  /-- `usize` is 64 bits, and every rent amount is positive. -/
  runtime : RuntimeFacts rent
  /-- Only the program creates accounts at its addresses. -/
  pdas : PdasOnlyByProgram d s
  /-- A code run from genesis reached `s`. -/
  reachable : CodeModel.Reachable d s
  /-- The program is initialized. -/
  initialized : Initialized d s

end

end Connection
