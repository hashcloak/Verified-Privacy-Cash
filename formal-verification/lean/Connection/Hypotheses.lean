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

No code/spec difference and no Solana detail is excluded from `transact_connection` or
`run_connection`. G3a for the code excludes L1 and A0 by name, G3b excludes A0
(`Findings.lean`).

Relied on, though not a hypothesis: core-model's `EnvStep` lets no outside action change the
owner or data of a program account, and the program closes none. Double-spend protection rests
on it: a nullifier account, once created, stays (`core-model/PrivacyCash/Model/Execution.lean`).
-/

namespace Connection

variable [Spec.PoseidonHashes] [Spec.Sha]

/-! ## For every theorem -/

/-- `HashesAgree d` (assumption): the spec's hash functions are the program's. The spec leaves `H2`
    and `sha256` abstract; this fixes them. Poseidon is constrained only on canonical inputs
    (below `p`), the only ones the code hashes: nothing is assumed about bytes `≥ p`. -/
structure HashesAgree (d : CodeModel.Deployment) : Prop where
  /-- Poseidon of two canonical tree nodes is canonical and is the spec's `H2`. Stated only for
      canonical inputs because the code hashes nothing else: it hashes range-checked leaves and
      stored nodes, which are proved canonical (`WellFormed`).
      Why the assumption holds: `light-poseidon` computes in `ark_bn254::Fr` (modulus `p`) and
      writes canonical bytes. -/
  poseidon : ∀ a b h, Canonical a → Canonical b → d.crypto.hasher.hash_pair a b = ok h →
    Canonical h ∧ toF h = Spec.PoseidonHashes.H2 (toF a) (toF b)
  /-- The program's zero hashes `0, …, 26` are canonical and equal the spec's `Z 0, …, Z 26`.
      Why the assumption holds: they are Poseidon outputs (checked by the fork's
      `zero_bytes_are_empty_subtree_roots` test), and entry 0 is zero. -/
  zeroBytes : ∃ z, d.crypto.hasher.zero_bytes = ok z ∧
    ∀ i, i ≤ 26 → Canonical (z.val[i]!) ∧ toF (z.val[i]!) = Spec.Z i
  /-- The program's SHA-256 is the spec's `sha256` (used for the external data hash). -/
  sha256 : ∀ x h, d.crypto.sha256.hash x = ok h → toBytes h.val = Spec.Sha.sha256 (toBytes x.val)

/-- `SameRent rent sysvarRent` (assumption): the code and the spec use the same rent. The spec
    takes its rent amounts as given (`toWorld` reads them from `rent`); the code reads Solana's
    `Rent` sysvar (`sysvarRent`, the runtime's, not the sender's). Ruled out: a Solana transaction
    that sees a different rent, or none. `transact_connection` takes it for its `transact`
    instruction, `run_connection` for every program instruction (`SameRentInRun`). -/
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

The statements about example code runs (`NonVacuityStatements.lean`, `Findings.lean`,
`CodeModelStatements.lean`) claim that every hypothesis of a connection theorem holds. Each structure below lists those hypotheses, one
field per hypothesis of the theorem, under the theorem's own names, and adds that no address
collision occurs (the theorems' break). The findings' exclusions (L1, A0) are not included: the
statements name them separately. -/

section
variable {G1 G2 GT : Type} [AddCommGroup G1] [Module Spec.F G1] [Inhabited G2] [CommGroup GT]

/-- `TransactConnectionHypotheses d rent C tx sysvarRent s`: every hypothesis of
    `transact_connection` holds for the `transact` instruction `tx`, with the `Rent` sysvar
    `sysvarRent`, in the chain state `s`, and no address collision occurs. -/
structure TransactConnectionHypotheses (d : CodeModel.Deployment) (rent : Nat → U64)
    (C : CodeModel.AltBn128Contracts d.crypto.altBn128 G1 G2 GT) (tx : TransactTx)
    (sysvarRent : Option (Nat → U64)) (s : CodeModel.State) : Prop where
  /-- The program is not the System Program. -/
  notSystem : ProgramNotSystem d
  /-- The pairing laws hold. -/
  laws : PairingLaws C.e
  /-- The hashes are the spec's. -/
  hashes : HashesAgree d
  /-- Every rent amount is positive. -/
  rentPositive : RentIsPositive rent
  /-- No PDA signs, and the circuit keeps the nullifiers distinct. -/
  txAssumptions : TransactAssumptions d tx.ctx tx.args.proof
  /-- The sysvar's rent is the spec's. -/
  sameRent : SameRent rent sysvarRent
  /-- A code run from genesis reached `s`. -/
  reachable : CodeModel.Reachable d s
  /-- No address collision occurs. -/
  noCollision : ¬ AddressCollision d {tx.args.proof}

/-- `RunConnectionHypotheses d rent C s₀ steps sₙ`: every hypothesis of `run_connection` holds
    for the code run `steps` from `s₀` to `sₙ`, and no address collision occurs. -/
structure RunConnectionHypotheses (d : CodeModel.Deployment) (rent : Nat → U64)
    (C : CodeModel.AltBn128Contracts d.crypto.altBn128 G1 G2 GT) (s₀ : CodeModel.State)
    (steps : List RunStep) (sₙ : CodeModel.State) : Prop where
  /-- The program is not the System Program. -/
  notSystem : ProgramNotSystem d
  /-- The pairing laws hold. -/
  laws : PairingLaws C.e
  /-- The hashes are the spec's. -/
  hashes : HashesAgree d
  /-- `TransactAssumptions` holds for every `transact` instruction of the code run. -/
  everyTxAssumptions : TransactAssumptionsInRun d steps
  /-- Every program instruction of the code run sees the spec's rent. -/
  sameRent : SameRentInRun rent steps
  /-- `s₀` is a genesis state: the program owns no account. -/
  genesis : CodeModel.Genesis d.programId s₀
  /-- The steps form a code run from `s₀` to `sₙ`. -/
  codeRun : CodeRun d s₀ steps sₙ
  /-- No address collision occurs. -/
  noCollision : ¬ AddressCollision d (proofsIn steps)

/-- `TransactCompleteHypotheses d rent C tx sysvarRent s`: every hypothesis of
    `transact_complete_except_L1_A0` holds for the `transact` instruction `tx`, with the `Rent`
    sysvar `sysvarRent`, in the chain state `s`, except the exclusions of L1 and A0, and no address
    collision occurs. -/
structure TransactCompleteHypotheses (d : CodeModel.Deployment) (rent : Nat → U64)
    (C : CodeModel.AltBn128Contracts d.crypto.altBn128 G1 G2 GT) (tx : TransactTx)
    (sysvarRent : Option (Nat → U64)) (s : CodeModel.State) : Prop where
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
  /-- The sysvar's rent is the spec's. -/
  sameRent : SameRent rent sysvarRent
  /-- The signer is a plain system account. -/
  signerPlain : SignerIsPlain s tx.accounts
  /-- The program is initialized. -/
  initialized : Initialized d s
  /-- A code run from genesis reached `s`. -/
  reachable : CodeModel.Reachable d s
  /-- The right accounts are listed. -/
  accounts : AccountsListed d tx.accounts tx.args.proof
  /-- No address collision occurs. -/
  noCollision : ¬ AddressCollision d {tx.args.proof}

/-- `RunCompleteHypotheses d rent C params specRun`: every hypothesis of
    `run_complete_except_L1_A0` holds for the spec run `specRun` from `initWorld params`, except
    the exclusions of L1 and A0, and no address collision occurs. -/
structure RunCompleteHypotheses (d : CodeModel.Deployment) (rent : Nat → U64)
    (C : CodeModel.AltBn128Contracts d.crypto.altBn128 G1 G2 GT) (params : Spec.InitParams)
    (specRun : SpecRun C params) : Prop where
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
  /-- `params` are this deployment's, mapped (`toDeploymentData`). -/
  deployment : params.deploymentData = toDeploymentData d rent
  /-- No address collision occurs. -/
  noCollision : ¬ AddressCollision d (fromSpecProof '' {tx | tx ∈ specRun.txs})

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
