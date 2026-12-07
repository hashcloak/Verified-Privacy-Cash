import Connection.Proofs.Records
import Connection.Proofs.StepComplete
import Connection.Proofs.RunComplete
open Aeneas Aeneas.Std Result

/-! # Connection theorems

REVIEW SURFACE, with `Connection/Mapping.lean` (how code values and code runs map to the
spec), `Connection/ConnectionVocabulary.lean` (code runs, and the conclusions the theorems claim),
`Connection/Hypotheses.lean` (the hypotheses) and `Connection/Findings.lean` (the
differences found). Every proof here is one line pointing into `Connection/Proofs/`, which is
not for review.

## What we show: the code is sound and complete with respect to the spec

`toWorld?` maps a chain state to a spec world, leaving out what the spec does not model (e.g.
rent; on `?`, see "Reading the theorems"). The code's `step` on a `transact` instruction and the spec's `transact` must then agree:

    chain state s ── step (transact instruction) ──▶ s'
         │                                           │
      toWorld                                     toWorld
         ▼                                           ▼
    spec world  w ──────────── spec's transact ────▶ w'

- **Soundness (code ⟹ spec):** whenever `step` accepts a `transact` instruction, the spec's
  `transact` holds between the worlds of `s` and `s'` (all preconditions, exact effects).
  `transact_sound`. Over runs, every code run is checked step by step (1a at every `transact`
  instruction, the spec's rule for every other step) and, mapped field by field into a
  `Spec.Run`, is a spec run: `run_sound`.
- **Completeness (spec ⟹ code):** whenever the spec allows a spec transaction, `step` accepts
  its `transact` instruction and ends in a chain state that maps to the spec's `w'`.
  `transact_complete_except_L1_A0`; over runs, every spec run is the image of a code run under
  the same map, checked step by step as in 1b: `run_complete_except_L1_A0`.

**How this finds errors, and why two sets of theorems.** Soundness fails if the code accepts what
the spec forbids (a missing check: double spends, stolen funds); completeness fails if it rejects
what the spec allows (an extra check: stuck funds, blocked users). `Findings.lean` proves each
such failure with a counterexample. The two directions are separate theorems because
completeness needs more hypotheses and excludes findings L1 and A0; kept apart, soundness holds
for every `transact` instruction the code accepts.

### Reading the theorems

- **Maps ending in `?`** (`toWorld?`, `toInputs?`, …; `Mapping.lean`) can fail: they return
  `none` when a code value has no spec counterpart. That is the case for 32 bytes whose number is
  p or more (the spec's field elements are below p), a tree root index of 100 or more (the spec
  keeps 100 roots), and a chain state without the program's tree or config (a spec world has
  both). Each theorem claims that the maps it uses return a value (`= some …`, or through
  `TransactHolds`, `HoldsMapped`, `RunStep.AllowedBetweenTransacts`), so code that produced such a
  value would make the theorem fail.
- **Breaks:** collision resistance of derived addresses is not assumed: theorems end in "… or
  an address collision occurs" (`AddressCollision.lean`).
- **Inputs** (marked `[input]` in each theorem; the theorems hold for all of them):
  - `d : Deployment`: the deployed program (its id, addresses, crypto, admin key).
  - `rent`: the rent-exempt minimum by account size that the spec uses (`toWorld`).
  - `tx : TransactTx` (`Mapping.lean`): the `transact` instruction as the sender sends it,
    everything the sender chooses: `tx.ctx` the Solana transaction's signers (core-model's
    `TxContext`), `tx.accounts` the accounts listed, `tx.args` the instruction data.
  - `sysvarRent`: the `Rent` sysvar as the runtime gives it; the sender does not choose it.
    `tx.env sysvarRent` is what the code receives besides accounts and data (`TxEnv`).
  - `oldState`: the chain state before an instruction, reached by a code run
    (core-model's `Reachable`); `newState`: the chain state `step` returns.
  - Over runs: a code run is the Code Model's `Run` with the chain states around each event
    kept (`CodeRun`): `s₀` a chain state where the program owns no account, `steps` the steps
    from it to `sₙ`, each an event (a program instruction or an outside action) with the chain
    states just before and just after it.
  A hypothesis restricts an input only if it mentions it; none bounds `tx`'s values.
- **Labels** say why each hypothesis is fair to assume. `[premise]`, `[owner]`, `[limit]` and
  `[assumption Tn]` are the spec's (`Spec/Statements.lean`, "Where each hypothesis comes from");
  the connection adds three:
  - `[assumption]`: a fact about Solana, the libraries or the deployment that Lean cannot prove.
    If it is false, the theorem says nothing.
  - `[design]`: it excludes cases that Solana rejects, through a detail the spec does not model.
  - `[finding]`: it excludes a difference between code and spec; `Findings.lean` proves the
    theorem false without it.
- **Non-vacuity** is in `NonVacuityStatements.lean`.

## Results

The **handler** (the Code Model's term) is the program's function for a `transact` instruction:
the extracted `zkcash_core::transact::transact`, which `step` calls. `step` runs Anchor's
account checks and `init`s, then the handler, then the runtime's lamport check.

- **Soundness holds.** For the whole `step` (Anchor, handler, runtime) and every code run,
  everything the code accepts, the spec allows. No differences found. `transact_sound`,
  `run_sound`.
- **Completeness fails: findings L1 and A0.** `step` rejects two kinds of `transact` instruction
  whose spec transaction the spec allows; `Findings.lean` gives a counterexample for each.
  - **L1:** an internal transfer (external amount zero).
  - **A0:** a proof whose `proof_a` is the 64 zero bytes (the identity point).

The spec's security goals stated of the code, which follow from these theorems, are in
`Connection/CodeModelStatements.lean`.-/

namespace Connection

section
variable {G1 G2 GT : Type} [AddCommGroup G1] [Module Spec.F G1] [Inhabited G2]
  [CommGroup GT] [Spec.PoseidonHashes] [Spec.Sha]

/-! ## The connection theorems

Every theorem below assumes the following about the deployment `d` (they are its first
arguments):
-/

variable {d : CodeModel.Deployment}                        -- [input] the deployed program
  {rent : Nat → U64}                                       -- [input] the spec's rent
  (notSystem : ProgramNotSystem d)                         -- [assumption] see the definition
  (C : CodeModel.AltBn128Contracts d.crypto.altBn128 G1 G2 GT)
                                                           -- [assumption] the syscall contracts
  (laws : PairingLaws C.e)                                 -- [assumption] the pairing laws
  (hashes : HashesAgree d)                                 -- [assumption] the hashes are the spec's
include notSystem laws hashes

/-! ## The soundness theorems

If the Code Model's `step` accepts a `transact` instruction, the spec allows its spec transaction,
with the same result; likewise for runs. -/

/-! ### 1a. Soundness of the `transact` instruction: what the code accepts, the spec allows -/

/-- **Every `transact` instruction the code accepts satisfies the spec's `transact`.** If a code
    run from genesis reaches `oldState` and `step` then accepts a `transact` instruction, with new
    chain state `newState`, the instruction and both chain states map into the spec, and the
    spec's `transact` holds between them (`TransactHolds`): every precondition, the proof check
    included, and exactly the spec's effects. Or an address collision occurs
    (`AddressCollision`). -/
theorem transact_sound
    {tx : TransactTx}                                      -- [input] the `transact` instruction as sent: signers, accounts, data
    {sysvarRent : Option (Nat → U64)}                      -- [input] the `Rent` sysvar the runtime gives it
                                                           --   (core-model's `TxEnv.minimumBalance`: an `Option`
                                                           --   because `Rent::get()` can fail)
    {oldState : CodeModel.State}                           -- [input] the chain state before the instruction
    (rentPositive : RentIsPositive rent)                   -- [assumption] positive rent
    (txAssumptions : TransactAssumptions d tx.ctx tx.args.proof)
                                                           -- [assumption] no PDA signs; the circuit keeps
                                                           --   the nullifiers distinct
    (sameRent : SameRent rent sysvarRent)                  -- [assumption] same rent as the spec
    (reachable : CodeModel.Reachable d oldState) :         -- [premise] a code run reached `oldState`, starting
                                                           --   where the program owns no account
    withSyscallSpec C in
    TransactSound d rent tx sysvarRent oldState            -- 1a's claim: if `step` accepts, with new state
                                                           --   `newState`, the spec's `transact` holds from
                                                           --   `oldState` to `newState`, all mapped
      ∨ AddressCollision d {tx.args.proof} :=              -- or a break: an address collision
  transact_sound_of notSystem C laws hashes rentPositive txAssumptions sameRent reachable


/-! ### 1b. Soundness over runs: every code run is a spec run

A code run is a list of steps, each an event with the chain states right before and after it
(`CodeRun`). The Code Model's `Run` is a `Prop` and does not record these states;
`codeRun_iff_run` shows that both have the same code runs, so `run_sound` covers every code run. -/

omit notSystem laws hashes [Spec.PoseidonHashes] [Spec.Sha] in
/-- **`CodeRun` is the Code Model's `Run`, with its states.** The events of every `CodeRun` form a
    `Run`, and every `Run` can be recorded as a `CodeRun` with the same events. A `Run` can have
    several recordings, because an outside action (`EnvStep`) may lead to several states;
    `run_sound` holds for all of them.

    It is about the Code Model alone, so it is stated without this section's shared assumptions
    (`notSystem`, `laws`, `hashes`) and the spec's hash instances; the `omit … in` line above
    removes them, as Lean would otherwise add them to every theorem in the section. -/
theorem codeRun_iff_run
    {s₀ sₙ : CodeModel.State}                              -- [input] the first and last chain state
    {events : List CodeModel.Event} :                      -- [input] the events in between
    (∃ steps, CodeRun d s₀ steps sₙ ∧ steps.map RunStep.event = events) ↔
      CodeModel.Run d s₀ events sₙ :=
  ⟨fun ⟨_, h, he⟩ => he ▸ h.toRun, Run.toCodeRun⟩

/-- **Every code run, mapped, is a spec run.** For a code run from genesis, one of three cases
    holds:
    - **Not initialized:** the program was never initialized: only outside actions happened, and
      the program holds no accounts.
    - **A spec run:** the program was initialized, and the code run, mapped, is a spec run
      `specRun` from `initWorld params`. The code run is `preInit`, then its `initialize`
      instruction `init`, then `run`, and
      1. before `init`, only outside actions happened;
      2. `init` starts `specRun` as the spec says (`InitializeStarts`);
      3. `run`, cut at its `transact` instructions (`splitAtTransacts`), is `specRun`:
         (i) its spec transactions, worlds and changes between spec transactions are
         `specRun`'s; (ii) every `transact` instruction satisfies the spec's `transact`, as
         `specRun.step` requires; (iii) every other step is allowed on its own, as
         `specRun.allowed` requires of the changes between spec transactions.
    - **A break:** an address collision among the code run's proofs. -/
theorem run_sound
    {s₀ sₙ : CodeModel.State}                              -- [input] genesis and the chain state reached
    {steps : List RunStep}                                 -- [input] the steps to `sₙ`
    (everyTxAssumptions : TransactAssumptionsInRun d steps) -- [assumption] as in `transact_sound`,
                                                           --   for every `transact` instruction of the code run
    (sameRent : SameRentInRun rent steps)                  -- [assumption] every instruction sees the
                                                           --   spec's rent
    (genesis : CodeModel.Genesis d.programId s₀)           -- [premise] at `s₀` the program owns no account
    (codeRun : CodeRun d s₀ steps sₙ) :                    -- [premise] `steps` is a code run from `s₀` to `sₙ`
                                                           --   (the Code Model's `Run`, with its states)
    withSyscallSpec C in
    -- Either the program was never initialized,
    NotInitialized d steps sₙ
    -- or it was, and the code run, mapped, is a spec run: for some start parameters `params` and
    -- spec run `specRun`, the code run is `preInit`, `init`, `run`, in this order, and
    ∨ (∃ (preInit : List RunStep) (init : RunStep) (run : List RunStep)
         (params : Spec.InitParams) (specRun : SpecRun C params),
         steps = preInit ++ init :: run
         -- (1) before `initialize`, only outside actions happened;
         ∧ (∀ step ∈ preInit, step.event = .env)
         -- (2) `initialize` starts the spec run as the spec says;
         ∧ InitializeStarts d rent init params
         -- (3) the rest of the code run is the spec run. `split` is `run`, cut into one segment
         --     per `transact` instruction (`splitAtTransacts_correct` below):
         ∧ let split := splitAtTransacts run
           -- (i) its spec transactions `txs`, worlds `ws` and changes between spec transactions
           --     `updatedValues` are the spec run's;
           split.specTxs? = some specRun.txs
           ∧ (∀ j, split.specWorlds? d rent params j = some (specRun.ws j))
           ∧ (∀ j, split.specUpdatedValues? d rent params j = some (specRun.updatedValues j))
           -- (ii) the spec run's `step`: every `transact` instruction satisfies the spec's
           --      `transact`;
           ∧ (∀ t ∈ split.transacts, TransactHolds d rent t.tx t.before t.after)
           -- (iii) the spec run's `allowed`: every other step is allowed.
           ∧ (∀ step ∈ split.others, step.AllowedBetweenTransacts d rent))
    -- or an address collision occurred.
    ∨ AddressCollision d (proofsIn steps) :=
  run_sound_of notSystem C laws hashes everyTxAssumptions sameRent genesis codeRun

omit notSystem laws hashes [Spec.PoseidonHashes] [Spec.Sha] in
/-- **The split is the code run, cut at its `transact` instructions.** Joined, the pieces of
    `splitAtTransacts run` are `run`, in order, and no other step (`SplitRun.others`) is a
    `transact` instruction. So the claims that `run_sound` and `run_complete_except_L1_A0` make
    of `split.transacts` and `split.others` cover every step of `run` exactly once. -/
theorem splitAtTransacts_correct
    (run : List RunStep) :                                 -- [input] steps of a code run
    -- joined, the pieces are `run`, in order;
    (splitAtTransacts run).join = run
    -- no step between the `transact` instructions is a `transact` instruction
    ∧ ∀ step ∈ (splitAtTransacts run).others, step.asTransact? = none :=
  splitAtTransacts_correct_of run

/-! ## The completeness theorems

If the spec allows a spec transaction, the Code Model's `step` accepts its `transact` instruction,
with the spec's result; likewise for runs. It fails exactly for findings L1 and A0
(`Findings.lean`). -/

/-! ### 2a. Completeness of the `transact` instruction: what the spec allows, the code does -/

/-- **Every spec transaction the spec allows, the code accepts as a `transact` instruction, with
    the spec's result, except for findings L1 and A0.** Suppose that
    - a code run from genesis reached `oldState` and initialized the program,
    - `tx` lists the right accounts (`AccountsListed`), and
    - `tx` and `oldState` map into the spec, and the spec allows the spec transaction in that
      world (`SpecAllows`).
    Then the Code Model's `step` accepts `tx` in `oldState`, and its new chain state `newState`
    maps to the spec's world after the spec transaction (`TransactComplete`). Or an address
    collision occurs (`AddressCollision`). Excluded, as it fails there:
    - **L1:** a zero external amount (an internal transfer);
    - **A0:** `proof_a` is the 64 zero bytes. -/
theorem transact_complete_except_L1_A0
    {tx : TransactTx}                                      -- [input] the `transact` instruction as sent: signers, accounts, data
    {sysvarRent : Option (Nat → U64)}                      -- [input] the `Rent` sysvar the runtime gives it
                                                           --   (core-model's `TxEnv.minimumBalance`: an `Option`
                                                           --   because `Rent::get()` can fail)
    {oldState : CodeModel.State}                           -- [input] the chain state before the instruction
    (crypto : CryptoSucceeds d.crypto C)                   -- [assumption] the hash and syscalls return values
    (runtime : RuntimeFacts rent)                          -- [assumption] 64-bit `usize`, positive rent
    (pdas : PdasOnlyByProgram d oldState)                  -- [assumption] only the program creates
                                                           --   accounts at its addresses
    (sameRent : SameRent rent sysvarRent)                  -- [assumption] same rent as the spec
    (signerPlain : SignerIsPlain oldState tx.accounts)     -- [design: not modelled] the signer is a plain
                                                           --   system account, so it can pay
    (initialized : Initialized d oldState)                 -- [premise] the program is initialized
    (reachable : CodeModel.Reachable d oldState)           -- [premise] a code run reached `oldState`, starting
                                                           --   where the program owns no account
    (accounts : AccountsListed d tx.accounts tx.args.proof) -- [premise] the right accounts are listed in the
                                                           --   instruction's account slots
    (notL1 : tx.args.extAmount.val ≠ 0)                    -- [finding L1] excluded
    (notA0 : tx.args.proof.proof_a.val ≠ List.replicate 64 0#u8) : -- [finding A0] excluded
    -- If the spec allows this spec transaction,
    SpecAllows C rent oldState tx →
      withSyscallSpec C in
      -- then the Code Model's `step` accepts the `transact` instruction, and the old and new
      -- chain states map to the spec's old and new world,
      TransactComplete d rent tx sysvarRent oldState
      -- or an address collision occurred.
      ∨ AddressCollision d {tx.args.proof} :=
  transact_complete_of notSystem C laws hashes crypto runtime pdas sameRent signerPlain
    initialized reachable accounts notL1 notA0

/-! ### 2b. Completeness over runs: every spec run is a code run -/

/-- **Every spec run is a code run, except for spec transactions of findings L1 and A0.** For
    every spec run `specRun` from `initWorld params` of this deployment (`SpecRun C params`, with
    the syscalls' groups and pairing and the program's key), one of two cases holds:
    - **A code run:** some code run from genesis, mapped, is `specRun`. It is built as
      `initialize`, then for each spec transaction the changes before it (outside actions,
      admin instructions) and its `transact` instruction. The code run is `preInit`, then its
      `initialize` instruction `init`, then `run`, and
      1. before `init`, only outside actions happened;
      2. `init` starts `specRun` as the spec says (`InitializeStarts`);
      3. `run`, cut at its `transact` instructions (`splitAtTransacts`), is `specRun`:
         (i) its spec transactions, and its worlds and changes between spec transactions up to
         the last spec transaction (a spec run has no rule past it), are `specRun`'s; (ii) every
         `transact` instruction satisfies the spec's `transact`, as `specRun.step` requires;
         (iii) every other step is allowed on its own, as `specRun.allowed` requires of the
         changes between spec transactions.
    - **A break:** an address collision within one of `specRun`'s spec transactions (across
      them, the spec already rejects a nullifier account at an existing address).
    The code run's signers are plain, and only the program creates accounts at its addresses, so
    2a's `SignerIsPlain` and `PdasOnlyByProgram` are not needed. Excluded, as it fails there
    (`Findings.lean`):
    - **L1:** a zero external amount (an internal transfer);
    - **A0:** `proof_a` is the 64 zero bytes. -/
theorem run_complete_except_L1_A0
    {params : Spec.InitParams}                             -- [input] the spec's start (`initWorld params`)
    (crypto : CryptoSucceeds d.crypto C)                   -- [assumption] the hash and syscalls return values
    (runtime : RuntimeFacts rent)                          -- [assumption] 64-bit `usize`, positive rent
    (specRun : SpecRun C params)                           -- a spec run...
    (deployment : params.deploymentData = toDeploymentData d rent)
                                                           -- [premise] ...of this deployment, mapped
    (notL1 : ∀ tx ∈ specRun.txs, tx.extAmt ≠ 0)            -- [finding L1] excluded
    (notA0 : ∀ tx ∈ specRun.txs,
      tx.π.A ≠ List.replicate 64 0) :                      -- [finding A0] excluded
    withSyscallSpec C in
    -- Either some code run from genesis, mapped, is the spec run: for some genesis `s₀`, steps
    -- `steps` and final chain state `sₙ`,
    (∃ (s₀ : CodeModel.State) (steps : List RunStep) (sₙ : CodeModel.State)
       (preInit : List RunStep) (init : RunStep) (run : List RunStep),
       -- `steps` is a code run from genesis `s₀` to `sₙ`, and is `preInit`, `init`, `run`, in
       -- this order;
       CodeModel.Genesis d.programId s₀ ∧ CodeRun d s₀ steps sₙ
       ∧ steps = preInit ++ init :: run
       -- (1) before `initialize`, only outside actions happened;
       ∧ (∀ step ∈ preInit, step.event = .env)
       -- (2) `initialize` starts the spec run as the spec says;
       ∧ InitializeStarts d rent init params
       -- (3) the rest of the code run is the spec run. `split` is `run`, cut into one segment
       --     per `transact` instruction (`splitAtTransacts_correct`):
       ∧ let split := splitAtTransacts run
         -- (i) its spec transactions `txs` are the spec run's, and so are its worlds `ws` and
         --     changes between spec transactions `updatedValues`, up to the last spec
         --     transaction;
         split.specTxs? = some specRun.txs
         ∧ (∀ j ≤ specRun.txs.length, split.specWorlds? d rent params j = some (specRun.ws j))
         ∧ (∀ j < specRun.txs.length,
             split.specUpdatedValues? d rent params j = some (specRun.updatedValues j))
         -- (ii) the spec run's `step`: every `transact` instruction satisfies the spec's
         --      `transact`;
         ∧ (∀ t ∈ split.transacts, TransactHolds d rent t.tx t.before t.after)
         -- (iii) the spec run's `allowed`: every other step is allowed.
         ∧ (∀ step ∈ split.others, step.AllowedBetweenTransacts d rent))
    -- or an address collision occurred.
    ∨ AddressCollision d {proof | ∃ tx ∈ specRun.txs, fromSpecProof? tx = some proof} :=
  or_collision
    (run_complete_of notSystem C laws hashes crypto runtime specRun deployment notL1 notA0)

end

end Connection
