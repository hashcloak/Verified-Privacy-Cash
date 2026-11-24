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

`toWorld` maps a chain state to a spec world (it forgets what the spec does not model, e.g.
rent). The code's `step` on a `transact` instruction and the spec's `transact` must then agree:

    chain state s ── step (transact instruction) ──▶ s'
         │                                           │
      toWorld                                     toWorld
         ▼                                           ▼
    spec world  w ──────────── spec's transact ────▶ w'

- **Soundness (code ⟹ spec):** whenever `step` accepts a `transact` instruction, the spec's
  `transact` holds between `toWorld s` and `toWorld s'` (all preconditions, exact effects).
  `transact_sound`. Over runs, every code run is checked step by step (1a at every `transact`
  instruction, the spec's rule for every other step) and, mapped field by field into a
  `Spec.Run`, is a spec run: `run_sound`.
- **Completeness (spec ⟹ code):** whenever the spec allows a spec transaction, `step` accepts
  its `transact` instruction and ends in a chain state that maps to the spec's `w'`.
  `transact_complete_except_L1_A0`; over runs, every spec run is the image of a code run under
  the same map, with 2a at every `transact` instruction: `run_complete_except_L1_A0`.

**How this finds errors.** Each direction catches one kind of bug. Soundness fails if the code
accepts what the spec forbids (a missing check: double spends, stolen funds). Completeness
fails if the code rejects what the spec allows (an extra check: stuck funds, blocked users).
Where the code and the spec differ, the theorem that should hold fails, and `Findings.lean`
proves so with a counterexample.

**Why two sets of theorems.** The directions need different hypotheses: completeness needs more
(e.g. the right accounts listed, the crypto returning values) and excludes findings L1 and A0.
One theorem would carry both sets, and soundness would then hold only under completeness's
hypotheses and exclusions. Kept apart, soundness holds for every `transact` instruction the code
accepts.

### Reading the theorems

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

§1a for one `transact` instruction; §1b for code runs, with §1a at each of their `transact`
instructions. -/

/-! ### 1a. Soundness of the `transact` instruction: what the code accepts, the spec allows -/

/-- **Every `transact` instruction the code accepts satisfies the spec's `transact`.** If a code
    run from genesis reaches `oldState` and `step` then accepts a `transact` instruction, with new
    chain state `newState`, the spec's `transact` holds for the mapped spec transaction
    (`toInputs`) between `toWorld oldState` and `toWorld newState`: every precondition, the proof
    check included, and exactly the spec's effects. Or an address collision occurs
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
                                                           --   `toWorld oldState` to `toWorld newState`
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

omit notSystem laws hashes [Spec.PoseidonHashes] [Spec.Sha] in
/-- **The split is the code run, cut at its `transact` instructions.** Joined, the pieces of
    `splitAtTransacts run` are `run`, in order, and no other step (`SplitRun.others`) is a
    `transact` instruction. With `splitAtTransacts_unique`, this pins the split down: the
    per-piece claims of `run_sound` and `run_complete_except_L1_A0` cover every step exactly
    once, and a reviewer need not read `splitAtTransacts`. -/
theorem splitAtTransacts_correct
    (run : List RunStep) :                                 -- [input] steps of a code run
    (splitAtTransacts run).join = run                      -- joined, the pieces are `run`, in order;
    ∧ ∀ step ∈ (splitAtTransacts run).others,
        step.asTransact? = none :=                         -- every `transact` instruction ends a segment
  splitAtTransacts_correct_of run

omit notSystem laws hashes [Spec.PoseidonHashes] [Spec.Sha] in
/-- **The split is unique.** Every split of `run` with both properties of
    `splitAtTransacts_correct` is `splitAtTransacts run`. -/
theorem splitAtTransacts_unique
    (run : List RunStep)                                   -- [input] steps of a code run
    (split : SplitRun)                                     -- [input] a split of them
    (join : split.join = run)                              -- joined, its pieces are `run`, in order,
    (othersNotTransact : ∀ step ∈ split.others,
      step.asTransact? = none) :                           --   and every `transact` ends a segment:
    split = splitAtTransacts run :=                        -- it is `splitAtTransacts run`
  splitAtTransacts_unique_of run split join othersNotTransact

/-- **Every code run, mapped, is a spec run.** For a code run from genesis, one of three cases
    holds:
    - **Not initialized:** only outside actions, and the program holds no accounts.
    - **A spec run:** the code run is `preInit`, then its `initialize` instruction `init`, then
      `run`, and
      - only outside actions come before `init`, which starts a spec run from `initWorld params`
        with `params` taken from the code (`InitializeStarts`);
      - `run`, cut at its `transact` instructions and mapped field by field, is that spec run, so
        every goal the spec proves of its runs holds of it, up to its last `transact`
        instruction;
      - every `transact` instruction satisfies the spec's `transact` from the world right before
        it to the world right after it: 1a's claim, whose hypotheses hold there by
        `everyTxAssumptions`, `sameRent` and the code run;
      - every other step (`SplitRun.others`) is allowed on its own (`MappedStep.Allowed`), so
        there is no second `initialize`.
      The last part checks what the spec run cannot: each step on its own (the spec run sees
      only each gap's resulting balances and config), and the steps after the last `transact`
      instruction. The `transact` part follows from the rest, but is stated so it is proved.
    - **A break:** an address collision among the code run's proofs. The steps before the
      colliding proof's `transact` instruction are still covered: apply `run_sound` to them. -/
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
    NotInitialized d steps sₙ                              -- not initialized
    ∨ (∃ (preInit : List RunStep) (init : RunStep)         -- or, split at `initialize`,
         (run : List RunStep) (params : Spec.InitParams)   --   some start parameters
         (specRun : SpecRun C params),                     --   and a spec run from them:
         steps = preInit ++ init :: run                    --   the code run is exactly `preInit`,
                                                           --     `init`, `run`, in this order;
         ∧ (∀ step ∈ preInit, step.event = .env)           --   only outside actions before `init`,
         ∧ InitializeStarts d rent init params             --   which starts the spec run;
         ∧ let split := splitAtTransacts run               --   `run`, cut at its `transact` instructions,
           specRun.txs = split.specTxs                     --   mapped, is the spec run,
           ∧ specRun.ws = split.specWorlds d rent params
           ∧ specRun.updatedValues = split.specUpdatedValues d rent params
           ∧ (∀ t ∈ split.transacts,                       --   each `transact` instruction satisfies
                Spec.transact (toInputs t.tx)              --     the spec's `transact` from the world
                  (toWorld d rent t.before)                --     right before it to the world right
                  (toWorld d rent t.after))                --     after it (1a's claim),
           ∧ (∀ step ∈ split.others,                       --   and every other step
                (toMappedStep d rent step).Allowed))       --     is allowed
    ∨ AddressCollision d (proofsIn steps) :=               -- or a break: an address collision
  run_sound_of notSystem C laws hashes everyTxAssumptions sameRent genesis codeRun

/-! ## The completeness theorems -/

/-! ### 2a. Completeness of the `transact` instruction: what the spec allows, the code does

If the spec allows a spec transaction, `step` accepts its `transact` instruction and its new chain
state maps to the spec's `transactEffects`: the code blocks nothing the spec allows. `step` is
the whole on-chain step (Anchor's checks and `init`s, the handler, the runtime's lamport check).
It fails exactly for findings L1 and A0 (`Findings.lean`). -/

/-- **Every spec transaction the spec allows, the code accepts as a `transact` instruction, with
    the spec's result, except in the cases of findings L1 and A0.** If a code run from genesis has
    initialized the program and reached `oldState`, and the spec allows the spec transaction in
    `toWorld oldState` (`SpecAllows`), then `step` accepts the `transact` instruction, and its new
    chain state `newState` maps to the spec's world after the spec transaction
    (`toWorld newState = Spec.transactEffects …`). Or an address collision occurs
    (`AddressCollision`). Excluded, as it fails there:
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
    SpecAllows C rent oldState tx →
      withSyscallSpec C in
      TransactComplete d rent tx sysvarRent oldState       -- 2a's claim: `step` accepts, and ends in the
                                                           --   spec's world (`ConnectionVocabulary.lean`)
      ∨ AddressCollision d {tx.args.proof} :=              -- or a break: an address collision
  transact_complete_of notSystem C laws hashes crypto runtime pdas sameRent signerPlain
    initialized reachable accounts notL1 notA0

/-! ### 2b. Completeness over runs: every spec run is a code run

A spec run is rebuilt as a code run: `initialize`, then for each spec transaction the changes
before it (outside actions, admin instructions) and its `transact` instruction (2a). The code
run's signers are plain and only the program creates accounts at its addresses, so
`SignerIsPlain` and `PdasOnlyByProgram` are not needed. `SpecRun C params`: a spec run from
`initWorld params`, with the syscalls' groups and pairing and the program's key. -/

/-- **Every spec run is a code run, except for spec transactions of findings L1 and A0.** For
    every spec run `specRun` of this deployment, one of two cases holds:
    - **A code run:** some code run from genesis is `preInit`, then its `initialize`
      instruction `init`, then `run`, and
      - only outside actions come before `init`, which starts the spec run
        (`InitializeStarts`);
      - `run`, cut and mapped as in §1b, is `specRun` up to its last spec transaction (a spec
        run has no rule past it);
      - at every `transact` instruction, the spec allows it in the world right before it and
        the world right after it is the spec's (`transactEffects`): 2a's premise and claim.
        Unlike in §1b, this does not follow from the rest, which fixes only the balances and
        config before each spec transaction.
    - **A break:** an address collision within one of `specRun`'s spec transactions (across
      them, the spec already rejects a nullifier account at an existing address).
    Excluded, as it fails there (`Findings.lean`):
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
    (∃ (s₀ : CodeModel.State) (steps : List RunStep)       -- some code run
       (sₙ : CodeModel.State) (preInit : List RunStep) (init : RunStep) (run : List RunStep),
       CodeModel.Genesis d.programId s₀ ∧ CodeRun d s₀ steps sₙ --   from genesis,
       ∧ steps = preInit ++ init :: run                    --   exactly `preInit`, `init`, `run`, in this order;
       ∧ (∀ step ∈ preInit, step.event = .env)             --   only outside actions before `init`,
       ∧ InitializeStarts d rent init params               --   which starts the spec run;
       ∧ let split := splitAtTransacts run                 --   `run`, cut at its `transact` instructions,
         specRun.txs = split.specTxs                       --   mapped, is `specRun`,
         ∧ (∀ j ≤ specRun.txs.length, specRun.ws j = split.specWorlds d rent params j)
         ∧ (∀ j < specRun.txs.length,
             specRun.updatedValues j = split.specUpdatedValues d rent params j)
         ∧ (∀ t ∈ split.transacts,                         --   and at each `transact` instruction:
              SpecAllows C rent t.before t.tx              --     2a's premise,
              ∧ toWorld d rent t.after                     --     and 2a's claim: the world right after
                  = Spec.transactEffects (toInputs t.tx)   --     it is the spec's world after it
                      (toWorld d rent t.before)))
    ∨ AddressCollision d (fromSpecProof '' {tx | tx ∈ specRun.txs}) :=
                                                           -- or a break: an address collision
  or_collision
    (run_complete_of notSystem C laws hashes crypto runtime specRun deployment notL1 notA0)

end

end Connection
