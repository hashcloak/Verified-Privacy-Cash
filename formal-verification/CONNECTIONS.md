# Connection: where it stands

`lean/Connection/` proves that the Code Model (`core-model/`) behaves as the spec
(`lean/Spec/`) says. This page answers three questions: what is proved, what you must trust for
it to mean something, and what differences were found. How to review: `REVIEWING.md`.

## What is proved

- **The code accepts nothing the spec forbids.** Every `transact` instruction the code accepts
  satisfies the spec's `transact`: every precondition, exactly the spec's effects. Every code
  run from genesis (`transact` instructions, admin instructions, outside actions such as
  donations) is a spec run.
  No difference found.
- **The code accepts everything the spec allows, except L1 and A0.** Whatever spec transaction
  the spec allows, the code's `step` accepts its `transact` instruction, Anchor's account checks
  included. Every spec run is
  the spec run of some code run. The two exceptions are findings (below).
- **So the spec's security goals hold of the code:** G1 (balance), G2a (non-malleability), G4
  (payouts), G5 (admin control); G3a and G3b (liveness) except L1 and A0. G2b has no code
  version: it is about circuit witnesses only.

Every result ends in "… or an address collision occurs" (a SHA-256 collision between two
derived addresses), as the spec's results end in a hash break. Collisions are not assumed away.

Not covered: Solana rejections that the Code Model leaves out (writable flags, rent exemption,
compute and size limits; `core-model/README.md`), so "accepted" means accepted by the Code Model's
`step`. For G3: a transfer or admin change after the spec run's last spec transaction.

## What you must trust

The spec's own assumptions T0–T3 (`Spec/Statements.lean`), the Code Model's
(`core-model/README.md`), and these. **S** = soundness needs it, **C** = only completeness and
G3 need it.

| Assumption | Says | Why it holds | |
|---|---|---|---|
| `ProgramNotSystem` | the program is not the System Program | nothing can be deployed at that address | S |
| `HashesAgree` | the spec's `H2` and `sha256` are the program's Poseidon (on field elements, `toF?`) and SHA-256 | the spec leaves them abstract; this picks the real ones | S |
| `SameRent` | the Solana transaction sees the rent the spec uses | the spec has one rent constant (by design) | S |
| syscall contracts, `PairingLaws` | what the `alt_bn128` syscalls return means; `e(−a, b) = e(a, b)⁻¹` | the Code Model's contracts; bilinearity | S |
| `TransactAssumptions.pdasDoNotSign` | no derived address signs a Solana transaction | a derived address has no private key | S |
| `TransactAssumptions.distinctNullifiers` | an accepted proof's two input nullifiers differ | only the circuit checks this; the program does not | S |
| `CryptoSucceeds` | Poseidon and the syscalls return a value on valid input; the key's G2 points decode | `light-poseidon` and Solana's syscalls fail only on invalid input | C |
| `RentIsPositive` | rent is positive | Solana charges for account metadata | S |
| `RuntimeFacts` | `usize` is 64 bits; `RentIsPositive` | the program runs on 64-bit SBF | C |
| `PdasOnlyByProgram` | only the program creates accounts at its derived addresses | creating one needs the address's signature | C |
| `SignerIsPlain` (by design) | the signer is a system account with no data | the spec does not model owners; on Solana only such an account pays | C |

Double-spend protection also rests on the Code Model's `EnvStep`: no outside action changes a
program account's owner or data.

No assumption bounds the sender's data (`TransactTx`: signers, accounts, proof, amounts, outputs):
soundness assumes only `TransactAssumptions` about it (`REPORT_NOTES.md`).

## Theorems

Labels say why a hypothesis is fair to assume; they are defined in `ConnectionTheorems.lean`
("Reading the theorems").
**asm** is `[assumption]` (the table above). Every theorem also takes `ProgramNotSystem`,
`HashesAgree`, the syscall contracts and `PairingLaws` (asm); the table lists only what it adds.
The maps into the spec are partial (`toWorld?`, `toInputs?`, …: `none` where a code value has no
spec counterpart); every claim includes that the maps it uses succeed.

| Theorem | Says | Adds | Non-vacuity |
|---|---|---|---|
| `transact_sound` | if `step` accepts a `transact` instruction, it and both states map, and the spec's `transact` holds (`TransactHolds`) | code run (premise); `RentIsPositive`, `TransactAssumptions`, `SameRent` (asm) | `transact_sound_nonvacuous` |
| `run_sound` | the code run after `initialize`, mapped, is a spec run started by `initialize` (`InitializeStarts`), with 1a's claim at every `transact` instruction and every other step allowed; or the program is not initialized | code run (premise); `TransactAssumptionsInRun` (`TransactAssumptions` per `transact` instruction), `SameRentInRun` (asm) | `connection_nonvacuous`, `donation_nonvacuous`, `admin_change_nonvacuous` |
| `transact_complete_except_L1_A0` | what the spec allows, `step` accepts, ending in the spec's `transactEffects` | code run, program initialized, `AccountsListed` (premise); `CryptoSucceeds`, `RuntimeFacts`, `PdasOnlyByProgram`, `SameRent` (asm); `SignerIsPlain` (design); not L1, A0 (finding) | `transact_complete_nonvacuous` |
| `run_complete_except_L1_A0` | every spec run is the mapped run of some code run, checked as in `run_sound` | the deployment's pool (premise); `CryptoSucceeds`, `RuntimeFacts` (asm); no L1, A0 (finding) | `run_complete_nonvacuous` |
| G1a–d, G5a–b `_code` | the goal holds of the code run's spec run (`IsSpecRunOf`) | as `run_sound`; program initialized (premise) | `connection_nonvacuous`, `admin_change_nonvacuous` |
| G2a, G4a–b `_code` | every accepted `transact` instruction and its states map, and the goal holds of them (`MapsToSpec`) | as `transact_sound`; accepted step (premise) | `transact_sound_nonvacuous` |
| `honest_spend_is_accepted_code` (G3a) | the code run maps to a spec run, and if nothing happened after its last `transact`, `step` accepts the honest owner's instruction `tx`, or a hash break or collision | as `run_sound` for the code run; as `transact_complete`, L1 and A0 excluded, for `tx`; T1 (asm); `HonestSpend` (owner); `LimitsNotHit` (limit) | `liveness_code_nonvacuous` (not yet over a code run) |
| `config_changes_cannot_lock_withdrawals_code` (G3b) | the code run maps to a spec run, and if nothing happened after its last `transact`, a withdrawal of `spentAmt ≥ 2` exists, half reaches the recipient, and `step` accepts an honest instruction using it | as G3a; no L1 (cannot arise); fewer limits | `liveness_code_nonvacuous` (not yet over a code run) |

The completeness and G3 non-vacuity statements take a 64-bit `usize` (unprovable in Lean). The
examples use fake cryptography; why that hides no hypothesis: `REPORT_NOTES.md`, "Non-vacuity".
The build has no `sorry`; check axioms with `#print axioms` (`REVIEWING.md`).

## Findings

Details and recommendations: `FINDINGS.md`. Lean: `Findings.lean`.

| ID | What | Effect on the results |
|---|---|---|
| L1 | the code rejects `extAmt = 0`, the internal transfer the docs describe | excluded from completeness and G3a; `L1_spec_allows_code_rejects` |
| A0 | `proof_a` and `proof_c` are decoded with different encodings: the code rejects a `proof_a` of 64 zero bytes (arkworks), which the syscalls read as the identity. No practical impact: such proofs exist but cannot be produced | excluded from completeness, G3a, G3b; `A0_spec_allows_code_rejects` |

Where the docs are silent, the spec adds rules marked ADDED MANUALLY; `REPORT_NOTES.md`
("Additions to the documentation") lists them as documentation the authors should add.
