# Notes for the report

Points the final report for the client and external reviewers must cover. Collected while
working; not the report itself.

## Method

**Three parts.** The spec (`lean/Spec/`) models the protocol by hand, from the documentation and
the papers, not from the code. The Code Model (`core-model/`) is the program's Rust, extracted into
Lean by Charon and Aeneas, inside a hand-written model of Solana and Anchor. The connection
(`lean/Connection/`) proves that the two agree. Because the spec is written apart from the code, a
difference between them shows up as a failed proof instead of being copied into the spec.

```mermaid
flowchart TB
  spec["<b>Spec</b><br/>What the protocol should do<br/><i>written by hand from the docs</i><br/>lean/Spec/"]
  code["<b>Code Model</b><br/>What the program actually does<br/><i>Rust extracted into Lean, plus a model of Solana</i><br/>core-model/"]
  conn["<b>Connection</b><br/>proves the square below<br/>lean/Connection/"]
  spec --> conn
  code --> conn
  classDef specStyle fill:#e8f0fe,stroke:#4a6fdc,color:#1e3a8a
  classDef codeStyle fill:#e6f4ea,stroke:#34a853,color:#14532d
  classDef connStyle fill:#f3e8fd,stroke:#9334e6,color:#581c87
  class spec specStyle
  class code codeStyle
  class conn connStyle
```

**Commuting squares.** The connection maps a chain state to a spec world (`toWorld?`) and a
`transact` instruction as sent (`TransactTx`) to the spec's transaction inputs (`toInputs?`), and
compares the code's `step` with the spec's `transact`:

$$
\begin{array}{cccl}
{\color{#0969da} s} & {\color{#0969da} \xrightarrow{\quad \mathrm{step}(\mathit{tx}) \quad}} & {\color{#0969da} s'} & \qquad {\color{#0969da} \textsf{(Code Model)}} \\[6pt]
\Big\downarrow{\scriptstyle \mathrm{toWorld?}} & & \Big\downarrow{\scriptstyle \mathrm{toWorld?}} & \\[6pt]
{\color{#1a7f37} \mathrm{toWorld?}(s)} & {\color{#1a7f37} \xrightarrow{\quad \mathrm{transact}(\mathrm{toInputs?}(\mathit{tx})) \quad}} & {\color{#1a7f37} \mathrm{toWorld?}(s')} & \qquad {\color{#1a7f37} \textsf{(Lean spec)}}
\end{array}
$$

Soundness says that whenever the code takes the top arrow, the spec allows the bottom one: every
precondition holds and the effects are exactly the spec's (`transact_sound`). Completeness says
that whenever the spec allows the bottom arrow, the code takes the top one and ends in a state
that maps to the spec's result (`transact_complete_except_L1_A0`). Both are also proved for whole
runs (`run_sound`, `run_complete_except_L1_A0`): a code run from genesis, mapped step by step, is
a spec run, and every spec run arises this way.

$$
\begin{array}{cccccccccl}
{\color{#0969da} \mathrm{genesis}} & {\color{#0969da} \xrightarrow{\ \mathrm{initialize}\ }} & {\color{#0969da} s_0} & {\color{#0969da} \xrightarrow{\ e_1\ }} & {\color{#0969da} s_1} & {\color{#0969da} \xrightarrow{\ e_2\ }} & {\color{#0969da} \cdots} & {\color{#0969da} \xrightarrow{\ e_n\ }} & {\color{#0969da} s_n} & \qquad {\color{#0969da} \textsf{(Code Model)}} \\[6pt]
& & \Big\downarrow{\scriptstyle \mathrm{toWorld?}} & & \Big\downarrow{\scriptstyle \mathrm{toWorld?}} & & & & \Big\downarrow{\scriptstyle \mathrm{toWorld?}} & \\[6pt]
& & {\color{#1a7f37} \mathrm{initWorld}} & {\color{#1a7f37} \xrightarrow{\ \mathrm{spec}\ }} & {\color{#1a7f37} \mathrm{toWorld?}(s_1)} & {\color{#1a7f37} \xrightarrow{\ \mathrm{spec}\ }} & {\color{#1a7f37} \cdots} & {\color{#1a7f37} \xrightarrow{\ \mathrm{spec}\ }} & {\color{#1a7f37} \mathrm{toWorld?}(s_n)} & \qquad {\color{#1a7f37} \textsf{(Lean spec)}}
\end{array}
$$

Each $e_i$ is a program instruction or an outside action (e.g. a donation). Each bottom arrow is a
spec `transact` or a change the spec allows between spec transactions.

**A difference makes a theorem fail.** Each connection theorem states exactly what the spec says.
Where the code differs, the theorem is false, and Lean proves its negation with a concrete
counterexample (`Findings.lean`). No theorem gets an extra condition to make it provable;
completeness names its two exceptions (L1, A0) as hypotheses that point at these counterexamples.
A0 was found this way: completeness of the handler got stuck at the verifier's negation step, and
Lean then proved the statement false. Two choices made it visible: proving completeness (soundness
cannot see the code rejecting too much) and a spec that models the proof's bytes (so the two
decoders became comparable).

**Every hypothesis has a kind.** Each hypothesis is labelled with why it is fair to assume: the
situation the theorem is about (`[premise]`), something the honest owner ensures (`[owner]`), a
legitimate limit (`[limit]`), a trusted assumption (`[assumption]`, `[assumption Tn]`), a Solana
detail the spec does not model (`[design]`), or a reported finding (`[finding]`). A condition
without a label would be suspect, since it could hide a difference. The assumptions are named and
documented in `Hypotheses.lean` (linking the code to the spec) and `CodeModelAssumptions.lean`
(about the code alone); every theorem is only as good as they are.

**Breaks are outcomes, not assumptions.** Collision resistance is never assumed. A theorem that a
hash collision could defeat ends in "… or a break occurs", naming the colliding inputs (see "Hash
breaks" below).

**Reviewers check statements, not proofs.** Lean checks the proofs. What a reviewer must
understand (the goals, the connection theorems with their hypotheses and maps, the findings,
non-vacuity) is kept in a few review files; helper lemmas live in `Proofs/` and need no review.
The build has no `sorry`, and the theorems use only Lean's standard axioms (`propext`,
`Classical.choice`, `Quot.sound`).

**Non-vacuity.** A theorem "if H then C" is true, but says nothing, if H can never hold, or holds
only in a trivial case such as a run in which nothing happens. Lean warns about neither. So
`Connection/NonVacuityStatements.lean` gives, for every connection theorem and every spec goal
stated of the code, an example in which all its hypotheses hold together, on a run in which
things happen. The spec's own goals need no separate examples: those of the code goals contain
spec runs that meet the spec goals' hypotheses. The file's header explains why this set is enough.

- *What the examples contain.* Together they contain every kind of step a run has: a deposit, a
  withdrawal that spends the deposit's note, an outside payment into the pool
  (`donation_nonvacuous`), and both kinds of admin change, the fee settings and the deposit limit
  (`admin_change_nonvacuous`; the fee-settings change sets the withdrawal rate to its current
  value, because the example's deposit was built for the default rates). Each example's `transact` instructions are accepted by the code and
  map to spec transactions, so soundness's premise "the code accepts" is met, not only assumed.
- *What they show.* The hypotheses, as written in Lean, do not contradict each other, and the
  theorems apply to runs with real activity.
- *What they do not show.* That the assumptions are true of the real system: that rests on each
  assumption's justification, in its docstring, and on the Code Model's conformance checks against
  the deployed program. Nor do they check the conclusions: a conclusion that always holds is
  caught by reviewing the statements, and the counterexamples in `Findings.lean` show that the
  completeness theorems can fail.
- *Fake cryptography.* The examples use deliberately fake cryptography (constant or linear hashes,
  a trivial pairing), so an example might meet a hypothesis only because of it. We checked every
  such place (below): none hides a hypothesis that the real system could not meet.
- *One example choice is enough.* The examples use one choice of amounts, fees and settings. More
  are not needed: G3a and G3b already state that an honest transaction is accepted for every
  choice, and the examples show that their owner-side hypotheses can be met.

The counterexamples in `Findings.lean` need no such argument: they assume only a 64-bit `usize`.

**Where the examples rely on fake cryptography.** An example could meet a hypothesis only because
its cryptography is fake, while the real system never could. We checked each place where the
examples' cryptography is fake (audit of 2026-12-09); each is either proved to hold for every hash
function, guaranteed by a trusted assumption, or covered elsewhere:

| What is fake | Hypotheses it makes easy | Why they also hold for the real system |
|---|---|---|
| `H2` constant (every Merkle path valid, every root 1) | the circuit's openings (`correctOpenings`), `RootIsPast`, a known root (`rootKnown`) | proved for every hash function: `merkle_paths_exist` (the real path is valid against the root, which is in the history); a root `0` needs an `H2` preimage of `0` (T2, a break in G3a) |
| pairing always 1 (every proof verifies) | `validZKP`, `proofValid` | T1 (completeness): an honest prover's proof verifies |
| `sha256` constant | the external data hash (`externalDataBound`) | the sender computes the hash from the external data, whatever `sha256` is |
| `H1`, `H3`, `H4` linear | distinct nullifiers, fresh nullifiers, distinct notes | honest values differ unless the hash collides (T2; the theorems' breaks) |
| toy address derivation | distinct nullifier addresses, `AccountsListed` | distinct unless an address collision (`AddressCollision`, `NullifierAddressCollision`) |
| toy zero hashes (code) | `HashesAgree.zeroBytes` | the program's zero bytes are Poseidon's empty-subtree roots (the fork's `zero_bytes_are_empty_subtree_roots` test) |
| groups `Unit` (code) | `PairingLaws`, `KeyG2Decodes` | BN254's pairing is bilinear; the key's points come from the trusted setup |

## How to interpret the results

What the results say and where they stop, grouped by the result they qualify.

### Soundness: what the code is checked against

**Soundness over runs.** `run_sound` cuts a code run at its `transact` instructions and maps it
field by field into a `Spec.Run` (`SplitRun.specTxs?`, `.specWorlds?`, `.specUpdatedValues?`): the
start parameters come from its `initialize` instruction, the spec transactions are its `transact`
instructions with the worlds around each, and the admin changes are its admin instructions with
the signers of their Solana transactions, in order. It states 1a's claim at every `transact`
instruction and checks every other step on its own (`SplitRun.others`), so every intermediate
world is checked. So the spec's invariants (no double spending, every note backed, only the owner
spends, only the authorities change the config) hold of the code run itself: G5a, for instance,
says each of the code run's own admin instructions was signed by the initializer, and a missing
signer check would make it false. Between spec transactions the spec allows what Solana allows:
SOL sent to any account (the program's accounts only gain), other accounts spent from, and admin
changes signed by the right authority.

**The theorems start right after `initialize`.** `initialize` is checked for its authorization,
the config it sets and the state it creates, but not for how it changes balances: the spec's start
(`initWorld`) is the world right after it, so who pays the rent of the accounts it creates is not
compared. Only the admin can initialize, once, so no user funds are at risk.

**The sender's data is unrestricted.** The theorems put almost no restriction on what a sender,
possibly an attacker, sends in a `transact` instruction (`TransactTx`): the signers, the accounts,
the proof's bytes and its seven public inputs, the amounts, the fee and the encrypted outputs.
Soundness assumes only that no program-derived address signs (a Solana fact) and that the proof's
two input nullifiers differ (only the circuit checks this; `TransactAssumptions`). Nothing bounds
the values: public inputs `≥ p`, out-of-range amounts and malformed outputs are all covered. The
spec receives the raw bytes (`pubInputBytes`, `π`, the encrypted outputs), not only their field
values, and rejects non-canonical ones (`canonicalInputs`, `amountRange`, `rootBytesKnown`), so
the check against input aliasing is a spec requirement the code is proved to enforce. For every
input, the code either rejects the instruction or does exactly what the spec says; it never
silently reduces a value mod `p`.

**The maps lose nothing they are applied to.** The maps from code values into the spec are partial
(`toF?`, `toTree?`, `toWorld?`, `toInputs?`, …): they return `none` where a code value has no spec
counterpart (bytes ≥ p, a root index ≥ 100, no tree or config at its address), and every claim
includes that they succeed. So no claim reads a value mod p or a default: if the code ever stored a
root ≥ p or accepted a public input ≥ p, soundness would fail. One map runs the other way and keeps
a default: `nullifierAddrOf` (inside `toDeploymentData`) gives address 0 to bytes that are not 32
long, because the spec's `nullifierAddr` is a total function. No code nullifier has such bytes.

**Nullifier accounts are modelled.** The spec records a spent nullifier as its account at a
program-derived address, one per input slot. The signer pays each new account only what its
address is missing to hold the rent, so pre-funded addresses and payments into nullifier accounts
are ordinary balance changes, and `transact_sound` excludes no Solana detail.

### Completeness and liveness (G3)

**Completeness.** Completeness of a `transact` instruction covers the whole `step`: Anchor's
account checks and `init`s, the handler and the runtime's lamport check, ending in the spec's
world. It is proved except at L1 and A0, the only wrong rejections; A0 has no practical impact (no one
can produce such a proof, `FINDINGS.md`).
- *Premises.* It takes the instruction as an honest owner submits it (`AccountsListed`, and by
  design `SignerIsPlain`: Solana rejects payments by a signer that is not a plain system account,
  and the spec does not model owners). The exclusion is slightly wider than needed: a signer that
  pays nothing may be any account, and the code accepts those instructions, so nothing is hidden.
- *Anchor's checks are proved to pass.* The program's accounts are in place (an invariant of the
  code run), and the nullifier addresses meet Anchor's `init` and `SystemAccount` constraints
  because the spec says the nullifiers are unspent. This assumes only the program creates
  accounts at its derived addresses (`PdasOnlyByProgram`); otherwise an address collision occurs.
- *Over runs.* The safety goals cannot see the code rejecting a change the spec allows: if
  `initialize` rejected a valid config, or `update_global_config` always failed, every goal would
  still hold. `run_complete_except_L1_A0` rules this out: every spec run, with its initial config,
  admin changes and outside actions, is the spec run of a code run. It also shows that the Code
  Model's outside actions (`EnvStep`) can make every change the spec allows.
- *A few of those code runs cannot happen on Solana.* The spec keeps only a spec transaction's fee
  payer off the program's accounts; its other signers, and an admin change's signers, may be a
  program account. Those are PDAs and cannot sign. Covering more spec runs only makes completeness
  say more, so the spec has no rule against it.
- *G3 for the code follows* (`honest_spend_is_accepted_code`,
  `config_changes_cannot_lock_withdrawals_code`): an honest `transact` instruction that meets
  completeness's hypotheses is accepted by `step`, or a hash break occurs. Not covered: internal transfers (L1) and a change since the spec run's
  last spec transaction. "Accepted" means by the Code Model, which leaves out some of Solana's
  rejections (`core-model/README.md`).

**Admins and withdrawals.** G3b shows that after any admin changes, a way to withdraw at least 2
lamports exists, and at least half (rounded down) reaches the recipient; the rest is the fee, which
goes to the recipient the owner chooses. An honest `transact` instruction using that way is
accepted, unless another limit of G3a or a hash break blocks it. It needs the limit of 100% on the
withdrawal fee rate. A 1-lamport note can't get out at a 100% rate and a zero fee error margin. A
rate raised after a transaction is built can make its fee too low; the owner then builds another.

### Limits of the method

**Hash breaks: properties on named inputs, not computed data.** As in the spec (T2), a break names
its inputs (e.g. `Sha256Collision a b` for two spec transactions' external data,
`AddressCollision` for the seeds one `transact` instruction uses) or ranges over a finite set of the
run's own data. This follows Zcash's Ironwood verification ("breaks as computed data") in
substance, not in form; the difference is a limit, not an error:
- *Our breaks are propositions, proved classically.* Ironwood's are data, built by computable
  reductions, so Lean checks that the colliding inputs come from the run. Here that rests on an
  argument: the inputs are the attacker's own data in the run, so a violation yields a collision
  after at most a search over a polynomial-size list.
- *No probability layer.* We stop at "or a break on these inputs"; that a break is unlikely is
  prose (T2). Ironwood formalises the bound.

Moving to Ironwood's form would mean redesigning the spec's breaks and every theorem using them.

**Some goals hold almost by definition.** G4a and G4b follow directly from a precondition and the
effects of the spec's `transact`, and G5a and G5b restate `UpdatedValuesBetweenTransacts.Allowed`.
They check that the spec says what we intend; their value for the code comes entirely from the
connection theorems. The other goals (G1a–G1d, G2, G3) take real proof.

### Where the spec goes beyond the documentation

**Spec rules not from the docs.** Where the documentation is silent, the spec adds a rule only if
it needs one, marked ADDED MANUALLY (docs silent) or SOLANA FACT (both listed below). Each is
enforced by the code or by Solana, and the connection proves it. Example: `poolNotRecipient` (the
pool is not the recipient of a withdrawal or of a non-zero fee), needed for G1c and G4, is not
checked by the program. For the payees, the runtime's lamport-conservation check enforces it; for
the signer, it follows from the Solana fact that a program-derived address cannot sign.

## Solana facts in the spec

Solana behaviour the documentation leaves implicit, marked SOLANA FACT in `Spec/Spec.lean`.
Each is how Solana works, not a rule of the program; keep this list in sync with the labels.

- **Only a signature lets an account be debited** (`signerSigned`, `InitParams.initializer_signed`).
  The signer of a `transact` and the initializer of the pool really signed; Anchor's `Signer`
  check enforces both.
- **Rent.** An account must hold a rent-exempt minimum, which grows with its size: the pool's
  (`rentExemptMin`), a nullifier account's (`nullifierRent`), the tree's and the config's
  (`InitParams.treeRent`, `configRent`) differ. `initialize` creates the pool, the tree's and the
  config's accounts holding exactly their minimum (`initWorld`; SOL sent there earlier counts as
  sent before the first transaction); the signer pays each new nullifier account what its address
  is missing to hold the rent (`nullifierTopUp`): anyone can send lamports to an address before
  an account exists there.
- **Nullifier accounts** (`State.nullifierAccounts`, `nullifierAddr`). A spent nullifier is an
  account at a program-derived address, one per input slot; only the program creates such an
  account, and it never closes one, so the accounts stay between transactions.
- **The program's accounts only gain between transactions** (`Allowed.programAccountsGain`).
  Only an account's owner can debit it; the program owns the pool, the nullifier accounts and
  the tree's and config's accounts (`State.IsProgramAccount`, `State.treeAccount`,
  `configAccount`), and debits nothing outside `transact`. Without this, a nullifier
  account could be drained to 0 lamports, which Solana deletes, re-opening its note.
- **Anchor's `init` fails where an account exists** (`nullifierAccountsCreatable`): the two
  new nullifier accounts are none of the program's accounts and not each other.
- **Zero-filled accounts.** A new account's bytes are zero, so the root history slots other
  than the first hold `0` after initialization (`initTree`).
- **Balances are `u64`** (`balancesFit`; every balance between transactions,
  `Allowed.balancesFit`, and at the start, `InitParams.balances_fit`). No real
  transaction is affected: `2^64` lamports exceeds the total SOL supply.
- **Encrypted outputs are shorter than `2^32` bytes** (`encOutsFit`). Borsh writes vector
  lengths as `u32`; the transaction size limit (1232 bytes) keeps them far below anyway.
- **Program-derived addresses can't sign** (`signerNotPoolNotNullifiers`): the signer is none of
  the program's accounts (the pool, the nullifier accounts, the tree's and config's accounts) and not a new nullifier
  account. Likewise the initializer is none of the three accounts `initialize` creates
  (`InitParams.initializer_not_created`).
- **The pool is not paid as a payee** (`poolNotRecipient`). The runtime rejects an instruction
  that doesn't conserve lamports.

## Background to the spec's trusted assumptions (T0–T3, `Spec/Statements.lean`)

- **T0** (circuit = `RelationS`) is checked by hand, not mechanised. Under-constrained circuits
  are the most common ZK bug class.
- **T1** (the Groth16 setup and its extractor):
  - A setup trapdoor has broken a pool before: Zcash Sprout counterfeiting, CVE-2019-7167.
  - There is no soundness axiom: perfect soundness is false for Groth16.
  - Reading G1a, G1d, G2b as "an attacker can't" needs weak simulation extractability: a
    reduction that simulates honest proofs without their keys and extracts only from the
    attacker's. Groth16's extractor is non-black-box, so extracting every adaptively chosen proof
    of a run needs a composition argument, which is assumed.
  - Groth16 has knowledge soundness and weak simulation extractability in idealized group models:
    [Gro16] Groth, "On the Size of Pairing-based Non-interactive Arguments", EUROCRYPT 2016;
    [BKSV21] Baghery, Kohlweiss, Siim, Volkhov, "Another Look at Extraction and Randomization of
    Groth's zk-SNARK", FC 2021.
- **T2** cannot be a Lean axiom (collisions exist mathematically), so the theorems end in "or this
  break occurs". Every break compares inputs of one hash function, so no separation between hash
  functions is assumed. `Sha256Collision` is slightly weaker than a plain collision.
- **T3** models Poseidon (`H1`–`H4`) as a random oracle, a heuristic: Poseidon is also computed
  inside the circuit, where an extractor can't see the queries (precedent: Zcash Orchard's
  Poseidon-based nullifiers). Needed for the "attacker can't" reading of G1a, G1d, G2b.
  `signature` and `nullifier` both use `H3` without domain separation; under this model that is
  fine, since `sk` sits in a different argument position in each and has full entropy.

## Additions to the documentation the authors should make

Not defects: in each case the code makes a reasonable choice that the documentation does not
mention, so users and integrators cannot know it. The documentation should state each rule. Where
the spec needs the rule, it includes it, marked ADDED MANUALLY (docs silent).

| Rule | Where the code enforces it | Why it matters |
|---|---|---|
| The external amount `−2^63` is rejected | `check_public_amount`, `validate_fee` (negating it overflows `i64`) | None in practice: `2^63` lamports exceeds the SOL supply |
| The fee error margin is at most 100% | `update_global_config` (≤ 10000 basis points) | The fee rule computes `10000 − feeErrorMargin`; the docs give only the default (5%) |
| The fee rates are at most 100% | `update_global_config` (≤ 10000 basis points) | A higher rate would lock notes in the pool; the docs give only defaults |
| Initialization always sets the defaults: deposit limit 1000 SOL, deposit fee 0%, withdrawal fee 0.25%, fee error margin 5% | `initialize` takes no settings | The docs call these defaults but don't say `initialize` always uses them |
| The deposit limit is a `u64` | `update_deposit_limit` | None in practice |
| Only the admin key can initialize the pool, and whoever initializes becomes the authority | `initialize` checks a hard-coded key | Localnet and test builds have no admin key, so anyone can initialize: deployments must use a build with the key set |
| Two authorities: the global config's over the fees, the Merkle tree's over the deposit limit; both set to the initializer and never changed | `update_global_config`, `update_deposit_limit` | Who controls what |
| Admins can change only the fee settings and the deposit limit | No other admin instruction exists | What admins can change |
| Each public input is 32 big-endian bytes below the field modulus `p` | The handler rejects larger values | Otherwise `x` and `x + p` encode the same field element, so one nullifier could be sent twice |
| The sender chooses the fee recipient, by design | Only the external data hash and the minimum fee are checked | A sender can pay the fee to themselves. The client confirmed this is intentional (Zigtur, Kriko); Veridise recommends documenting it. The spec leaves it unconstrained, as the code does |
| A SOL-pool transaction names the SOL mint `11111111111111111111111111111112` | The external data hash uses `SOL_ADDRESS` | In the spec: `mintIsSol`, with the mint left to the deployment (`Deployment.solMint`) |
| The pool can't be the recipient of a withdrawal or of a non-zero fee | The runtime's lamport check | |
