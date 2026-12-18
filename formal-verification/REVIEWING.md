# How to review the verification

A checklist for reviewing the spec and the connection; it goes once the review is done. What is
proved and what is trusted: `CONNECTIONS.md`. How the project works (with diagrams):
`REPORT_NOTES.md`, "Method".

You review **statements**, not proofs: Lean checks the proofs. Check that each statement says what
its docstring says, and that nothing important is assumed away. Do not read `lean/Spec/Proofs.lean`
or `lean/Connection/Proofs/`.

## Review path

1. **Spec goals**: `lean/Spec/Statements.lean`, the security goals G1–G5 and the trusted
   assumptions T0–T3. Everything after shows the code meets these goals.
2. **Connection theorems**: `lean/Connection/ConnectionTheorems.lean`, top to bottom. Look up each
   map (`Mapping.lean`), definition (`ConnectionVocabulary.lean`), hypothesis (`Hypotheses.lean`,
   `CodeModelAssumptions.lean`) and break (`AddressCollision.lean`) where a statement first uses
   it; the theorems are only as meaningful as these.
3. **The spec's goals stated of the code**: `CodeModelStatements.lean`.
4. **Non-vacuity**: `NonVacuityStatements.lean`, looking up each claim it makes of the examples
   in `NonVacuityVocabulary.lean`.
5. **Findings**: `Findings.lean`, the differences found (L1, A0).
6. **What the theorems trust in the Code Model** (below), then **build** (below).

## Checking each hypothesis, by label

Labels are defined in `Statements.lean` ("Where each hypothesis comes from") and
`ConnectionTheorems.lean` ("Reading the theorems"). A condition without a label is suspect.

| Label | Your check |
|---|---|
| `[premise]` | No case that matters falls outside it |
| `[owner]` | An honest owner can always make it true |
| `[limit]` | It is a real limit of the protocol or an admin setting |
| `[assumption Tn]` | As in the spec |
| `[assumption]` | It is true of the real system, for the reason the docstring gives. A false assumption voids every theorem that uses it |
| `[design]` | Solana rejects every excluded case, or the code accepts it (see the definition) |
| `[finding]` | `Findings.lean` proves the theorem fails without it |

A break ("… or an address collision occurs", `AddressCollision`) is an outcome, not a hypothesis:
check it is the only way out. For every field of `Hypotheses.lean` and `CodeModelAssumptions.lean`,
also ask: could it exclude a case an attacker can reach? That would hide a bug.

## What to check, file by file

**`ConnectionTheorems.lean`**
- The code side is the Code Model itself (`step`, `Run`, `Genesis` from `core-model/`), not
  something redefined in `lean/Connection/`.
- Every hypothesis is a premise (the code run, the accepted step) or a labelled assumption; any
  other condition may hide a difference.
- Completeness (`transact_complete_except_L1_A0`) excludes only L1 and A0, as narrowly as the
  counterexamples in `Findings.lean`. Its conclusion is the Code Model's own `step`, its new state
  read through `toWorld?`, compared with the spec's `transactEffects` from the same world as
  soundness (`SpecAllows`).
- `run_sound`, `IsSpecRunOf`: each existential (`preInit`, `init`, `run`, `params`, `specRun`) is
  fixed by the code run.

**`Mapping.lean`**
- The maps match the program: field elements big-endian, addresses little-endian, nullifier
  accounts counted as 0 in balances (`s.lamports`).
- Each partial map (`toF?`, `toTree?`, `toWorld?`, `toInputs?`, `toMappedStepKind?`) returns `none`
  exactly where a code value has no spec counterpart (bytes ≥ p, a root index ≥ 100, no tree or
  config at its address).
- The spec's verifying key is the program's (`programKey`).
- `toMappedStepKind?` maps every kind of event to the right kind of step, with the right spec
  transaction or admin change.
- `splitAtTransacts_correct` says the split (`SplitRun.join`, `SplitRun.others`) is the code run,
  cut at its `transact` instructions. `SplitRun.specTxs?`, `.specWorlds?`, `.specUpdatedValues?`
  map the split into the fields of `Spec.Run` with 1a's maps (`toInputs?`, `toWorld?`).

**`ConnectionVocabulary.lean`**
- `MappedStep.AllowedBetweenTransacts` is the spec's rule for each kind of step between spec
  transactions (`AllowedChange` with exactly the admin change; never `initialize` or a spec
  transaction).
- `InitializeStarts` (with `StartsFrom`) fixes every data field of `Spec.InitParams` that
  `initWorld` reads.
- `HoldsMapped`, `TransactHolds`, `RunStep.AllowedBetweenTransacts` each fail when a map fails.
- `TransactSound`, `TransactComplete` are 1a's and 2a's claims, word for word.

**`Hypotheses.lean`, `CodeModelAssumptions.lean`**
- `SignerIsPlain` also excludes a non-plain signer that pays nothing (a withdrawal whose nullifier
  addresses already hold the rent); the code accepts those, so nothing is hidden.

**`AddressCollision.lean`**
- `fixedSeeds` and `transactSeeds` list every program-derived address the code uses, with the
  program's seeds.

**`CodeModelStatements.lean`**
- Each `…_code` goal concludes the spec's own property, applied unchanged (e.g.
  `Spec.Goals.NoDoubleSpend …`), not a property rewritten for the code, which could be weaker. Its
  hypotheses are those of the connection theorem it follows from (`CONNECTIONS.md`, "Theorems").

**`NonVacuityStatements.lean`**
- The table in the header covers every connection theorem, every `…_code` goal and every spec
  goal: claimed directly, or covered through a `…_code` goal.
- The `example` after each statement applies every theorem its row names, including the
  hypotheses inside a goal's conclusion, on the theorem's own spec run.
- Each statement claims that none of its theorems' break cases holds on the example, so the
  example reaches the honest case.
- Each case in the example code run's table is a field of `EveryKindOfStep` or `ExampleCases`
  (`NonVacuityVocabulary.lean`).
- The header says what the file does not show: the examples reach the branches listed, not
  every branch of the hypotheses.
- Every claim about an example in a docstring or the table is in the statement itself.

**`Findings.lean`**
- In each counterexample, the spec allows the transaction and the code rejects it.

**What the theorems trust in the Code Model**
- `EnvStep` (`core-model/PrivacyCash/Model/Execution.lean`): nothing outside the program changes
  the owner or data of its accounts. Double-spend protection rests on it.
- The syscall contracts and the hand-written Solana and Anchor model (`core-model/README.md`,
  "Assumptions").

## Build

```bash
cd formal-verification
nix develop path:. -c bash -c "cd lean && lake build"
```

The build must succeed with no `sorry` warning from `Connection/`. To see what a theorem relies on,
add `#print axioms Connection.run_sound` to a scratch file and run it with `lake env lean`. Only
`propext`, `Classical.choice` and `Quot.sound` are acceptable.

Report a problem in a statement, a hypothesis that seems false, or a missing finding with the
theorem or field name.
