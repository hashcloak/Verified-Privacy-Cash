# Code-model cleanup: removed components and remaining removable items

Last updated: 2026-12-18

This file records what has been removed from the code-model area so far, why each
item was removed, and what is still unused and can be removed. It is not referenced
from code or from other documentation.

## 1. Removed in commit `01706e2` ("old code model removed")

### Old `fv_*` code model — `formal-verification/lean/code_model/`

All of it is dead code: it was not in `formal-verification/lean/lakefile.toml`'s
globs (so it was not built), it was written for an earlier copy of the program and
an older Aeneas revision, and the model in use is `core-model/`, extracted from the
fork's current `anchor/crates/zkcash_core`.

| Removed path | Was | Reason for removal | Superseded by |
| --- | --- | --- | --- |
| `code_model/generated/Funs.lean` | Aeneas output for the old `fv_*` analysis | Not built; old program/Aeneas revision | `core-model/PrivacyCash/Extracted/Funs.lean` |
| `code_model/generated/FunsExternal.lean`, `FunsExternal_Template.lean` | external-function forwarders | Not built; old model | `core-model/PrivacyCash/Extracted/FunsExternal.lean`, `FunsExternal_Template.lean` |
| `code_model/generated/Types.lean`, `TypesExternal.lean`, `TypesExternal_Template.lean` | Aeneas types | Not built; old model | `core-model/PrivacyCash/Extracted/Types.lean` |
| `code_model/hand_written/Bn254.lean`, `Curve.lean` | old G1/Bn254 trusted definitions | Not built; carried over into `core-model` | `core-model/PrivacyCash/Model/{Field,Bn254}.lean` |
| `code_model/hand_written/FrShim.lean` | old field shim | Not built; the field is now modelled concretely | `core-model/PrivacyCash/Model/Field.lean` |
| `code_model/hand_written/SyscallContracts.lean` | old syscall contracts | Not built; carried over into `core-model` | `core-model/PrivacyCash/Model/Crypto.lean`, `Model/Bn254.lean` |
| `code_model/hand_written/TrustedFuns.lean`, `TrustedTypes.lean` | old trusted base | Not built; re-modelled and partly proved in `core-model` | `core-model/PrivacyCash/Extracted/FunsExternal.lean`, `Model/Basic.lean`, `Proofs/FunsExternal.lean` |

### Old verifier proofs — `formal-verification/lean/proofs/VerifyProof/`

Removed: `Accumulate.lean`, `CopyLoops.lean`, `Main.lean`.

Reason: not built (not in the lakefile globs), they imported the deleted
`code_model.generated.Funs`, and they were superseded by the verifier proof
re-proven for the current extracted code. Superseded by
`core-model/PrivacyCash/Proofs/Groth16.lean` and `Proofs/G1.lean`.

### Other removed files

| Removed path | Was | Reason for removal | Superseded by |
| --- | --- | --- | --- |
| `formal-verification/check_vk_transcription.sh` | diffed the old hand-copied verifying key against `VERIFYING_KEY` | The hand copy it checked (`TrustedFuns.lean`) no longer exists | `core-model/scripts/check_vk_circuit.sh` |
| `formal-verification/MODEL_REPORT.md` | report on the old extraction pipeline | Described the retired `fv_*` pipeline; misleading | `core-model/README.md` |
| `formal-verification/MODEL_COVERAGE.md` | coverage checklist for the old model | Tracked work on the retired model; obsolete | `core-model/README.md` |

### Removed untracked / ignored artifacts

| Removed artifact | Reason for removal |
| --- | --- |
| `formal-verification/vendor/` (~155 MB) | Left over from the retired `setup-vendor.sh` pipeline (vendored, patched crates); unreferenced, and extraction now targets the stock `zkcash_core` crate |
| Stale `formal-verification/lean/.lake/build/` outputs for `code_model`, `proofs`, `CheckPublicAmountShim`, `Test`, `TransactShim` | Build outputs of deleted modules (and older iterations); regenerable |
| `.gitignore` entries for `formal-verification/vendor/`, `target-patched/`, `diagnostics/` | Only existed for the retired pipeline |

### Documentation and comments updated in the same commit

- `README.md` — the formal-verification section described the old pipeline (`FrShim`,
  "71/71 trusted primitives", files that no longer existed); replaced with the current
  layout.
- `SETUP.md` — Part 2 documented the retired `setup-vendor.sh`/`extract.sh` pipeline and
  shim source files that no longer exist in the fork; rewritten for `core-model/`.
- `formal-verification/lean/lakefile.toml` — removed the comment about the deleted old
  model and proofs.
- `formal-verification/core-model/README.md`, `Proofs/Groth16.lean`,
  `Model/Bn254.lean` — provenance comments pointed at deleted paths; updated.
- `.gitignore`, `formal-verification/.gitignore` — retired-pipeline ignores removed.

## 2. Removed in the theorem and definition cleanup

All of the theorems and definitions below were removed because nothing in `core-model` and nothing in
`origin/lean_connection/sound-and-complete` references them (verified by exact-name
search, including dot notation and attribute usage).

### Theorems (commits `f5597d7` and `b029a77`)

The `PrivacyCash.lean` import of the deleted `Proofs/MerkleTree.lean` was removed in
`b029a77`.

| Removed | File | Reason for removal |
| --- | --- | --- |
| `nullifier0Seeds_inj` | `Model/Pda.lean` | Only used by `nullifier0_pda_inj` (also removed); no consumer left |
| `nullifier1Seeds_inj` | `Model/Pda.lean` | Only used by `nullifier1_pda_inj` (also removed) |
| `createProgramAddress_ne` | `Model/Pda.lean` | Only used by the removed Pda distinctness lemmas; the connection branch has its own `ne_of_distinct` (`Connection/Proofs/Collisions.lean:36`) |
| `nullifier0_pda_inj` | `Model/Pda.lean` | Unused by either branch; connection uses its own `DistinctAddresses` framework |
| `nullifier1_pda_inj` | `Model/Pda.lean` | Unused by either branch; same |
| `nullifier0_ne_nullifier1` | `Model/Pda.lean` | Unused by either branch; the connection proves the needed inequality with `ne_of_distinct` and the restored `nullifier0Seeds_ne_nullifier1Seeds` |
| `singleton_pdas_distinct` | `Model/Pda.lean` | Unused by either branch; the connection uses its own `singleton_pdas_distinct_of` (`Connection/Proofs/Collisions.lean:42`) |
| `nullifier_ne_singletons` | `Model/Pda.lean` | Unused by either branch; the connection proves account distinctness with its own `DistinctAddresses` |
| `zero_root_eq_self` | `Proofs/MerkleTree.lean` | Only used by `is_known_root_zero` (also removed); file deleted |
| `is_known_root_zero` | `Proofs/MerkleTree.lean` | Unused by `core-model` and by the connection branch; the whole file was deleted and its import removed from `PrivacyCash.lean` |
| `Run.append` | `Model/Execution.lean` | Unused by either branch; the connection defines `CodeRun.append` for its own `CodeRun` relation (`Connection/Proofs/Basic.lean:116`) |
| `TxEnv.rentPositive_const` | `Model/Execution.lean` | Non-vacuity witness with no consumer; the connection has its own positive-rent witnesses (`toyTx_rentPositive`) |
| `EnvStep.refl_of_no_foreign_program_data` | `Model/Execution.lean` | Non-vacuity witness with no consumer |
| `altBn128Contracts_satisfiable` | `Model/Bn254.lean` | Non-vacuity witness for `AltBn128Contracts` with no consumer |
| `nullifierSeeds_eq` | `Model/IdlCheck.lean` | Trivial `⟨rfl, rfl⟩` documentation lemma with no consumer; `modelTransact` uses the seed literals directly |

### Considered for removal, then restored (used by the connection branch)

These four were part of the first removal pass and were restored after checking
`origin/lean_connection/sound-and-complete`:

| Lemma | Used at | Reason it was restored |
| --- | --- | --- |
| `nullifier0Seeds_ne_nullifier1Seeds` | `Connection/Proofs/Transact.lean:486` | The connection branch calls it to show the two nullifier accounts are distinct |
| `seed_lengths` | `Connection/Proofs/Collisions.lean:47`, `Connection/Proofs/StepComplete.lean:579-581` | The connection branch calls it to show PDA seeds have distinct lengths |
| `ne_of_length_ne` | `Connection/Proofs/Collisions.lean:48-50` | The connection branch calls it for the distinct-length seed inequalities |
| `append_eq_iff` | proof of `nullifier0Seeds_ne_nullifier1Seeds` | Required to keep the restored `nullifier0Seeds_ne_nullifier1Seeds` compiling |

(`Connection/Proofs/Collisions.lean:42` also defines `singleton_pdas_distinct_of`,
which is proved from `seed_lengths` and `ne_of_length_ne`. After the file
reorganization below, the four restored lemmas live in `Proofs/Pda.lean`.)

### Unused assumption definitions (commit `677f286`)

| Removed definition | File (previous line) | Reason for removal | Docs updated |
| --- | --- | --- | --- |
| `PdaCollisionFree` | `Model/Pda.lean` (line 48) | Its only consumers were the removed Pda lemmas; the connection branch defines its own `PdaCollision` / `DistinctAddresses` (`Connection/Proofs/Collisions.lean`) and never refers to it | `Pda.lean` intro comment; `core-model/README.md` |
| `PoseidonCollisionFree` | `Model/Crypto.lean` (line 52) | No theorem in `core-model` uses it; the connection branch uses its own hypotheses (`HashesAgree`) | `Crypto.lean` section header; `core-model/README.md` |
| `ZeroBytesConsistent` | `Model/Crypto.lean` (line 60) | No consumer in either branch; only mentioned in the README as an assumption | `core-model/README.md` |
| `ExtDataHashCollisionFree` | `Model/Crypto.lean` (line 68) | No theorem in `core-model` uses it; the connection branch uses its own hypotheses | `Crypto.lean` section header; `core-model/README.md` |

### Unused `@[simp]` lemmas (current working tree, uncommitted)

| Removed | File | Reason for removal |
| --- | --- | --- |
| `setBalance_same` | `Proofs/Runtime.lean` | `@[simp]` lemma for `setBalance`; no proof in `core-model` and nothing in `origin/lean_connection/sound-and-complete` depends on it (proofs unfold `setBalance` explicitly) |
| `setBalance_other` | `Proofs/Runtime.lean` | Same as `setBalance_same` |

## 3. Still present and removable

Only items used by the connection branch but not by `core-model` itself:

- **`Proofs/Pda.lean`: `append_eq_iff`, `nullifier0Seeds_ne_nullifier1Seeds`,
  `seed_lengths`, `ne_of_length_ne`.** Not used by any `core-model` proof or
  check; kept because the connection branch uses
  `nullifier0Seeds_ne_nullifier1Seeds`, `seed_lengths` and `ne_of_length_ne`
  (and `append_eq_iff` proves the first). See section 2.
- **`Model/Pda.lean`: `splMerkleTreeSeeds`.** Only used by `seed_lengths`.
- **`Model/Execution.lean`: `Reachable`, `Genesis`.** Not used by `core-model`;
  `Genesis` is used only by `Reachable`, and both are used by the connection
  branch.

Nothing else in the Lean code is removable without affecting either
`core-model` or the connection branch.

`splMerkleTreeSeeds` (`Model/Pda.lean:49`) is **not** removable: it is used by
`seed_lengths`, which the connection branch uses.

Optional local cleanup only (not repository content, already gitignored):
`formal-verification/core-model/.lake/` and `formal-verification/core-model/target/`
are regenerable build artifacts.

## 3a. Reorganized: definitions and theorems in separate files (uncommitted)

All existing declarations were split so `Model/` holds definitions and `Proofs/`
holds theorems; namespaces were preserved.

- `Model/` files lost their theorems:
  - `Basic.lean`: `State.set_same`, `State.set_other` moved to `Proofs/Basic.lean`
  - `Pda.lean`: the 4 restored Pda lemmas moved to `Proofs/Pda.lean`
  - `Runtime.lean`: 5 runtime facts moved to `Proofs/Runtime.lean`
  - `Execution.lean`: `EnvStep.data_of_owned` moved to `Proofs/Execution.lean`
  - `Program.lean`: 4 access-control theorems moved to `Proofs/Program.lean`
  - `Bn254.lean`: `reverseHalves_length` moved to `Proofs/Bn254.lean`; its proof
    inlined into `syscallDecodeG1`; `byteAt` and the `NeZero` instance moved in
    from `Proofs/G1.lean`
  - `IdlCheck.lean`: the 5 IDL-match theorems and the `CommitmentData` example
    moved to `Proofs/IdlCheck.lean` (fixtures stay in `Model/IdlCheck.lean`)
- `Proofs/` definitions moved to definition files:
  - `KeepsOwned` → new `Model/Ownership.lean`
  - Groth16 proof definitions (`copied`, `bn`, `ic`, `k`, `vkx`, `vkxOf`,
    `Groth16EquationSound`) → new `Proofs/Groth16Defs.lean` (separate file;
    namespace `PrivacyCash.Proofs.Groth16` kept for the connection branch)
- `PrivacyCash.lean` imports the new modules; `Proofs/Ownership.lean`,
  `Proofs/G1.lean`, `Proofs/Groth16.lean` import the moved definitions.
- `core-model/README.md` updated for moved paths (`Proofs/IdlCheck.lean`,
  `Proofs/Program.lean`). API names used by the connection branch were checked
  to still resolve.

## 4. Kept — confirmed needed

| Item | Why it stays |
| --- | --- |
| `Genesis`, `Reachable` (`Model/Execution.lean:70,95`) | Used extensively by `origin/lean_connection/sound-and-complete` |
| `append_eq_iff`, `nullifier0Seeds_ne_nullifier1Seeds`, `seed_lengths`, `ne_of_length_ne` (`Proofs/Pda.lean`) | Used by the connection branch |
| `splMerkleTreeSeeds` (`Model/Pda.lean:49`) | Used by `seed_lengths` |
| `scripts/e2e.sh` | Runs upstream's integration suites against both the fork and upstream on fresh validators — the fork-vs-upstream evidence behind the model's deployment assumption. Manual (not CI), but important |
| `Proofs/Groth16.lean`, `Proofs/G1.lean`, `Proofs/Ownership.lean`, `Proofs/FunsExternal.lean` | The model's results (Groth16 verifier, L1 ownership, `checked_neg`) |
| `Tests/*` | Build-time checks: IDL/interface, vectors, account spaces, conformance, executable smoke test, axiom audit |
| Other `scripts/*` | Used by CI, `README.md`, or each other |
| `Extracted/*`, `Model/Idl.lean`, `Tests/ConformanceTraces.lean` | Generated; never edited by hand |

## 5. Verification

- `cd formal-verification/core-model && lake build` succeeds (1,744 jobs),
  including `Tests.Axioms` and the conformance `#guard`s, after the theorem and
  definition removals, the four restores, the file reorganization, and the
  removal of the two unused `setBalance` simp lemmas.
- No tracked file references any removed theorem, definition, or deleted file.
