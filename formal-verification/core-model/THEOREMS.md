# Theorems of the code model

Last updated: 2026-12-18

This document explains every theorem in `PrivacyCash/Proofs/` and why it is
needed. The statements live in the 11 proof files listed below (79 theorems in
total, plus one `example`). Definitions and proof-internal helper definitions
live in `PrivacyCash/Model/` and `PrivacyCash/Proofs/Groth16Defs.lean`.

"Needed" means one of:

- **Result**: a fact about the model that is part of what the code model
  establishes, consumed by the connection theorems (branch
  `lean_connection/sound-and-complete`) or the report.
- **Proof step**: used to prove another theorem in this list.
- **Build-time check**: a check evaluated by Lean at build time that fails if
  the model drifts from the program/IDL.

Namespaces are unchanged from before the theorem/definition split: most model
facts are in namespace `PrivacyCash.Model`; G1 facts are in
`PrivacyCash.Proofs.G1`, Groth16 facts in `PrivacyCash.Proofs.Groth16`, the
external-function facts in `PrivacyCash.Proofs`, and the IDL checks in
`PrivacyCash.Model.IdlCheck`.

## Summary

| File | Theorems | Role |
| --- | --- | --- |
| `Proofs/Basic.lean` | 2 | `simp` facts about `State.set` |
| `Proofs/Runtime.lean` | 3 | `simp` facts about `withBalances` and system transfers |
| `Proofs/Execution.lean` | 1 | environment steps preserve owned data |
| `Proofs/Bn254.lean` | 1 | length of `reverseHalves` |
| `Proofs/Pda.lean` | 4 | PDA seed distinctness (used by the connection branch) |
| `Proofs/Program.lean` | 4 | access control of the admin instructions |
| `Proofs/FunsExternal.lean` | 2 | correctness of the hand-written `checked_neg` |
| `Proofs/Ownership.lean` | 17 | L1: the program keeps ownership of its accounts |
| `Proofs/G1.lean` | 22 | G1 encoding, decoding and negation facts |
| `Proofs/Groth16.lean` | 18 | the Groth16 verifier checks the Groth16 equation |
| `Proofs/IdlCheck.lean` | 5 (+ `example`) | build-time checks against the program's IDL |

---

## `Proofs/Basic.lean`

`State.set s k a` replaces the account at `k`. These are `@[simp]` lemmas used
whenever a proof simplifies a state after an account write.

| Theorem | What it says | Why it is needed |
| --- | --- | --- |
| `State.set_same` | `s.set k a k = a`: writing an account at `k` is visible when reading at `k`. | Proof step (used by `simp` throughout the ownership proof and other state-update reasoning). |
| `State.set_other` | `s.set k a k' = s k'` for `k' ≠ k`: writing at `k` leaves other accounts unchanged. | Proof step (used by `simp`, e.g. in `KeepsOwned.set` to show only the written account can change). |

## `Proofs/Runtime.lean`

Facts about the runtime helpers in `Model/Runtime.lean` (`setBalance`,
`State.withBalances`, `State.systemTransfer`).

| Theorem | What it says | Why it is needed |
| --- | --- | --- |
| `State.withBalances_owner` | Replacing all balances does not change any account's owner. | Proof step: feeds `KeepsOwned.withBalances` and thus L1 (`Run.keepsOwned`). |
| `State.withBalances_data` | Replacing all balances does not change any account's data. | Proof step: same use, for the data component of L1. |
| `State.systemTransfer_owner_data` | A successful system transfer changes neither owners nor account data. | Proof step: feeds `KeepsOwned.systemTransfer` and `KeepsOwned.initAccount`; system transfers fund `init` accounts and pay lamports without changing owners/data. |

## `Proofs/Execution.lean`

| Theorem | What it says | Why it is needed |
| --- | --- | --- |
| `EnvStep.data_of_owned` | An `EnvStep` (anything the chain allows outside the program) keeps the owner and data of any account the program owns. | Proof step: feeds `EnvStep.keepsOwned` and hence L1 (`Run.keepsOwned`). It is the fact that the rest of the world cannot overwrite the program's account data (e.g. a nullifier account), on which double-spend protection rests. |

## `Proofs/Bn254.lean`

| Theorem | What it says | Why it is needed |
| --- | --- | --- |
| `reverseHalves_length` | Reversing each 32-byte half of a 64-byte array produces a list of length 64. | Proof step: used in the proof of `negateG1_decode` (`Proofs/G1.lean`). (The definition `syscallDecodeG1` in `Model/Bn254.lean` carries the same fact inline.) |

## `Proofs/Pda.lean`

Facts about the program's PDA seed strings (`Model/Pda.lean`). They are not
used by any `core-model` proof or check; the connection branch uses
`nullifier0Seeds_ne_nullifier1Seeds`, `seed_lengths` and `ne_of_length_ne`
directly (`Connection/Proofs/Transact.lean`,
`Connection/Proofs/Collisions.lean`, `Connection/Proofs/StepComplete.lean`),
and `append_eq_iff` proves the first of them.

| Theorem | What it says | Why it is needed |
| --- | --- | --- |
| `append_eq_iff` | For lists `pre₁, pre₂` of equal length, `pre₁ ++ x₁ = pre₂ ++ x₂ ↔ pre₁ = pre₂ ∧ x₁ = x₂`. | Proof step: used to prove `nullifier0Seeds_ne_nullifier1Seeds`. |
| `nullifier0Seeds_ne_nullifier1Seeds` | The seed strings for a slot-0 nullifier and a slot-1 nullifier are never equal (for any nullifiers and bumps). | Result: the connection branch uses it to show the two nullifier accounts of a transaction are distinct (`Connection/Proofs/Transact.lean:486`). |
| `seed_lengths` | The lengths of the seed patterns: tree 11, SPL tree 43, tree token 10, global config 13, nullifier slots 42 each. | Result: the connection branch uses it to show accounts from seed patterns of different lengths are distinct (`Connection/Proofs/Collisions.lean:47`, `StepComplete.lean:579-581`). |
| `ne_of_length_ne` | Lists of different lengths are unequal. | Proof step / result: the connection branch uses it with `seed_lengths` for the distinct-length inequalities (`Connection/Proofs/Collisions.lean:48-50`). |

## `Proofs/Program.lean`

Access control of the two admin instructions (`Model/Program.lean`).

| Theorem | What it says | Why it is needed |
| --- | --- | --- |
| `updateDepositLimit_requires_signature` | If the authority is not among the transaction signers, `update_deposit_limit` returns `.error .accounts`. | Result: access control (negative direction); backs the spec's G5 goal that only the authority can change the deposit limit. |
| `updateDepositLimit_only_by_tree_authority` | If `update_deposit_limit` succeeds, the authority signed and equals the authority stored in the tree account being changed. | Result: access control (positive direction); used for the code-vs-spec admin goal. |
| `updateGlobalConfig_requires_signature` | If the authority did not sign, `update_global_config` returns `.error .accounts`. | Result: access control (negative direction) for the global config. |
| `updateGlobalConfig_only_by_config_authority` | If `update_global_config` succeeds, the authority signed, equals the config's stored authority, the config is owned by the program, and the config address is the canonical PDA for its bump. | Result: access control plus account-identity check for the global config. |

## `Proofs/FunsExternal.lean`

The extracted code needs one Rust library function that Aeneas does not
provide, `i64::checked_neg`, which is defined by hand in
`Extracted/FunsExternal.lean` (namespace `core.num.I64`).

| Theorem | What it says | Why it is needed |
| --- | --- | --- |
| `option_ofResult_ofOption` | `Option.ofResult (Result.ofOption o e) = o`. | Proof step: helper used while simplifying the hand-written definition inside `checked_neg_spec`. |
| `checked_neg_spec` | The hand-written `checked_neg x` returns `none` exactly when `x = -2^63` (`i64::MIN`, the only overflow case), and `some y` with `y.val = -x.val` otherwise. | Result: removes the hand-written function from the trusted base — it matches Rust's `i64::checked_neg`. |

## `Proofs/Ownership.lean`

L1: once the program owns an account, no run can take it away. All statements
are in namespace `PrivacyCash.Model`; `KeepsOwned programId s s'` is defined in
`Model/Ownership.lean` as: every account owned by `programId` in `s` is still
owned by it in `s'`.

| Theorem | What it says | Why it is needed |
| --- | --- | --- |
| `KeepsOwned.refl` | `KeepsOwned` is reflexive. | Proof step: base case of `Run.keepsOwned`. |
| `KeepsOwned.trans` | `KeepsOwned` is transitive. | Proof step: composes steps in `Run.keepsOwned` and the instruction proofs. |
| `KeepsOwned.set` | Replacing one account keeps ownership if its new owner is the program whenever the old one was. | Proof step: generic wrapper for state writes; basis of the other `KeepsOwned` lemmas. |
| `KeepsOwned.set_same_owner` | Replacing an account by one with the same owner keeps ownership. | Proof step: used for handler writes that only change data/lamports. |
| `KeepsOwned.setData` | Rewriting an account's data keeps ownership. | Proof step: used for the tree/config/token data writes in `execInitialize` and `execTransact`. |
| `KeepsOwned.withBalances` | Replacing balances keeps ownership. | Proof step: used in `execTransact` where the handler only changes balances. |
| `KeepsOwned.systemTransfer` | A successful system transfer keeps ownership. | Proof step: used for the lamport movements of `init` account funding. |
| `KeepsOwned.initAccount` | Anchor's `init` keeps ownership: funding moves lamports and the created account is assigned to the program. | Proof step: used for every `init` account (initialize tree/pool/config; transact nullifiers). |
| `Except.bind_ok` | If an `Except` bind `x >>= f` succeeds with `b`, then `x` succeeded with some `a` and `f a` succeeded with `b`. | Proof step: unpacks successful instruction executions in the per-instruction proofs. |
| `checkBalanced_ok` | If the end-of-instruction lamport-balance check succeeds with `s'`, then `s'` is its input state `s₂`. | Proof step: drops `checkBalanced` from the post-state in the per-instruction proofs. |
| `execUpdateDepositLimit_keepsOwned` | A successful `update_deposit_limit` keeps ownership. | Proof step: case of `step_keepsOwned`. |
| `execUpdateGlobalConfig_keepsOwned` | A successful `update_global_config` keeps ownership. | Proof step: case of `step_keepsOwned`. |
| `execInitialize_keepsOwned` | A successful `initialize` keeps ownership (three Anchor `init`s plus data writes). | Proof step: case of `step_keepsOwned`. |
| `execTransact_keepsOwned` | A successful `transact` keeps ownership (two nullifier `init`s, runtime balance changes, tree data write). | Proof step: case of `step_keepsOwned`. |
| `step_keepsOwned` | Every successful program instruction keeps ownership. | Proof step: program case of `Run.keepsOwned`. |
| `EnvStep.keepsOwned` | Every `EnvStep` keeps ownership. | Proof step: environment case of `Run.keepsOwned` (using `EnvStep.data_of_owned`). |
| `Run.keepsOwned` | **L1**: along any run (program steps and environment steps), an account the program owns stays owned by it. | Result: the main safety invariant; the spec's no-double-spend argument relies on the program keeping control of its tree/nullifier accounts. |

## `Proofs/G1.lean`

Facts about the concrete G1 encodings in `Model/Bn254.lean`: the extracted
`change_endianness`, the arkworks-compatible point decoding, and `negate_g1`.

| Theorem | What it says | Why it is needed |
| --- | --- | --- |
| `bind_eq_ok'` | If `(do let x ← m; f x) = ok v`, then `m = ok x` and `f x = ok v` for some `x`. | Proof step: unpacks sequential `Result` code when reasoning about extracted `negate_g1` and `verify_proof`. |
| `change_endianness_inner_spec` | `@[step]` spec for the extracted inner loop `change_endianness_loop0_loop0`: it appends the reversed slice `bytes[start..i]` to the output vector. | Proof step: used by the `step` tactic in `change_endianness_64`. |
| `change_endianness_64` | On a 64-byte array, the extracted `utils.change_endianness` returns `reverseHalves a`. | Proof step: `negate_g1` calls `change_endianness` twice; needed to prove `negateG1_decode`. |
| `leNat_foldr` | Folding little-endian bytes with an initial accumulator `acc` gives `leNatOfList l + 256^len * acc`. | Proof step: used to prove `leNat_append_single`. |
| `leNat_append_single` | Appending one byte `b` updates the little-endian value by `256^len * b.val`. | Proof step: used to prove `leNat_range`. |
| `byteAt_val` | `(byteAt n i).val = n / 256^i % 256`: the value of the `i`-th little-endian byte. | Proof step: used in `leNat_range` and in the `toBytes`/`deserialize` round-trip. |
| `leBytes32_eq` | `leBytes32 n = (List.range 32).map (byteAt n)` (definitional). | Proof step: lets the length/take/getD facts about `leBytes32` be derived from its list representation. |
| `leNat_range` | Reading the first `k` little-endian bytes of `n` gives `n % 256^k`. | Proof step: used in `leNat_leBytes32` and `deserialize_toBytes`. |
| `leNat_leBytes32` | For `n < 256^32`, reading `leBytes32 n` back as a little-endian number gives `n`. | Proof step: decoding a coordinate from its encoding; used in `deserialize_toBytes` and `leBytes32_eq_zero`. |
| `q_lt` | The base field modulus `q < 2^254`. | Proof step: coordinates fit below the top flag bits, so `leBytes32`/flag reasoning works; used in `deserialize_toBytes` and `negateG1_decode`. |
| `leBytes32_length` | `(leBytes32 n).length = 32`. | Proof step: used to split 64-byte encodings and to size `reverseHalves` slices in `deserialize_toBytes` and `negateG1_decode`. |
| `leBytes32_take31` | The first 31 bytes of `leBytes32 n` are `(List.range 31).map (byteAt n)`. | Proof step: used in `deserialize_toBytes` for the `y` bytes (whose top byte holds the flags). |
| `leBytes32_getD31` | The 32nd byte of `leBytes32 n` has value `n / 256^31 % 256`. | Proof step: used in `deserialize_toBytes` to read the flag byte. |
| `deserialize_toBytes` | A valid non-identity curve point decodes back to itself from its `toBytes` encoding. | Proof step: used in `negateG1_decode` to decode `-P` from its serialization. |
| `reverseHalves_involutive` | On 64-byte lists, `reverseHalves (reverseHalves l) = l`. | Proof step: used in `negateG1_decode` to undo the half reversal between syscall encoding and `toBytes`. |
| `deserialize_some` | Anything `deserializeUncompressed` decodes is either the identity or a point on the curve (`y² = x³ + 3`). | Proof step: used in `negateG1_decode` to split the identity and curve-point cases. |
| `three_ne_zero` | `(3 : ZMod q) ≠ 0`. | Proof step: used in `negateG1_decode` to show the encoding of a curve point cannot be all zeros. |
| `deserialize_zeros` | All-zero 64 bytes do not decode (`(0,0)` is not on the curve). | Proof step: used in `negateG1_decode` to handle `syscallDecodeG1`'s special case where all-zero bytes are read as the identity. |
| `leBytes32_zero` | `leBytes32 0` is 32 zero bytes. | Proof step: used in `negateG1_decode` for the identity point's encoding. |
| `leBytes32_eq_zero` | If `n < 2^256` and `leBytes32 n` is all zeros, then `n = 0`. | Proof step: used in `negateG1_decode` to show a non-zero curve point's encoding is not all zeros. |
| `toArray64_eq` | Converting a 64-byte `Vec` to an array gives the expected array. | Proof step: simplifies the `try_into` inside `negateG1_decode`. |
| `negateG1_decode` | If `negate_g1 a` returns `a'`, then the syscalls read `a` as a point `P` and `a'` as `P.neg`. | Result / proof step: the semantics of the program's G1 negation; used by `verify_proof_groth16` to rewrite the equation in terms of `-A`. |

## `Proofs/Groth16.lean`

The program's Groth16 verifier. These theorems use definitions from
`Proofs/Groth16Defs.lean`: `copied` (buffer copy model), `bn` (big-endian
number), `ic` (`j`-th IC point), `k` (public input as a big-endian number),
`vkx`/`vkxOf` (`vk_x` running sum), and `Groth16EquationSound` (Groth16
soundness stated at the equation).

| Theorem | What it says | Why it is needed |
| --- | --- | --- |
| `copy_into_spec` | `@[step]` spec for extracted `groth16.copy_into`: after copying, byte `j` equals `copied out off bytes N j`. | Proof step: lets `step*` track the assembled pairing-input buffer in `verify_spec`. |
| `foldl_acc` | `foldl (· * 256 + byte)` with accumulator `acc` equals `acc * 256^len + bn l`. | Proof step: used to prove `bn_append`. |
| `bn_append` | Big-endian value of `l₁ ++ l₂` is `bn l₁ * 256^len(l₂) + bn l₂`. | Proof step: basis of the big-endian arithmetic lemmas. |
| `bn_lt` | `bn l < 256^len(l)`. | Proof step: used in the first-differing-byte comparison. |
| `bn_cons` | Big-endian value of `x :: s`. | Proof step: used in the first-differing-byte comparison. |
| `bn_lt_iff_of_first_diff` | For equal-length suffixes, the first byte where two big-endian lists differ decides their order. | Proof step: lets `is_less_than_bn254_field_size_be_spec` compare a public input against `r` byte by byte. |
| `beNatOf_eq` | `beNatOf b = bn b.val` (definitional). | Proof step: bridges the extracted big-endian reader to the proof-level `bn` used in the verifier specs. |
| `modulus_be` | The extracted modulus constant `BN254_FR_MODULUS_BE` equals `bn254ScalarModulus` (`r`). | Proof step: ensures the program's range check compares against the right field modulus in `prepare_inputs_spec`/`verify_spec`. |
| `bytesAt_concat_left` | The first `m` bytes of `concatArrays a b` equal `a`. | Proof step: used in `prepare_inputs_spec` to read back syscall input buffers. |
| `bytesAt_concat_right` | The bytes starting at offset `m` (length `n`) of `concatArrays a b` equal `b`. | Proof step: used in `prepare_inputs_spec` for the second half of concatenated syscall inputs. |
| `is_less_than_bn254_field_size_be_spec` | `@[step]` spec for extracted `is_less_than_bn254_field_size_be`: returns `decide (beNatOf b < r)`. | Proof step: gives the `< r` range checks in `prepare_inputs_spec` and `verify_spec` (canonical public inputs). |
| `prepare_inputs_spec` | If extracted `prepare_inputs` succeeds with `p`, then all 7 public inputs are `< r`, all 8 IC points decode, and `p` decodes to `vkx C vk pub 7`. | Proof step: used in `verify_spec` to know what the public-input preparation computed. |
| `bytesAt_eq_of` | If two arrays agree pointwise on a slice, `bytesAt` of the slice equals the second array. | Proof step: identifies slices of the pairing input buffer with the proof/key points in `verify_spec`. |
| `verify_spec` | If extracted `verify` returns `Ok true`, the public inputs are `< r`, the key points decode, and with the decoded points `e(A, B) · e(vk_x, γ) · e(C, δ) · e(α, β) = 1`. | Proof step: main spec of the extracted pairing check; used by `verify_proof_checks_equation`. |
| `verify_proof_checks_equation` | If extracted `verify_proof` accepts a proof, then `negate_g1 proof_a` succeeds to some `a'`, public inputs are `< r`, key/proof points decode, and `e(A', B) · e(vk_x, γ) · e(C, δ) · e(α, β) = 1`. | Proof step: used by `verify_proof_groth16`. |
| `verify_proof_groth16` | Same, stated with `A` the point in `proof_a` (as the syscalls read it): `e(-A, B) · e(vk_x, γ) · e(C, δ) · e(α, β) = 1`. | Result / proof step: the program's verifier equation; used by `programVerifier_groth16`. |
| `programVerifier_groth16` | For the model's `Crypto.proofVerifier` (extracted `verify_proof` with the extracted `VERIFYING_KEY`), acceptance implies the equation for the program's key. | Result / proof step: used by `groth16Sound_of_equation` and by the connection branch (`Connection/Proofs/Bridge.lean`). |
| `groth16Sound_of_equation` | `Groth16Sound` (acceptance implies the circuit statement) follows from `Groth16EquationSound` (Groth16 soundness for the program's key at the equation). | Result: removes the verifier implementation from the trusted base — only cryptographic Groth16 soundness is assumed. |

## `Proofs/IdlCheck.lean`

Build-time checks that the hand-written account and event model matches the
program's IDL (`Model/Idl.lean`, generated from the IDL). Each is proved by
`decide`, so a mismatch makes the build fail.

| Theorem | What it says | Why it is needed |
| --- | --- | --- |
| `initialize_matches_idl` | The model's `initialize` account list equals the IDL's `ixInitialize`. | Build-time check: catches any drift in account names, order, signer, PDA seeds, fixed addresses or relations. |
| `updateDepositLimit_matches_idl` | Model `update_deposit_limit` accounts equal IDL `ixUpdateDepositLimit`. | Build-time check for that instruction's account list. |
| `updateGlobalConfig_matches_idl` | Model `update_global_config` accounts equal IDL `ixUpdateGlobalConfig`. | Build-time check for that instruction's account list. |
| `transact_matches_idl` | Model `transact` accounts (including the four nullifier slots' seeds) equal IDL `ixTransact`. | Build-time check for `transact`'s account list and PDA seeds. |
| `commitmentData_matches_idl` | The model's `CommitmentData` event (field names, order, types) equals IDL `eventCommitmentData`. | Build-time check for the emitted event layout (matters for Borsh decoding in the conformance tests). |
| `example` (CommitmentData bijection) | `CommitmentData.mk` has exactly the fields `index`, `commitment`, `encryptedOutput` of the modeled types. | Build-time check: if a field is added, removed or retyped, this stops compiling and flags `modelCommitmentData` for review. |
