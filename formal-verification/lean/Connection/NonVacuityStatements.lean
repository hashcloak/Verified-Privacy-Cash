import Connection.NonVacuityVocabulary
import Connection.Proofs.Examples
import Connection.CodeModelStatements
import Connection.Proofs.SpecRunUnique
open Aeneas Aeneas.Std Result

/-! # Non-vacuity

REVIEW SURFACE.

A theorem "if H then C" says nothing when H can never hold, and Lean gives no warning: it is
*vacuous*. This file shows, for every theorem with hypotheses on the review surface, that its
hypotheses can all hold together:
- **honestly:** no "or a break occurs" case is reached, so the real conclusion is;
- **in the cases of `WitnessRun`** (below): deposits and withdrawals with and without a fee,
  dummy inputs, a root still in the window, payments from outside, admin changes;
- **in the attack scenarios:** two identical notes, a relayer, front-running.

**Limitations.** This is classical non-vacuity: an example per theorem. It does not reach every
branch of the hypotheses:
- each side of an `if` or `∨`;
- each comparison strictly and at its bound (a deposit below, or of exactly, the limit);
- two values of the same type equal and different (the two inputs, outputs, nullifier addresses).

The examples reach only the branches in the table of steps; a theorem vacuous in another branch
would go unnoticed.

## The statements

A goal for the code takes the hypotheses of the connection theorem and the spec goal it is proved
from, so its example covers both ("Also covers"). All statements but the last use `WitnessRun`.

| Statement                    | Example (what the statement looks at)                                       | Shows the hypotheses hold for                          | Also covers                             |
|------------------------------|-----------------------------------------------------------------------------|--------------------------------------------------------|-----------------------------------------|
| `histories_nonvacuous`       | the whole of `WitnessRun`                                                   | G1a–d (code), G5a–b (code), G2b (spec)                 | `run_sound`, G1a–d (spec), G5a–b (spec) |
| `one_transaction_nonvacuous` | two steps of `WitnessRun`: the deposit (step 5) and the withdrawal (step 6) | G2a (code), G4a–b (code), `transact_sound`             | G2a (spec), G4a–b (spec)                |
| `liveness_nonvacuous`        | two transactions sent after `WitnessRun` ends (*)                           | G3a–b (code), `transact_complete_except_L1_A0`         | `run_sound`, G3a–b (spec)               |
| `run_complete_nonvacuous`    | the spec run that `WitnessRun` maps to                                      | `run_complete_except_L1_A0`                            | —                                       |
| `merkle_paths_exist`         | no run: any Merkle tree, for any hash function `H2`                         | the Merkle parts of `WitnessesFor`, `HonestSpend` (**) | —                                       |

(*) Checked in the state `WitnessRun` ends in: a withdrawal of a real note and a dummy input
against a root still in the window, and a deposit with a fee.

(**) `WitnessesFor` and `HonestSpend` require Merkle openings and past roots. The other rows meet
these with the fake hash only; `merkle_paths_exist` shows they can be met for every hash
function, the real Poseidon included.

After each statement, an `example` applies every theorem its row names, so Lean checks the column
"Shows the hypotheses hold for". The first explains how to read them.

**Inner hypotheses.** Some goals for the code have hypotheses inside their conclusion, not only
before the colon: "a spec run `R` of the code run exists, and if <inner hypotheses> then
<goal>" (G1a–d, G3a–b: witnesses for `R`, an honest spend, no limit hit), or "the transaction
maps to `T'`, and if <inner hypothesis> then <goal>" (G2a). Calling a theorem checks only the
hypotheses before the colon, so the `example` blocks also give the inner ones, on the theorem's
own `R` or `T'`.

The goals about one transaction are checked on these transactions:

| Goal                                     | Deposit           | Withdrawal |
|------------------------------------------|-------------------|------------|
| `transact_sound`, G4a–b (code)           | ✓                 | ✓          |
| G2a (code)                               | ✓                 | ✓          |
| `transact_complete_except_L1_A0`         | ✓                 | ✓          |
| G3a (code)                               | ✓                 | ✓          |
| G3b (code), about withdrawals only       |                   | ✓          |

## The witness `WitnessRun`

`WitnessRun` is a code run of nine steps, from a chain where the program has no accounts yet,
ordered so that each case below arises (a payment to a nullifier account needs a deposit before
it; a spend against a root that is not the latest needs a later deposit). Amounts are in
lamports; a nullifier account's rent is 10.
- **Notes:** Li is the note at leaf i; each `transact` appends two. L0, L1, L2, L4 hold 2 each;
  L0 and L1 are identical (same amount, owner, blinding); L3, L5–L7 are empty.
- **Nullifier accounts:** one per input; N1, N2 are step 5's, N3 the first of step 8. Their
  addresses can hold SOL sent from outside before they exist.

Each case is a field of `EveryKindOfStep` or `ExampleCases` (`NonVacuityVocabulary.lean`), named
in parentheses. Lean checks that each case occurs, not at which step or with which amounts (the
run: `Proofs/WitnessRun.lean`).

| # | Step                                                                                                        | Cases it produces (field)                                                                                                                                       |
|---|-------------------------------------------------------------------------------------------------------------|-----------------------------------------------------------------------------------------------------------------------------------------------------------------|
| 1 | The admin initializes the pool.                                                                             | —                                                                                                                                                               |
| 2 | The admin sets the deposit limit to 7.                                                                      | a deposit-limit change (`depositLimitChange`); a limit that rejects a deposit of 8 (`limitBinds`)                                                               |
| 3 | The admin sets the withdrawal fee rate to 5000 basis points (50 %) and the fee error margin to 0.           | a fee change (`feeSettingsChange`); a fee requirement that rejects a fee of 0 (`feeBinds`)                                                                      |
| 4 | Someone outside sends 1 to the pool, and 3 to the address of N1, which does not exist yet.                  | a payment to the pool (`paymentToPool`); a payment to a future nullifier account (`paymentToFutureNullifierAccount`), below the rent (`nullifierAddressBelowRent`) |
| 5 | The user deposits 5: the pool pays 1 of it as a fee, 4 go into the notes L0 and L1. This creates N1 and N2. | a deposit (`deposit`) with a fee (`depositWithFee`); two dummy inputs (`twoDummies`); a nullifier address holding nothing (`nullifierAddressEmpty`, N2)        |
| 6 | The user spends L0 and L1: 1 to a recipient, 1 as a fee, 2 as the change note L2.                           | identical notes at different leaves (`identicalNotes`); a withdrawal (`withdrawal`) with a fee (`withdrawalWithFee`), a negative public amount (`negativePublicAmount`), distinct payees (`distinctPayees`) |
| 7 | Someone outside sends 1 to N1, and 12 to the address of N3, which does not exist yet.                       | a payment to an existing nullifier account (`paymentToNullifierAccount`, N1); a nullifier address at or above the rent (`nullifierAddressAtLeastRent`, N3)     |
| 8 | The user deposits 2, with no fee: all of it goes into the note L4. This creates N3.                         | a deposit without a fee (`depositNoFee`)                                                                                                                        |
| 9 | The user spends L2 and a dummy input, against the root after step 6: 1 to a recipient, 1 as a fee.          | a real note and a dummy, against a root still in the window but not the latest (`realAndDummyRootInWindow`)                                                     |

## Why fake cryptography is enough

The examples use fake Poseidon, SHA-256, BN254 pairing and address derivation
(`Proofs/ExampleDeployment.lean`), so that Lean can compute with them. That is enough: the
theorems hold for every instance of the primitives that meets their assumptions. The fakes are
not degenerate, so the examples still tell values apart: the hashes weight their arguments
differently (`H2 a b = a + 2b + 1`, `H3 a b c = a + 2b + 3c`), so swapping two arguments changes
the result; the admin's and the user's keys differ; rent grows with an account's size.

Linear hashes collide easily, so each statement claims that no break case is reached on its
example. This says nothing about the real hashes (T2).

The fake cryptography meets the theorems' assumptions about cryptography (e.g. `PairingLaws`,
`HashesAgree`). Whether the real one does is each assumption's justification (`CONNECTIONS.md`,
"What you must trust"), not non-vacuity.
-/

namespace Connection

section
attribute [local instance] Example.poseidon Example.specSha
-- The spec's groups, pairing and key are the example deployment's, as the connection theorems
-- fix them (`syscallGroups`, `syscallPairing`, `programDeployment`).
attribute [local instance] Example.specGroups Example.specG1Group Example.specG1Module
  Example.specGTGroup Example.specPairing Example.specDeployment

/-! ## The whole of `WitnessRun`: G1, G5 for the code, and spec G2b -/

/-- **G1a–d and G5a–b for the code, and spec G2b, are not vacuous: all their hypotheses can hold
    together, on `WitnessRun`, with no break case reached.** It claims:
    1. **`WitnessRunFacts`:** every hypothesis of G1a–d and G5a–b for the code; `specRun` and
       `wit` are the code run's spec run and witnesses; the cases of the table of steps; no
       address collision or hash break case is reached.
    2. **No `H1Collision` break is reached.** G1d's and G2b's `H1Collision` break names a key from
       outside the run, which 1 does not cover; the example's `H1` (`a + 7`) has no collisions.
    3. **Spec G2b in the attack it guards against.** G2b says that revealing a note's nullifier
       requires the owner's key. The example is a front-runner who sees the withdrawal at step 6
       and submits its own statement `x'` (witness `w'`): same nullifiers, root, public amount
       and external data hash, but other output commitments, so `x'` is not the withdrawal
       itself. Both satisfy the circuit, and G2b's nullifier-collision break is not reached. -/
theorem histories_nonvacuous :
    -- there exist a code run (from `s₀` through `steps` to `sₙ`), the spec's start parameters,
    -- the spec run the code run maps to, and the circuit witnesses of its spec transactions
    ∃ (s₀ sₙ : CodeModel.State) (steps : List RunStep) (params : Spec.InitParams)
      (specRun : Spec.Run (Spec.initWorld params)) (wit : ℕ → Spec.Witness),
      -- (1) the facts of `WitnessRun`, its spec run and witnesses
      WitnessRunFacts s₀ sₙ steps specRun wit
      -- (2) no `H1Collision` break is reached: no two values collide under the example's `H1`
      ∧ (∀ a b, ¬ Spec.H1Collision a b)
      -- (3) Spec G2b, for a front-runner: it sees the withdrawal at step 6 (`specRun.txs[1]`;
      --     `h1` lets Lean index the list) and submits its own statement `x'`, with witness `w'`.
      ∧ ∃ (h1 : 1 < specRun.txs.length) (x' : Spec.PubInputs) (w' : Spec.Witness),
          -- Both statements satisfy the circuit.
          Spec.RelationS specRun.txs[1].pubInputs (wit 1) ∧ Spec.RelationS x' w'
          -- `x'` copies the withdrawal's root, public amount and external data hash,
          ∧ x'.R = specRun.txs[1].pubInputs.R ∧ x'.pubAmt = specRun.txs[1].pubInputs.pubAmt
          ∧ x'.extDataHash = specRun.txs[1].pubInputs.extDataHash
          -- and its nullifiers: the shared nullifier G2b is about,
          ∧ x'.nullifiers = specRun.txs[1].pubInputs.nullifiers
          -- but creates other new notes (output commitments), which the front-runner would own.
          -- So `x'` is not the withdrawal's own statement, which would meet G2b trivially.
          ∧ x'.outCommitments ≠ specRun.txs[1].pubInputs.outCommitments
          -- G2b's break case is not reached: no nullifier collision between them.
          ∧ ¬ Spec.NullifierCollision (wit 1) 0 w' 0 :=
  Example.examples_histories_nonvacuous

/-- **Proof that `histories_nonvacuous` covers the theorems stated above.** -/
example : True := by
  -- How to read these blocks. A theorem is a function from proofs of its hypotheses to its
  -- conclusion, so each line compiles only if the example meets every hypothesis of the theorem
  -- it calls. The block itself claims nothing (`True`).
  -- `obtain` names the statement's parts, objects first, then claims: `wit` the witnesses,
  -- `facts` the bundle `WitnessRunFacts`; for G2b, `x'` and `w'` the front-runner's statement
  -- and witness, `hrel` and `hrel'` that both satisfy the circuit, `hnull` that they share the
  -- nullifiers. `_` marks a part not referred to by name.
  obtain ⟨_, _, _, _, _, wit, facts, _, _, x', w', hrel, hrel', _, _, _, hnull, _⟩ :=
    histories_nonvacuous
  -- G2b (spec). `have _ : _ ∨ _` leaves the conclusion unnamed. Its type ("the goal, or a
  -- break") ensures the call has all its arguments: a call missing one is a function, not an `∨`.
  have _ : _ ∨ _ := Spec.Goals.shared_nullifier_requires_owner_key _ (wit 1) hrel x' w' hrel' 0 0
    (congrFun hnull 0).symm
  -- Inner hypotheses. G1a–d (and G2a, G3a–b below) have hypotheses inside their conclusion: "a
  -- spec run `R` of the code run exists, and if <inner hypotheses> then <goal>; or an address
  -- collision occurs". To check them: (1) take the conclusion apart, (2) rule out the collision
  -- case, (3) give the inner hypotheses from our facts. Our facts are about our `specRun`; they
  -- carry over to `R` because a code run has one spec run (`IsSpecRunOf.witnessesFor` and the
  -- like).
  -- G1a (code)
  -- (1) `hR`: `R` is the code run's spec run; `goal`: for witnesses of `R`, the goal holds.
  obtain ⟨_, R, hR, goal⟩ | collision := spends_are_genuine_code facts.notSystem
    Example.contracts facts.laws facts.hashes facts.runSound facts.initialized
  -- (2) The collision case cannot happen: the example has no address collision.
  case inr => exact absurd collision facts.noCollision
  -- (3) Our witnesses are witnesses for `R`; the type after `have _ :` is the goal reached.
  have _ : Spec.Goals.SpendsAreGenuine R wit :=
    goal wit (facts.isSpecRun.witnessesFor hR facts.witnesses)
  -- G1b, G1c and G1d (code): the same steps (1)–(3).
  -- G1b (code)
  obtain ⟨_, R, hR, goal⟩ | collision := no_double_spend_code facts.notSystem Example.contracts
    facts.laws facts.hashes facts.runSound facts.initialized
  case inr => exact absurd collision facts.noCollision
  have _ : Spec.Goals.NoDoubleSpend R wit :=
    goal wit (facts.isSpecRun.witnessesFor hR facts.witnesses)
  -- G1c (code)
  obtain ⟨p, R, hR, goal⟩ | collision := balance_code facts.notSystem Example.contracts
    facts.laws facts.hashes facts.runSound facts.initialized
  case inr => exact absurd collision facts.noCollision
  have _ : Spec.Goals.PoolBacksNotes p R wit :=
    goal wit (facts.isSpecRun.witnessesFor hR facts.witnesses)
  -- G1d (code)
  obtain ⟨_, R, hR, goal⟩ | collision := honest_note_spent_only_with_owner_key_code
    facts.notSystem Example.contracts facts.laws facts.hashes facts.runSound facts.initialized
  case inr => exact absurd collision facts.noCollision
  have _ : Spec.Goals.OnlyOwnerSpends R wit :=
    goal wit (facts.isSpecRun.witnessesFor hR facts.witnesses)
  -- G5a (code)
  have _ : _ ∨ _ := only_authorities_change_config_code facts.notSystem Example.contracts
    facts.laws facts.hashes facts.runSound facts.initialized
  -- G5b (code)
  have _ : _ ∨ _ := admin_powers_limited_code facts.notSystem Example.contracts facts.laws
    facts.hashes facts.runSound facts.initialized
  trivial

/-! ## One transaction: G2a, G4 (and `transact_sound`) -/

/-- **G2a, G4a and G4b for the code are not vacuous: all their hypotheses can hold together for a
    deposit and for a withdrawal of `WitnessRun`.** It claims:
    - **`WitnessRunFacts`**;
    - **a deposit and a withdrawal of the code run meet `transact_sound`'s hypotheses.** G2a,
      G4a and G4b take the same hypotheses, plus the accepted step itself;
    - **G2a with a relayer.** G2a says that an accepted transaction with the public inputs of an
      honest one pays out the same. Here the deposit and the withdrawal are each the accepted
      transaction, and `honest` the owner's transaction it relays: same public inputs,
      well-formed external data, another signer. G2a's break (`Sha256Collision`) is not
      reached. -/
theorem one_transaction_nonvacuous :
    ∃ (s₀ sₙ : CodeModel.State) (steps : List RunStep) (params : Spec.InitParams)
      (specRun : Spec.Run (Spec.initWorld params)) (wit : ℕ → Spec.Witness),
      WitnessRunFacts s₀ sₙ steps specRun wit
      -- a deposit of the code run, meeting `transact_sound`'s hypotheses, and the owner's
      -- transaction `honest` it relays: same public inputs, well-formed external data, another
      -- signer; G2a's break is not reached
      ∧ (∃ step ∈ steps, ∃ t, step.asTransact? = some t
          ∧ TransactSoundHypotheses Example.deployment Example.rent Example.contracts t.tx
              t.sysvarRent t.before
          ∧ t.tx.args.extAmount.val > 0
          ∧ ∃ (inputs honest : Spec.TxInputs), toInputs? t.tx = some inputs
            ∧ Spec.Goals.ExtDataWellFormed honest ∧ honest.pubInputs = inputs.pubInputs
            ∧ honest.s ≠ inputs.s
            ∧ ¬ Spec.Sha256Collision (Spec.serealizeExternalData honest)
                (Spec.serealizeExternalData inputs))
      -- a withdrawal of the code run, meeting them, and the owner's transaction `honest` it
      -- relays: same public inputs, well-formed external data, another signer; G2a's break is
      -- not reached
      ∧ (∃ step ∈ steps, ∃ t, step.asTransact? = some t
          ∧ TransactSoundHypotheses Example.deployment Example.rent Example.contracts t.tx
              t.sysvarRent t.before
          ∧ t.tx.args.extAmount.val < 0
          ∧ ∃ (inputs honest : Spec.TxInputs), toInputs? t.tx = some inputs
            ∧ Spec.Goals.ExtDataWellFormed honest ∧ honest.pubInputs = inputs.pubInputs
            ∧ honest.s ≠ inputs.s
            ∧ ¬ Spec.Sha256Collision (Spec.serealizeExternalData honest)
                (Spec.serealizeExternalData inputs)) :=
  Example.examples_one_transaction_nonvacuous

/-- **Proof that `one_transaction_nonvacuous` covers the theorems stated above.** -/
example : True := by
  obtain ⟨_, _, _, _, _, _, facts,
    ⟨_, hmD, tD, htD, hd, _, inputsD, honestD, hinD, hwfD, hpubD, _⟩,
    ⟨_, hmW, tW, htW, hw, _, inputs, honest, hin, hwf, hpub, _⟩⟩ := one_transaction_nonvacuous
  -- G2a, G4a and G4b take the accepted instruction as a code run of one step: cut the deposit and
  -- the withdrawal out of `WitnessRun`
  have hrun := Example.run_of_transact_in_run facts.runSound.codeRun hmD htD
  have hrun' := Example.run_of_transact_in_run facts.runSound.codeRun hmW htW
  -- `transact_sound` (deposit, withdrawal)
  have _ : _ ∨ _ := transact_sound facts.notSystem Example.contracts facts.laws facts.hashes hd
  have _ : _ ∨ _ := transact_sound facts.notSystem Example.contracts facts.laws facts.hashes hw
  -- G2a (code), with an inner hypothesis (steps as for G1a), for the deposit and the withdrawal.
  -- Its collision is about the transaction, a step of the code run, so `facts.noCollision` rules
  -- it out (`addressCollision_of_step`). The transaction maps to `T'`, which is its `inputs`
  -- (`MapsToSpec` maps it by `toInputs?`), so `hpub` gives the inner hypothesis.
  -- G2a (code), deposit
  obtain ⟨T', _, _, maps, goal⟩ | collision := same_public_inputs_same_external_data_code
    facts.notSystem Example.contracts facts.laws facts.hashes hd honestD hwfD hrun
  case inr => exact absurd (addressCollision_of_step hmD htD collision) facts.noCollision
  have hT' : T' = inputsD := Option.some.inj (maps.1.symm.trans hinD)
  have _ : Spec.Goals.SamePayout honestD T' := goal (hT' ▸ hpubD)
  -- G2a (code), withdrawal
  obtain ⟨T', _, _, maps, goal⟩ | collision := same_public_inputs_same_external_data_code
    facts.notSystem Example.contracts facts.laws facts.hashes hw honest hwf hrun'
  case inr => exact absurd (addressCollision_of_step hmW htW collision) facts.noCollision
  have hT' : T' = inputs := Option.some.inj (maps.1.symm.trans hin)
  have _ : Spec.Goals.SamePayout honest T' := goal (hT' ▸ hpub)
  -- G4a (code) (deposit, withdrawal)
  have _ : _ ∨ _ := only_signers_pay_code facts.notSystem Example.contracts facts.laws
    facts.hashes hd hrun
  have _ : _ ∨ _ := only_signers_pay_code facts.notSystem Example.contracts facts.laws
    facts.hashes hw hrun'
  -- G4b (code) (deposit, withdrawal)
  have _ : _ ∨ _ := exact_payouts_code facts.notSystem Example.contracts facts.laws facts.hashes
    hd hrun
  have _ : _ ∨ _ := exact_payouts_code facts.notSystem Example.contracts facts.laws facts.hashes
    hw hrun'
  trivial

/-! ## Liveness and completeness: G3 and `transact_complete_except_L1_A0` -/

/-- **G3a, G3b for the code and `transact_complete_except_L1_A0` are not vacuous: all their
    hypotheses can hold together for two transactions sent in the state `WitnessRun` ends in**
    (`WitnessRun` is G3's "any history"). It claims:
    - **`WitnessRunFacts`**;
    - **G3's hypothesis about the run:** nothing happens after its last `transact` (its last
      state maps to the spec run's final world);
    - **for every way to withdraw 2 lamports, a withdrawal that way** (a real note and a dummy
      input, against a root still in the window), meeting G3a's and G3b's hypotheses about the
      owner's spend (`HonestWithdrawalExample`) and completeness's (`CompletenessExample`).
      Every way, because G3b picks the way itself;
    - **a deposit with a fee**, meeting completeness's hypotheses (`CompletenessExample`), for the
      checks only a deposit reaches, and G3a's hypotheses about the owner's spend (`HonestSpend`,
      `LimitsNotHit`).

    No break case is reached. -/
theorem liveness_nonvacuous
    (h64 : Usize.max = 2 ^ 64 - 1) :                      -- `usize` is 64 bits, as on Solana
    ∃ (s₀ sₙ : CodeModel.State) (steps : List RunStep) (params : Spec.InitParams)
      (specRun : Spec.Run (Spec.initWorld params)) (wit : ℕ → Spec.Witness),
      WitnessRunFacts s₀ sₙ steps specRun wit
      -- G3's hypothesis about the run: nothing happens after its last `transact`
      ∧ toWorld? Example.deployment Example.rent sₙ = some specRun.final
      -- for every way to withdraw 2 lamports, an honest withdrawal that way (we pick the amount:
      -- 2, the least G3b covers; the theorem picks the way, so every way is covered)
      ∧ (∀ payout fee : ℕ, Spec.Goals.WithdrawalWay specRun.final.state.config 2 payout fee →
          ∃ (tx : TransactTx) (sysvarRent : Option (Nat → U64)) (inputs : Spec.TxInputs)
            (witness : Spec.Witness) (k : ℕ),
            toInputs? tx = some inputs ∧ CompletenessExample sₙ tx sysvarRent
            ∧ HonestWithdrawalExample specRun wit inputs witness k payout fee)
      -- and a deposit with a fee, for the checks only a deposit reaches (the deposit limit, the
      -- signer paying the deposit), with G3a's hypotheses about the owner's spend
      ∧ (∃ (tx : TransactTx) (sysvarRent : Option (Nat → U64)) (inputs : Spec.TxInputs)
            (witness : Spec.Witness) (k : ℕ),
          toInputs? tx = some inputs ∧ CompletenessExample sₙ tx sysvarRent
          ∧ tx.args.extAmount.val > 0 ∧ tx.args.fee.val > 0
          ∧ Spec.HonestSpend specRun wit inputs witness k
          ∧ Spec.LimitsNotHit specRun.final inputs) :=
  Example.examples_liveness_nonvacuous h64

/-- **Proof that `liveness_nonvacuous` covers the theorems stated above.** -/
example (h64 : Usize.max = 2 ^ 64 - 1) : True := by
  obtain ⟨_, _, _, _, specRun, wit, facts, hfinal, hall,
    ⟨txD, _, inputsD, witnessD, kD, hinD, hd, _, _, honestD, limitsD⟩⟩ :=
    liveness_nonvacuous h64
  -- `hall` gives a withdrawal per way to withdraw 2 lamports; take payout 1, fee 1, a way by
  -- `feeBinds.1`
  obtain ⟨tx, _, inputs, witness, k, hin, hw, hh⟩ := hall 1 1 facts.cases.feeBinds.1
  -- `transact_complete_except_L1_A0` (deposit, withdrawal)
  have _ : _ ∨ _ := transact_complete_except_L1_A0 facts.notSystem Example.contracts facts.laws
    facts.hashes hd.hyps hd.notL1 hd.notA0 hd.specAllows
  have _ : _ ∨ _ := transact_complete_except_L1_A0 facts.notSystem Example.contracts facts.laws
    facts.hashes hw.hyps hw.notL1 hw.notA0 hw.specAllows
  -- G3a and G3b (code) have inner hypotheses (steps as for G1a). Our facts carry over to `R`:
  -- the final world (`hfin`, used with `▸`), witnesses and honest spends
  -- (`IsSpecRunOf.witnessesFor`, `.honestSpend`).
  -- G3a (code), deposit
  obtain ⟨_, R, hR, goal⟩ | collision := honest_spend_is_accepted_code facts.notSystem
    Example.contracts facts.laws facts.hashes facts.runSound txD hd.hyps hd.notL1 hd.notA0
  case inr => exact absurd collision facts.noCollision
  have hfin : specRun.final = R.final := facts.isSpecRun.final_eq hR
  have _ : _ ∨ _ := goal (hfin ▸ hfinal) wit (facts.isSpecRun.witnessesFor hR facts.witnesses)
    inputsD hinD witnessD kD (facts.isSpecRun.honestSpend hR honestD) (hfin ▸ limitsD)
  -- G3a (code), withdrawal
  obtain ⟨_, R, hR, goal⟩ | collision := honest_spend_is_accepted_code facts.notSystem
    Example.contracts facts.laws facts.hashes facts.runSound tx hw.hyps hw.notL1 hw.notA0
  case inr => exact absurd collision facts.noCollision
  have hfin : specRun.final = R.final := facts.isSpecRun.final_eq hR
  have _ : _ ∨ _ := goal (hfin ▸ hfinal) wit (facts.isSpecRun.witnessesFor hR facts.witnesses)
    inputs hin witness k (facts.isSpecRun.honestSpend hR hh.honest) (hfin ▸ hh.limitsNotHit)
  -- G3b (code). The theorem picks a way for the amount 2; `hall` gives a withdrawal that way,
  -- which meets the premises of the `∀ tx` clause, then of `WayIsAcceptedCode` (root, tree and
  -- fit from `limitsNotHit`). It has two collision cases: the run's, and the withdrawal's.
  obtain ⟨_, R, hR, goal⟩ | collision := config_changes_cannot_lock_withdrawals_code
    facts.notSystem Example.contracts facts.laws facts.hashes facts.runSound facts.initialized
  case inr => exact absurd collision facts.noCollision
  have hfin : specRun.final = R.final := facts.isSpecRun.final_eq hR
  obtain ⟨payout, fee, way, _, accepted⟩ :=
    goal (hfin ▸ hfinal) wit (facts.isSpecRun.witnessesFor hR facts.witnesses) 2 le_rfl
  obtain ⟨tx', sysvarRent', inputs', witness', k', hin', hw', hh'⟩ :=
    hall payout fee (hfin ▸ way)
  obtain wayAccepted | collision :=
    accepted tx' sysvarRent' inputs' witness' k' hin' hw'.hyps hw'.notA0
  case inr => exact absurd collision hw'.noCollision
  have _ : _ ∨ _ := wayAccepted (facts.isSpecRun.honestSpend hR hh'.honest) hh'.spendsTwo
    hh'.pays hh'.paysFee (hfin ▸ hh'.limitsNotHit.inWindow) (hfin ▸ hh'.limitsNotHit.treeRoom)
    (hfin ▸ hh'.limitsNotHit.balancesFit)
  trivial

/-! ## Runs, complete: `run_complete_except_L1_A0` -/

/-- **`run_complete_except_L1_A0` is not vacuous: all its hypotheses can hold together for the spec
    run of `WitnessRun`**: it meets `RunCompleteHypotheses`, none of its spec transactions is L1
    or A0, and the break case (an address collision) is not reached. -/
theorem run_complete_nonvacuous
    (h64 : Usize.max = 2 ^ 64 - 1) :                      -- `usize` is 64 bits, as on Solana
    ∃ (s₀ sₙ : CodeModel.State) (steps : List RunStep) (params : Spec.InitParams)
      (specRun : Spec.Run (Spec.initWorld params)) (wit : ℕ → Spec.Witness),
      WitnessRunFacts s₀ sₙ steps specRun wit
      ∧ RunCompleteHypotheses Example.deployment Example.rent Example.contracts params
      -- its break case is not reached
      ∧ ¬ AddressCollision Example.deployment
          {proof | ∃ tx ∈ specRun.txs, fromSpecProof? tx = some proof}
      ∧ (∀ tx ∈ specRun.txs, tx.extAmt ≠ 0)                -- not L1
      ∧ (∀ tx ∈ specRun.txs, tx.π.A ≠ List.replicate 64 0) :=  -- not A0
  Example.examples_run_complete_nonvacuous h64

/-- **Proof that `run_complete_nonvacuous` covers the theorem stated above.** -/
example (h64 : Usize.max = 2 ^ 64 - 1) : True := by
  obtain ⟨_, _, _, _, r, _, facts, hyps, _, notL1, notA0⟩ := run_complete_nonvacuous h64
  -- `run_complete_except_L1_A0`
  have _ : _ ∨ _ := run_complete_except_L1_A0 facts.notSystem Example.contracts facts.laws
    facts.hashes hyps r notL1 notA0
  trivial

end

/-! ## Merkle paths for every hash function

The examples' Merkle conditions (the circuit's openings, `RootIsPast`, a known root) can be met
for every hash function, the real Poseidon included. -/

section
variable [Spec.PoseidonHashes]

/-- **Merkle paths exist for every hash function.** For any `H2` and leaves `cs` (fewer than
    `2^26`), the leaf at position `k` has an opening valid against the tree's root, which is in
    its root history. -/
theorem merkle_paths_exist (cs : List Spec.F) (hcap : cs.length < 2^26) (k : Fin (2^26)) :
    ∃ O : Spec.Opening, O.index = k
      ∧ O.Valid (Spec.leafAt cs k.val) (Spec.foldAppend cs Spec.initTree).root
      ∧ (Spec.foldAppend cs Spec.initTree).root
          ∈ Set.range (Spec.foldAppend cs Spec.initTree).history :=
  Example.merkle_path_exists cs hcap k

end

end Connection
