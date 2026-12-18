import Connection.Hypotheses
import Connection.Proofs.ExampleInit
open Aeneas Aeneas.Std Result

/-! # Non-vacuity: what the statements claim of the examples

REVIEW SURFACE. The non-vacuity statements (`NonVacuityStatements.lean`, which explains the
approach and lists the cases) claim these bundles of the example code runs. Each bundle is a
structure with one documented field per claim. They live in their own file so that the proofs
(`Proofs/Examples.lean`) can build them. -/

namespace Connection

section
variable [Spec.PoseidonHashes] [Spec.Sha] [Spec.Groups] [AddCommGroup Spec.G1]
  [Module Spec.F Spec.G1] [CommGroup Spec.GT] [Spec.Pairing] [Spec.Deployment]

  -- `EveryKindOfStep` and `ExampleCases` are used in `WitnessRunFacts`, defined below

/-- `EveryKindOfStep specRun`: the spec run has every kind of step after `initialize` (which
    starts every spec run, so `IsSpecRunOf` claims it). Internal transfers (`extAmt = 0`) cannot
    occur: the code rejects them (finding L1). -/
structure EveryKindOfStep {params : Spec.InitParams} (specRun : Spec.Run (Spec.initWorld params)) :
    Prop where
  /-- A deposit. -/
  deposit : ∃ tx ∈ specRun.txs, 0 < tx.extAmt
  /-- A withdrawal. -/
  withdrawal : ∃ tx ∈ specRun.txs, tx.extAmt < 0
  /-- SOL sent to the pool from outside. -/
  paymentToPool : 0 < specRun.donated
  /-- SOL sent from outside to the address of a nullifier account that spec transaction `j`
      creates, before it. -/
  paymentToFutureNullifierAccount : ∃ j, ∃ (h : j < specRun.txs.length), ∃ i : Fin 2,
    0 < (specRun.updatedValues j).balances
      ((specRun.ws j).state.newNullifierAccount specRun.txs[j] i)
  /-- SOL sent from outside, before spec transaction `j`, to the nullifier account that an
      earlier spec transaction `j'` created. -/
  paymentToNullifierAccount :
    -- an earlier spec transaction `j'` and a later one `j`,
    ∃ j' j, ∃ (h' : j' < specRun.txs.length), j' < j ∧ j < specRun.txs.length
    -- and a nullifier account `i` that `j'` created,
    ∧ ∃ i : Fin 2,
      -- whose balance in world `j` (right after spec transaction `j - 1`)
      (specRun.ws j).balances ((specRun.ws j').state.newNullifierAccount specRun.txs[j'] i)
        -- grows before spec transaction `j` (in the changes between spec transactions)
        < (specRun.updatedValues j).balances
          ((specRun.ws j').state.newNullifierAccount specRun.txs[j'] i)
  /-- A change of the deposit limit. The field also allows a change to the same value; this one
      differs: the run starts at the default limit of 10¹², and `limitBinds` shows a final limit
      of 7. -/
  depositLimitChange :
    ∃ ch ∈ specRun.adminChangesUpTo specRun.txs.length, ∃ l, ch.action = .depositLimit l
  /-- A change of the fee settings. Here too a real change: `feeBinds` rejects a fee that the
      default settings accept. -/
  feeSettingsChange : ∃ ch ∈ specRun.adminChangesUpTo specRun.txs.length, ∃ d w m,
    ch.action = .feeSettings d w m

/-- `ExampleCases specRun wit`: the spec run, with the circuit witnesses `wit` of its spec
    transactions, contains the cases listed in `NonVacuityStatements.lean` that a spec run
    can show. The table of steps in `NonVacuityStatements.lean` names each field at the step that
    produces it. -/
structure ExampleCases {params : Spec.InitParams} (specRun : Spec.Run (Spec.initWorld params))
    (wit : ℕ → Spec.Witness) : Prop where
  /-- A spec transaction spends two dummy inputs. -/
  twoDummies : ∃ j < specRun.txs.length, (wit j).inAmt 0 = 0 ∧ (wit j).inAmt 1 = 0
  /-- A spec transaction spends two identical notes at different leaves (their nullifiers must
      differ by position). -/
  identicalNotes : ∃ j < specRun.txs.length, (wit j).inAmt 0 ≠ 0 ∧ (wit j).inAmt 1 ≠ 0
    ∧ Spec.openedPos wit j 0 ≠ Spec.openedPos wit j 1 ∧ (wit j).inNote 0 = (wit j).inNote 1
  /-- A spec transaction `j` spends a real note and a dummy input against a root still in the
      window, not the latest: the root of the tree's first `k` leaves, fewer than the `2 j` leaves
      before it. -/
  realAndDummyRootInWindow : ∃ j, ∃ (h : j < specRun.txs.length), (wit j).inAmt 0 ≠ 0
    ∧ (wit j).inAmt 1 = 0
    ∧ ∃ k < 2 * j, specRun.txs[j].R = (Spec.foldAppend (specRun.firstLeaves k) Spec.initTree).root
  /-- The address of a new nullifier account holds nothing before its spec transaction (the
      signer pays the rent). -/
  nullifierAddressEmpty : ∃ j, ∃ (h : j < specRun.txs.length), ∃ i : Fin 2,
    (specRun.updatedValues j).balances
      ((specRun.ws j).state.newNullifierAccount specRun.txs[j] i) = 0
  /-- The address of a new nullifier account holds less than the rent before its spec
      transaction (the signer pays what is missing). -/
  nullifierAddressBelowRent : ∃ j, ∃ (h : j < specRun.txs.length), ∃ i : Fin 2,
    0 < (specRun.updatedValues j).balances
        ((specRun.ws j).state.newNullifierAccount specRun.txs[j] i)
    ∧ (specRun.updatedValues j).balances
        ((specRun.ws j).state.newNullifierAccount specRun.txs[j] i)
      < (specRun.ws j).nullifierRent
  /-- The address of a new nullifier account holds at least the rent before its spec transaction
      (the signer pays nothing). -/
  nullifierAddressAtLeastRent : ∃ j, ∃ (h : j < specRun.txs.length), ∃ i : Fin 2,
    (specRun.ws j).nullifierRent ≤ (specRun.updatedValues j).balances
      ((specRun.ws j).state.newNullifierAccount specRun.txs[j] i)
  /-- A deposit pays a fee. -/
  depositWithFee : ∃ tx ∈ specRun.txs, 0 < tx.extAmt ∧ 0 < tx.f
  /-- A deposit pays no fee. -/
  depositNoFee : ∃ tx ∈ specRun.txs, 0 < tx.extAmt ∧ tx.f = 0
  /-- A withdrawal pays a fee. -/
  withdrawalWithFee : ∃ tx ∈ specRun.txs, tx.extAmt < 0 ∧ 0 < tx.f
  /-- A withdrawal's recipient, fee recipient and signer differ, so no payout can stand in for
      another. -/
  distinctPayees : ∃ tx ∈ specRun.txs, tx.extAmt < 0 ∧ tx.A ≠ tx.t ∧ tx.A ≠ tx.s ∧ tx.t ≠ tx.s
  /-- A withdrawal's public amount is negative: in the field, `p` minus the payout and fee. -/
  negativePublicAmount :
    ∃ tx ∈ specRun.txs, tx.extAmt < 0 ∧ ZMod.val tx.pubAmt = Spec.p - (tx.extAmt.natAbs + tx.f)
  /-- The final config's deposit limit binds: a deposit of 7 lamports is within it, one of 8 is
      not. -/
  limitBinds : Spec.depositWithinLimit specRun.final.state.config 7
    ∧ ¬ Spec.depositWithinLimit specRun.final.state.config 8
  /-- The final config's fee requirement binds: withdrawing 2 lamports as 1 to the recipient and
      a fee of 1 is a way to withdraw, paying no fee is not. -/
  feeBinds : Spec.Goals.WithdrawalWay specRun.final.state.config 2 1 1
    ∧ ¬ Spec.Goals.WithdrawalWay specRun.final.state.config 2 2 0

/-- `HonestWithdrawalExample specRun wit inputs witness k payout fee`: after the spec run
    `specRun` (with the witnesses `wit`), the spec transaction `inputs` with the witness `witness`
    meets G3a's and G3b's hypotheses about the owner's spend, taking 2 lamports out as `payout` to
    the recipient and `fee`. It spends a real note and a dummy input, against a root still in the
    window, not the latest. -/
structure HonestWithdrawalExample {params : Spec.InitParams}
    (specRun : Spec.Run (Spec.initWorld params)) (wit : ℕ → Spec.Witness) (inputs : Spec.TxInputs)
    (witness : Spec.Witness) (k payout fee : ℕ) : Prop where
  /-- The spend is the owner's honest spend. -/
  honest : Spec.HonestSpend specRun wit inputs witness k
  /-- No limit blocks it. -/
  limitsNotHit : Spec.LimitsNotHit specRun.final inputs
  /-- It spends 2 lamports, the least amount G3b covers (`2 ≤ spentAmt`). -/
  spendsTwo : witness.inAmt 0 + witness.inAmt 1 = ((2 : ℕ) : Spec.F)
  /-- It pays `payout` to the recipient. -/
  pays : inputs.extAmt = -(payout : ℤ)
  /-- It pays the fee `fee`. -/
  paysFee : inputs.f = fee
  /-- Its first input is a real note, its second a dummy: `HonestSpend.genuine` applies to the
      first and not to the second, so both of its cases occur. -/
  realAndDummy : witness.inAmt 0 ≠ 0 ∧ witness.inAmt 1 = 0
  /-- It uses the root of the tree's first `k` leaves, fewer than the tree holds: a root still in
      the window, not the latest. The spend stays valid while the root is among the last 100
      (`LimitsNotHit.inWindow`); this is the usual case, as other transactions land between
      building the proof and sending it. -/
  rootInWindow : k < 2 * specRun.txs.length

end

section
attribute [local instance] Example.poseidon Example.specSha
-- The spec's groups, pairing and key are the example deployment's, as the connection theorems
-- fix them (`syscallGroups`, `syscallPairing`, `programDeployment`).
attribute [local instance] Example.specGroups Example.specG1Group Example.specG1Module
  Example.specGTGroup Example.specPairing Example.specDeployment

/-- `WitnessRunFacts s₀ sₙ steps specRun wit`: the code run `steps`, from `s₀` to `sₙ`, in the
    example deployment, meets every hypothesis of `run_sound`, and `specRun` is its spec run, in
    the honest case. -/
structure WitnessRunFacts (s₀ sₙ : CodeModel.State) (steps : List RunStep)
    {params : Spec.InitParams} (specRun : Spec.Run (Spec.initWorld params))
    (wit : ℕ → Spec.Witness) : Prop where
  /-- The program is not the System Program. -/
  notSystem : ProgramNotSystem Example.deployment
  /-- The example's pairing meets the pairing laws. -/
  laws : PairingLaws Example.contracts.e
  /-- The example's hashes are the spec's. -/
  hashes : HashesAgree Example.deployment
  /-- The code run meets the rest of `run_sound`'s hypotheses. -/
  runSound : RunSoundHypotheses Example.deployment Example.rent Example.contracts s₀ steps sₙ
  /-- The break case is not reached: no address collision occurs in the code run. A fact proved
      of this example, not an assumption: the theorems still allow collisions ("… or an address
      collision occurs"); this shows that the example reaches their real conclusion. -/
  noCollision : ¬ AddressCollision Example.deployment (proofsIn steps)
  /-- The program is initialized at the end. -/
  initialized : Initialized Example.deployment sₙ
  /-- `specRun` is the code run's spec run. -/
  isSpecRun : specRun.IsSpecRunOf Example.deployment Example.rent steps
  /-- The spec run has every kind of step. -/
  everyKindOfStep : EveryKindOfStep specRun
  /-- The spec run contains the listed cases that a spec run can show. -/
  cases : ExampleCases specRun wit
  /-- `wit` are circuit witnesses for its spec transactions. -/
  witnesses : specRun.WitnessesFor wit
  /-- The hash break cases are not reached: no hash break occurs in any spend. Like
      `noCollision`, a fact proved of this example, not an assumption. -/
  noBreak : ¬ Spec.BreakInSomeSpend specRun wit

/-- `CompletenessExample s tx sysvarRent`: in the chain state `s`, the `transact` instruction
    `tx`, with the `Rent` sysvar `sysvarRent`, meets every hypothesis of
    `transact_complete_except_L1_A0`, with no address collision, so the theorem reaches its real
    conclusion (the code accepts `tx`), not its break. -/
structure CompletenessExample (s : CodeModel.State) (tx : TransactTx)
    (sysvarRent : Option (Nat → U64)) : Prop where
  /-- It meets the theorem's own hypotheses. -/
  hyps : TransactCompleteHypotheses Example.deployment Example.rent Example.contracts tx
    sysvarRent s
  /-- It is not finding L1: its external amount is not zero. -/
  notL1 : tx.args.extAmount.val ≠ 0
  /-- It is not finding A0: its `proof_a` is not the 64 zero bytes. -/
  notA0 : tx.args.proof.proof_a.val ≠ List.replicate 64 0#u8
  /-- The break case is not reached: no address collision occurs. A fact proved of this example,
      not an assumption (as in `WitnessRunFacts.noCollision`). -/
  noCollision : ¬ AddressCollision Example.deployment {tx.args.proof}
  /-- The theorem's premise: the spec allows the transaction. For an implication, non-vacuity
      means exactly that its premise can hold. -/
  specAllows : SpecAllows (d := Example.deployment) Example.contracts Example.rent s tx

end

end Connection
