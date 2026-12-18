/-
Definitions used in the Groth16 verifier proofs (Proofs/Groth16.lean).
-/
import PrivacyCash.Model.Bn254
import PrivacyCash.Model.Field
import PrivacyCash.Model.Crypto
open Aeneas Aeneas.Std Result

namespace PrivacyCash.Proofs.Groth16
open zkcash_core PrivacyCash.Model

/-- Byte `j` of `out` after copying the first `i` bytes of `bytes` to offset `off`. -/
def copied (out : Std.Array U8 768#usize) (off : Nat) (bytes : List U8) (i j : Nat) : U8 :=
  if off ≤ j ∧ j < off + i then bytes[j - off]! else out.val[j]!

/-- Bytes read as a big-endian number. -/
def bn (l : List U8) : Nat := l.foldl (fun acc x => acc * 256 + x.val) 0

section
variable {G1 G2 GT : Type} [AddCommGroup G1] [CommMonoid GT] {s : AltBn128}
  (C : AltBn128Contracts s G1 G2 GT)

/-- The point the key's `j`-th IC entry decodes to (0 if it does not; the
    lemmas below also show it decodes). -/
def ic (vk : groth16.VerifyingKey) (j : Nat) : G1 := (C.decodeG1 (vk.vk_ic.val[j]!)).getD 0

/-- The public inputs as the program reads them: big-endian integers. -/
def k (pub : Std.Array (Std.Array U8 32#usize) 7#usize) (j : Nat) : Nat := beNatOf (pub.val[j]!)

/-- `vk_x` after the first `i` inputs. -/
def vkx (vk : groth16.VerifyingKey) (pub : Std.Array (Std.Array U8 32#usize) 7#usize) (i : Nat) : G1 :=
  ic C vk 0 + ∑ j ∈ Finset.range i, k pub j • ic C vk (j + 1)

/-- `vk_x` for a proof: `IC₀ + Σ kⱼ · ICⱼ₊₁` over its seven public inputs,
    read big-endian, in circuit order. -/
def vkxOf (vk : groth16.VerifyingKey) (proof : transact.Proof) : G1 :=
  ic C vk 0 + ∑ j ∈ Finset.range 7, beNatOf ((publicInputs proof)[j]!) • ic C vk (j + 1)

end

/-- **Hypothesis (Groth16 soundness for key `vk`, per execution):** every proof
    in `proofs` whose public inputs are below r and whose points satisfy the
    Groth16 equation for `vk` proves the circuit's statement `stmt` about its
    public inputs. -/
def Groth16EquationSound {G1 G2 GT : Type} [AddCommGroup G1] [CommMonoid GT] {s : AltBn128}
    (C : AltBn128Contracts s G1 G2 GT) (vk : groth16.VerifyingKey)
    (stmt : List (Std.Array U8 32#usize) → Prop) (proofs : Set transact.Proof) : Prop :=
  ∀ p ∈ proofs, ∀ (A Cp α : G1) (B β γ δ : G2),
    (∀ j, j < 7 → beNatOf ((publicInputs p)[j]!) < bn254ScalarModulus) →
    C.decodeG1 p.proof_a = some A → C.decodeG2 p.proof_b = some B →
    C.decodeG1 p.proof_c = some Cp →
    C.decodeG1 vk.vk_alpha_g1 = some α → C.decodeG2 vk.vk_beta_g2 = some β →
    C.decodeG2 vk.vk_gamme_g2 = some γ → C.decodeG2 vk.vk_delta_g2 = some δ →
    C.e (-A) B * C.e (vkxOf C vk p) γ * C.e Cp δ * C.e α β = 1 →
    stmt (publicInputs p)

end PrivacyCash.Proofs.Groth16
