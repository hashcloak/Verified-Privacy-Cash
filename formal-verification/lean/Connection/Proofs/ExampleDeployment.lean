import Connection.Proofs.ExampleHashes
open Aeneas Aeneas.Std Result PrivacyCash.Model

/-! # An example deployment (not for review)

A deliberately insecure example, used only to show that hypotheses can hold together
(non-vacuity) and to build counterexamples: `G1 = G2 = GT = Unit`, every pairing is 1, Poseidon
is the linear hash of `Proofs/ExampleHashes.lean`, SHA-256 is the sum of the input's bytes. The G1
decoding is the real one (`syscallDecodeG1`); the syscalls answer exactly when their G1 points
decode. `Connection/NonVacuityStatements.lean` lists what is fake and what is proved or assumed
for the real system. -/

namespace Connection.Example
open zkcash_core

def zeros32 : Std.Array U8 32#usize := Std.Array.repeat 32#usize 0#u8
/-- The pairing syscall's answer "the product is 1": the big-endian encoding of 1. -/
def one32 : Std.Array U8 32#usize :=
  Std.Array.make 32#usize (List.replicate 31 0#u8 ++ [1#u8]) (by simp)
def zeros64 : Std.Array U8 64#usize := Std.Array.repeat 64#usize 0#u8

theorem beNat_zeros32 : beNat zeros32 = 0 := by rfl
theorem toF_zeros32 : toF zeros32 = 0 := by simp only [toF_def, beNat_zeros32, Nat.cast_zero]
theorem canonical_zeros32 : Canonical zeros32 := by
  simp only [canonical_def, beNat_zeros32]; decide

theorem decode_zeros64 : syscallDecodeG1 zeros64 = some ⟨0, 0, true⟩ := by
  simp [syscallDecodeG1, zeros64, Std.Array.repeat_val]

/-! ## The syscalls -/

/-- The four G1 points of a pairing input decode. -/
def pairingG1Decode (input : Std.Array U8 768#usize) : Bool :=
  (syscallDecodeG1 (bytesAt input 0 64#usize (by simp))).isSome &&
  (syscallDecodeG1 (bytesAt input 192 64#usize (by simp))).isSome &&
  (syscallDecodeG1 (bytesAt input 384 64#usize (by simp))).isSome &&
  (syscallDecodeG1 (bytesAt input 576 64#usize (by simp))).isSome

/-- Example syscalls: they answer (with the identity, or 1) exactly when their G1 points decode. -/
def exAltBn : AltBn128 where
  multiplication input :=
    if (syscallDecodeG1 (bytesAt input 0 64#usize (by simp))).isSome then some zeros64 else none
  addition input :=
    if (syscallDecodeG1 (bytesAt input 0 64#usize (by simp))).isSome &&
       (syscallDecodeG1 (bytesAt input 64 64#usize (by simp))).isSome then some zeros64 else none
  pairing input := if pairingG1Decode input then some one32 else none

theorem isSome_map {α β : Type} {o : Option α} (f : α → β) (h : o.isSome = true) :
    o.map f = some (f (o.get h)) := by
  cases o with
  | none => simp at h
  | some x => rfl

def contracts : @AltBn128Contracts exAltBn Unit Unit Unit _ (@CommGroup.toCommMonoid Unit _) where
  e := fun _ _ => 1
  embed := fun _ => ()
  embed_neg := fun _ => rfl
  decodeG1 b := (syscallDecodeG1 b).map (fun _ => ())
  decodeG1_eq := fun _ => rfl
  decodeG2 := fun _ => some ()
  mul := by
    intro input out h
    simp only [exAltBn] at h
    split at h
    · rename_i hd
      obtain rfl := (Option.some.inj h)
      exact ⟨(), isSome_map _ hd, by rw [decode_zeros64]; rfl⟩
    · cases h
  add := by
    intro input out h
    simp only [exAltBn] at h
    split at h
    · rename_i hd
      simp only [Bool.and_eq_true] at hd
      obtain rfl := (Option.some.inj h)
      exact ⟨(), (), isSome_map _ hd.1, isSome_map _ hd.2, by rw [decode_zeros64]; rfl⟩
    · cases h
  pairing := by
    intro input out h _
    simp only [exAltBn] at h
    split at h
    · rename_i hd
      simp only [pairingG1Decode, Bool.and_eq_true] at hd
      exact ⟨(), (), (), (), (), (), (), (), isSome_map _ hd.1.1.1, rfl, isSome_map _ hd.1.1.2, rfl,
        isSome_map _ hd.1.2, rfl, isSome_map _ hd.2, rfl, rfl⟩
    · cases h

theorem exSyscalls : SyscallsSucceed contracts where
  mul := by
    intro input h
    refine ⟨zeros64, ?_⟩
    simp only [exAltBn]
    rw [if_pos]
    cases hd : syscallDecodeG1 (bytesAt input 0 64#usize (by simp)) with
    | none => exact absurd (by simp [g1At, contracts, hd]) h
    | some _ => rfl
  add := by
    intro input h1 h2
    refine ⟨zeros64, ?_⟩
    simp only [exAltBn]
    rw [if_pos]
    simp only [Bool.and_eq_true]
    constructor
    · cases hd : syscallDecodeG1 (bytesAt input 0 64#usize (by simp)) with
      | none => exact absurd (by simp [g1At, contracts, hd]) h1
      | some _ => rfl
    · cases hd : syscallDecodeG1 (bytesAt input 64 64#usize (by simp)) with
      | none => exact absurd (by simp [g1At, contracts, hd]) h2
      | some _ => rfl
  pairing := by
    intro input P₁ P₂ P₃ P₄ Q₁ Q₂ Q₃ Q₄ d1 _ d2 _ d3 _ d4 _
    refine ⟨one32, ?_, ?_⟩
    · simp only [exAltBn]
      rw [if_pos]
      simp only [pairingG1Decode, Bool.and_eq_true]
      simp only [g1At, contracts, Option.map_eq_some_iff] at d1 d2 d3 d4
      obtain ⟨_, h1, -⟩ := d1; obtain ⟨_, h2, -⟩ := d2
      obtain ⟨_, h3, -⟩ := d3; obtain ⟨_, h4, -⟩ := d4
      simp [h1, h2, h3, h4]
    · exact ⟨fun _ => rfl, fun _ => by decide⟩

theorem exLaws : PairingLaws contracts.e :=
  ⟨fun _ _ => rfl⟩

theorem exKey : KeyG2Decodes contracts := ⟨by simp [contracts], by simp [contracts], by simp [contracts]⟩

/-! The spec's groups, pairing and key for the example deployment, as the connection theorems fix
them (`syscallGroups`, `syscallPairing`, `programKey`), with the group structure of `Unit`. Used
as local instances by statements about the example. -/

section
@[reducible] def specGroups : Spec.Groups := syscallGroups contracts
attribute [local instance] specGroups
@[reducible] def specG1Group : AddCommGroup Spec.G1 := inferInstanceAs (AddCommGroup Unit)
attribute [local instance] specG1Group
@[reducible] def specG1Module : Module Spec.F Spec.G1 := inferInstanceAs (Module Spec.F Unit)
@[reducible] def specGTGroup : CommGroup Spec.GT := inferInstanceAs (CommGroup Unit)
attribute [local instance] specG1Module specGTGroup
@[reducible] def specPairing : Spec.Pairing := syscallPairing contracts
@[reducible] def specDeployment : Spec.Deployment := programDeployment contracts
end
/-! ## The deployment

Its hashes are those of `Proofs/ExampleHashes.lean`; its SHA-256 is the sum of the input's bytes,
as 32 bytes little-endian, in the code and in the spec. -/

/-- The sum of a byte string's bytes. -/
def byteSum (bs : Spec.Bytes) : ℕ := (bs.map BitVec.toNat).sum

/-- The example's SHA-256 of `bs`, as code bytes: `byteSum bs`, 32 bytes little-endian. -/
def shaBytes (bs : Spec.Bytes) : List U8 :=
  (List.range 32).map fun i => ⟨BitVec.ofNat 8 (byteSum bs >>> (8 * i))⟩

/-- The example's SHA-256: the sum of the input's bytes, as 32 bytes little-endian. -/
def exSha256 : ext_data.Sha256 Unit :=
  ⟨fun x => ok (Std.Array.make 32#usize (shaBytes (toBytes x.val)) (by simp [shaBytes]))⟩
@[reducible] def exCrypto : Crypto := ⟨exHasher, exSha256, exAltBn⟩

def pk (n : U8) : Pubkey := Std.Array.make 32#usize (n :: List.replicate 31 0#u8) (by simp)

/-- Example address derivation of the seeds: distinguishes the inputs the example run uses (length, the
    slot byte of the nullifier seeds, the last nullifier byte); marked 170 in byte 0 so it never is a
    `pk n`. -/
def exCPA (l : List U8) : Pubkey :=
  Std.Array.make 32#usize ([170#u8, ⟨BitVec.ofNat 8 l.length⟩, l.getD 9 0#u8, l.getD 41 0#u8] ++
    List.replicate 28 0#u8) (by simp)

/-- The admin key, `pk 2`: it initializes the pool and makes the admin changes. Users sign with
    other keys. -/
abbrev adminKey : Pubkey := pk 2#u8

def deployment : Deployment :=
  { programId := pk 100#u8, createProgramAddress := exCPA, canonicalBump := fun _ => 255#u8,
    crypto := exCrypto, adminPubkey := some adminKey }

/-- The spec's `sha256` matching the example's: the sum of the bytes, 32 bytes little-endian. -/
@[reducible] def specSha : Spec.Sha := ⟨fun bs => Spec.natToBytesLE 32 (byteSum bs)⟩

theorem toBytes_shaBytes (bs : Spec.Bytes) : toBytes (shaBytes bs) = Spec.natToBytesLE 32 (byteSum bs) := by
  simp [toBytes, shaBytes, Spec.natToBytesLE]

attribute [local instance] poseidon specSha

/-- The example's external data hash of a transaction: the sum of its serialized external data's
    bytes. -/
theorem ex_extDataHash (inputs : Spec.TxInputs) :
    Spec.externalDataHash inputs =
      ((byteSum (Spec.serealizeExternalData inputs) % 2 ^ 256 : ℕ) : Spec.F) := by
  unfold Spec.externalDataHash
  show ((Spec.natOfLE (Spec.natToBytesLE 32 _) : ℕ) : Spec.F) = _
  rw [Spec.natOfLE_natToBytesLE]

theorem exHashesAgree : HashesAgree deployment where
  poseidon := by
    intro a b h x y ha hb hh
    obtain rfl := (Result.ok_injective hh).symm
    obtain ⟨-, rfl⟩ := (toF?_eq_some_iff _ _).mp ha
    obtain ⟨-, rfl⟩ := (toF?_eq_some_iff _ _).mp hb
    show toF? (exHashPair a b) = some (Spec.PoseidonHashes.H2 (toF a) (toF b))
    rw [exHashPair, toF?_enc (Nat.mod_lt _ (by unfold bn254ScalarModulus; norm_num)), ex_H2,
      toF_def, toF_def]
    congr 1
    show (((beNat a + 2 * beNat b + 1) % Spec.p : ℕ) : Spec.F) = _
    rw [ZMod.natCast_mod]; push_cast; ring
  zeroBytes := ⟨exZ, rfl, fun i hi => by
    rw [exZ_get (by omega), toF?_enc (zNat_lt (by omega)), spec_Z]⟩
  sha256 := by
    intro x h hh
    obtain rfl := (Result.ok_injective hh).symm
    show toBytes (Std.Array.make 32#usize _ _).val = _
    rw [Std.Array.make_val]
    exact toBytes_shaBytes _

theorem exPoseidonSucceeds : PoseidonSucceeds exCrypto :=
  ⟨fun _ _ _ _ => ⟨_, rfl⟩⟩

/-! ## Helpers for the example transactions -/

def emptySlice : Slice U8 := Slice.from [] (by simp)

theorem pk_ne {m n : U8} (h : m ≠ n) : pk m ≠ pk n := by
  intro e
  have := congrArg (fun a : Pubkey => a.val[0]!) e
  simp [pk, Std.Array.make] at this
  exact h this


/-- The nullifier accounts' addresses the handler examples give the spec: the transaction's own
    two nullifier accounts. -/
def handlerAddr (a : TransactAccounts) : Fin 2 → Spec.Bytes → Spec.Pubkey :=
  fun i _ => toPubkey (![a.nullifier0, a.nullifier1] i)

/-- In a handler example, the new nullifier accounts are the transaction's own, so the spec's
    address checks are the accounts' distinctness. -/
theorem handlerAddr_facts
    (signers : List Pubkey) (a : TransactAccounts) (proof : transact.Proof) (ext : I64) (fee : U64)
    (out1 out2 : Slice U8) (s₁ : State) (v : U64) (tree : merkle_tree.MerkleTreeAccount)
    (config : admin.GlobalConfig) (accts : Finset Spec.Pubkey)
    (h01 : a.nullifier0 ≠ a.nullifier1) (h0p : a.nullifier0 ≠ a.treeTokenAccount)
    (h1p : a.nullifier1 ≠ a.treeTokenAccount) (hs0 : a.signer ≠ a.nullifier0)
    (hs1 : a.signer ≠ a.nullifier1) (hsp : a.signer ≠ a.treeTokenAccount)
    (h0t : a.nullifier0 ≠ a.treeAccount) (h0c : a.nullifier0 ≠ a.globalConfig)
    (h1t : a.nullifier1 ≠ a.treeAccount) (h1c : a.nullifier1 ≠ a.globalConfig)
    (hst : a.signer ≠ a.treeAccount) (hsc : a.signer ≠ a.globalConfig)
    (hacc : accts = ∅) :
    Spec.nullifierAccountsCreatable (handlerWorld a s₁ v tree config accts (handlerAddr a)).state
        (toInputs ⟨⟨signers⟩, a, ⟨proof, ext, fee, out1, out2⟩⟩) ∧
      Spec.signerNotPoolNotNullifiers (toInputs ⟨⟨signers⟩, a, ⟨proof, ext, fee, out1, out2⟩⟩)
        (handlerWorld a s₁ v tree config accts (handlerAddr a)).state := by
  have inj : ∀ {x y : Pubkey}, x ≠ y → toPubkey x ≠ toPubkey y := fun h e => h (toPubkey_inj e)
  subst hacc
  refine ⟨⟨inj h01, ?_, ?_⟩, ?_, inj hs0, inj hs1⟩
  · rintro (e | e | e | e)
    exacts [inj h0p e, Finset.notMem_empty _ e, inj h0t e, inj h0c e]
  · rintro (e | e | e | e)
    exacts [inj h1p e, Finset.notMem_empty _ e, inj h1t e, inj h1c e]
  · rintro (e | e | e | e)
    exacts [inj hsp e, Finset.notMem_empty _ e, inj hst e, inj hsc e]
theorem exFit : emptySlice.length + emptySlice.length + 120 ≤ Usize.max := by
  simp [emptySlice, Slice.length]; scalar_tac

/-! ## Counterexamples to the faithful handler-completeness statement -/

theorem ex_alpha_decodes : contracts.decodeG1 verifying_key.VERIFYING_KEY.vk_alpha_g1 = some () := by
  have h : (syscallDecodeG1 verifying_key.VERIFYING_KEY.vk_alpha_g1).isSome = true := key_alpha_decodes
  show (syscallDecodeG1 _).map _ = _
  rw [isSome_map _ h]

theorem ex_zeros_decodes : contracts.decodeG1 zeros64 = some () := by
  simp only [contracts, decode_zeros64]; rfl

/-- The spec's preconditions for the handler's view, with the groups' instances as parameters. -/
def HandlerPre (G1 G2 GT : Type) [AddCommGroup G1] [Module Spec.F G1] [Inhabited G2]
    [CommGroup GT] [Spec.PoseidonHashes] [Spec.Sha]
    (signers : List Pubkey) (c : Crypto) (C : AltBn128Contracts c.altBn128 G1 G2 GT)
    (a : TransactAccounts) (s₁ : State) (v : U64) (tree : merkle_tree.MerkleTreeAccount)
    (config : admin.GlobalConfig) (accts : Finset Spec.Pubkey)
    (addr : Fin 2 → Spec.Bytes → Spec.Pubkey) (proof : transact.Proof)
    (ext : I64) (fee : U64) (out1 out2 : Slice U8) : Prop :=
  @Spec.transactPreconditions _ (syscallGroups C) (inferInstanceAs (AddCommGroup G1))
    (inferInstanceAs (Module Spec.F G1))
    (inferInstanceAs (CommGroup GT))
    (syscallPairing C) (programDeployment C) (toInputs ⟨⟨signers⟩, a, ⟨proof, ext, fee, out1, out2⟩⟩)
    (handlerWorld a s₁ v tree config accts addr)

/-- The example deployment's primitives return a value on valid input. -/
theorem exSha256Succeeds : ∀ x, ∃ h, exSha256.hash x = ok h := fun _ => ⟨_, rfl⟩

theorem exCryptoSucceeds : CryptoSucceeds exCrypto contracts :=
  ⟨exPoseidonSucceeds, exSha256Succeeds, exSyscalls, exKey⟩

end Connection.Example
