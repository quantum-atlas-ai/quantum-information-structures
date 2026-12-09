module

/-
# Finite real Pauli action and all Shor9 stabilizer eigenvalues

This file defines the nine-bit indexing and real single-qubit `X`/`Z` action,
proves the flip/sign lemmas, and establishes the 8-dimensional GHZ-block facts:

* `Z_i Z_j` fixes `blockPlus` and `blockMinus`;
* the three-fold block action `blockX3` fixes `blockPlus` and negates
  `blockMinus`;
* `blockX3At b` applies that action to one tensor factor.

The eight Shor9 generators are assembled as `stabilizerOp`.  All eight are
proved to have eigenvalue `+1` on both encoded states:
`shor0_stabilizer_eigen` and `shor1_stabilizer_eigen`.  The six Z-type
generators use the block Z lemmas; the two X-type generators act on two
three-qubit blocks, and the two minus signs cancel.

The model is real, so the Y operator is not defined.  No syndrome projection,
state-vector correction, or circuit-level protocol is claimed.
-/

public import QuantumInformationStructures.QecReproduction.Shor9EncodedStates
public import QuantumInformationStructures.Concepts.QecReproduction.PauliSymplectic

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

namespace QecReproduction
namespace Shor9PauliAction
open Shor9EncodedStates

def bits3 (i : Fin 8) : Bool × Bool × Bool :=
  (decide (i.val % 2 = 1),
   decide ((i.val / 2) % 2 = 1),
   decide (i.val / 4 = 1))

/-- Source contract for `QecReproduction.Shor9PauliAction.idx3_bits3` with the stated hypotheses. -/
lemma idx3_bits3 (i : Fin 8) : idx3 (bits3 i).1 (bits3 i).2.1 (bits3 i).2.2 = i := by
  fin_cases i <;> rfl

/-- Source contract for `QecReproduction.Shor9PauliAction.bits3_idx3` with the stated hypotheses. -/
lemma bits3_idx3 (a b c : Bool) : bits3 (idx3 a b c) = (a, b, c) := by
  cases a <;> cases b <;> cases c <;> rfl

def idxToBits (i : Fin 512) : Fin 9 → Bool :=
  let p := triEquiv.symm i
  let a := bits3 p.1.1
  let b := bits3 p.1.2
  let c := bits3 p.2
  fun q => ![c.1, c.2.1, c.2.2, b.1, b.2.1, b.2.2, a.1, a.2.1, a.2.2] q

def bitsToIdx (b : Fin 9 → Bool) : Fin 512 :=
  idx512 (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7) (b 8)

/-- Source contract for `QecReproduction.Shor9PauliAction.idxToBits_bitsToIdx` with the stated hypotheses. -/
lemma idxToBits_bitsToIdx (b : Fin 9 → Bool) :
    idxToBits (bitsToIdx b) = b := by
  funext q
  fin_cases q <;> simp [idxToBits, bitsToIdx, idx512_eq_triEquiv, triEquiv, bits3_idx3]

/-- Source contract for `QecReproduction.Shor9PauliAction.bitsToIdx_idxToBits` with the stated hypotheses. -/
lemma bitsToIdx_idxToBits (i : Fin 512) :
    bitsToIdx (idxToBits i) = i := by
  fin_cases i <;> rfl

def bit (q : Fin 9) (i : Fin 512) : Bool := idxToBits i q

def flipBit (q : Fin 9) (i : Fin 512) : Fin 512 :=
  bitsToIdx (Function.update (idxToBits i) q (!idxToBits i q))

/-- Source contract for `QecReproduction.Shor9PauliAction.idxToBits_flipBit` with the stated hypotheses. -/
lemma idxToBits_flipBit (q : Fin 9) (i : Fin 512) :
    idxToBits (flipBit q i) =
      Function.update (idxToBits i) q (!idxToBits i q) := by
  rw [flipBit, idxToBits_bitsToIdx]

/-- Source contract for `QecReproduction.Shor9PauliAction.flipBit_involutive` with the stated hypotheses. -/
lemma flipBit_involutive (q : Fin 9) (i : Fin 512) :
    flipBit q (flipBit q i) = i := by
  rw [flipBit, idxToBits_flipBit]
  simp [Function.update_idem, bitsToIdx_idxToBits]

def zSign (q : Fin 9) (i : Fin 512) : ℝ :=
  if bit q i then -1 else 1

/-- Source contract for `QecReproduction.Shor9PauliAction.zSign_sq` with the stated hypotheses. -/
lemma zSign_sq (q : Fin 9) (i : Fin 512) : zSign q i * zSign q i = 1 := by
  unfold zSign
  by_cases h : bit q i <;> simp [h]

/-- Source contract for `QecReproduction.Shor9PauliAction.zSign_flip_same` with the stated hypotheses. -/
lemma zSign_flip_same (q : Fin 9) (i : Fin 512) :
    zSign q (flipBit q i) = - zSign q i := by
  unfold zSign bit
  rw [idxToBits_flipBit]
  simp only [Function.update_apply, if_true]
  by_cases h : idxToBits i q <;> simp [h]

/-- Source contract for `QecReproduction.Shor9PauliAction.zSign_flip_other` with the stated hypotheses. -/
lemma zSign_flip_other (q q' : Fin 9) (h : q ≠ q') (i : Fin 512) :
    zSign q (flipBit q' i) = zSign q i := by
  unfold zSign bit
  rw [idxToBits_flipBit]
  simp [Function.update_of_ne h]

def Xop (q : Fin 9) (v : Fin 512 → ℝ) : Fin 512 → ℝ :=
  fun i => v (flipBit q i)

def Zop (q : Fin 9) (v : Fin 512 → ℝ) : Fin 512 → ℝ :=
  fun i => zSign q i * v i

/-- Source contract for `QecReproduction.Shor9PauliAction.Xop_involutive` with the stated hypotheses. -/
lemma Xop_involutive (q : Fin 9) (v : Fin 512 → ℝ) :
    Xop q (Xop q v) = v := by
  funext i
  simp [Xop, flipBit_involutive]

/-- Source contract for `QecReproduction.Shor9PauliAction.Zop_involutive` with the stated hypotheses. -/
lemma Zop_involutive (q : Fin 9) (v : Fin 512 → ℝ) :
    Zop q (Zop q v) = v := by
  funext i
  simp [Zop]
  rw [show zSign q i * (zSign q i * v i) = (zSign q i * zSign q i) * v i by ring]
  rw [zSign_sq]
  simp

/-- Source contract for `QecReproduction.Shor9PauliAction.Xop_Zop_same` with the stated hypotheses. -/
lemma Xop_Zop_same (q : Fin 9) (v : Fin 512 → ℝ) :
    Xop q (Zop q v) = fun i => - (Zop q (Xop q v) i) := by
  funext i
  simp [Xop, Zop, zSign_flip_same]

/-- Source contract for `QecReproduction.Shor9PauliAction.Xop_Zop_comm` with the stated hypotheses. -/
lemma Xop_Zop_comm (q q' : Fin 9) (h : q ≠ q') (v : Fin 512 → ℝ) :
    Xop q (Zop q' v) = Zop q' (Xop q v) := by
  funext i
  change zSign q' (flipBit q i) * v (flipBit q i) =
    zSign q' i * v (flipBit q i)
  rw [zSign_flip_other q' q h.symm]

end Shor9PauliAction
end QecReproduction

namespace QecReproduction
namespace Shor9PauliAction
open Shor9EncodedStates

def bit3 (q : Fin 3) (i : Fin 8) : Bool :=
  if q = 0 then (bits3 i).1
  else if q = 1 then (bits3 i).2.1
  else (bits3 i).2.2

def flip3 (q : Fin 3) (i : Fin 8) : Fin 8 :=
  idx3
    (if q = 0 then !(bits3 i).1 else (bits3 i).1)
    (if q = 1 then !(bits3 i).2.1 else (bits3 i).2.1)
    (if q = 2 then !(bits3 i).2.2 else (bits3 i).2.2)

def zSign3 (q : Fin 3) (i : Fin 8) : ℝ :=
  if bit3 q i then -1 else 1

def Zop8 (q : Fin 3) (v : Fin 8 → ℝ) : Fin 8 → ℝ :=
  fun i => zSign3 q i * v i

def Xop8 (q : Fin 3) (v : Fin 8 → ℝ) : Fin 8 → ℝ :=
  fun i => v (flip3 q i)

/-- Source contract for `QecReproduction.Shor9PauliAction.Zop8_Zop8_blockPlus` with the stated hypotheses. -/
lemma Zop8_Zop8_blockPlus (q r : Fin 3) :
    Zop8 q (Zop8 r blockPlus) = blockPlus := by
  funext i
  fin_cases i <;> fin_cases q <;> fin_cases r <;>
    simp [Zop8, zSign3, bit3, blockPlus, idx3, bits3, bitVal]

/-- Source contract for `QecReproduction.Shor9PauliAction.Zop8_Zop8_blockMinus` with the stated hypotheses. -/
lemma Zop8_Zop8_blockMinus (q r : Fin 3) :
    Zop8 q (Zop8 r blockMinus) = blockMinus := by
  funext i
  fin_cases i <;> fin_cases q <;> fin_cases r <;>
    simp [Zop8, zSign3, bit3, blockMinus, idx3, bits3, bitVal]

def Xblock (v : Fin 8 → ℝ) : Fin 8 → ℝ :=
  Xop8 0 (Xop8 1 (Xop8 2 v))

/-- Source contract for `QecReproduction.Shor9PauliAction.Xblock_blockPlus` with the stated hypotheses. -/
lemma Xblock_blockPlus : Xblock blockPlus = blockPlus := by
  funext i
  fin_cases i <;> simp [Xblock, Xop8, flip3, bits3, bits3_idx3, idx3, bitVal, blockPlus]

/-- Source contract for `QecReproduction.Shor9PauliAction.Xblock_blockMinus` with the stated hypotheses. -/
lemma Xblock_blockMinus : Xblock blockMinus = - blockMinus := by
  funext i
  fin_cases i <;> simp [Xblock, Xop8, flip3, bits3, bits3_idx3, idx3, bitVal, blockMinus]

end Shor9PauliAction
end QecReproduction

namespace QecReproduction
namespace Shor9PauliAction
open Shor9EncodedStates

def lowQ (q : Fin 3) : Fin 9 := ⟨q.val, by omega⟩

/-- Source contract for `QecReproduction.Shor9PauliAction.zSign_low` with the stated hypotheses. -/
lemma zSign_low (q : Fin 3) (i : Fin 512) :
    zSign (lowQ q) i = zSign3 q (triEquiv.symm i).2 := by
  unfold zSign zSign3 bit bit3 idxToBits
  fin_cases q <;> simp [lowQ, bits3]

end Shor9PauliAction
end QecReproduction

namespace QecReproduction
namespace Shor9PauliAction
open Shor9EncodedStates

def midQ (q : Fin 3) : Fin 9 := ⟨q.val + 3, by omega⟩
def highQ (q : Fin 3) : Fin 9 := ⟨q.val + 6, by omega⟩

/-- Source contract for `QecReproduction.Shor9PauliAction.zSign_mid` with the stated hypotheses. -/
lemma zSign_mid (q : Fin 3) (i : Fin 512) :
    zSign (midQ q) i = zSign3 q (triEquiv.symm i).1.2 := by
  unfold zSign zSign3 bit bit3 idxToBits
  fin_cases q <;> simp [midQ, bits3]

/-- Source contract for `QecReproduction.Shor9PauliAction.zSign_high` with the stated hypotheses. -/
lemma zSign_high (q : Fin 3) (i : Fin 512) :
    zSign (highQ q) i = zSign3 q (triEquiv.symm i).1.1 := by
  unfold zSign zSign3 bit bit3 idxToBits
  fin_cases q <;> simp [highQ, bits3]

/-- Source contract for `QecReproduction.Shor9PauliAction.tensor3_Z_low` with the stated hypotheses. -/
lemma tensor3_Z_low (q : Fin 3) (v1 v2 v3 : Fin 8 → ℝ) :
    Zop (lowQ q) (tensor3 v1 v2 v3) = tensor3 (Zop8 q v1) v2 v3 := by
  funext i
  unfold Zop tensor3 Zop8
  rw [zSign_low]
  ring

/-- Source contract for `QecReproduction.Shor9PauliAction.tensor3_Z_mid` with the stated hypotheses. -/
lemma tensor3_Z_mid (q : Fin 3) (v1 v2 v3 : Fin 8 → ℝ) :
    Zop (midQ q) (tensor3 v1 v2 v3) = tensor3 v1 (Zop8 q v2) v3 := by
  funext i
  unfold Zop tensor3 Zop8
  rw [zSign_mid]
  ring

/-- Source contract for `QecReproduction.Shor9PauliAction.tensor3_Z_high` with the stated hypotheses. -/
lemma tensor3_Z_high (q : Fin 3) (v1 v2 v3 : Fin 8 → ℝ) :
    Zop (highQ q) (tensor3 v1 v2 v3) = tensor3 v1 v2 (Zop8 q v3) := by
  funext i
  unfold Zop tensor3 Zop8
  rw [zSign_high]
  ring

end Shor9PauliAction
end QecReproduction

namespace QecReproduction
namespace Shor9PauliAction
open Shor9EncodedStates

/-- Source contract for `QecReproduction.Shor9PauliAction.shor0_Z_low` with the stated hypotheses. -/
lemma shor0_Z_low (q r : Fin 3) :
    Zop (lowQ q) (Zop (lowQ r) shor0) = shor0 := by
  unfold shor0
  rw [tensor3_Z_low (q:=r), tensor3_Z_low (q:=q), Zop8_Zop8_blockPlus]

/-- Source contract for `QecReproduction.Shor9PauliAction.shor1_Z_low` with the stated hypotheses. -/
lemma shor1_Z_low (q r : Fin 3) :
    Zop (lowQ q) (Zop (lowQ r) shor1) = shor1 := by
  unfold shor1
  rw [tensor3_Z_low (q:=r), tensor3_Z_low (q:=q), Zop8_Zop8_blockMinus]

/-- Source contract for `QecReproduction.Shor9PauliAction.shor0_Z_mid` with the stated hypotheses. -/
lemma shor0_Z_mid (q r : Fin 3) :
    Zop (midQ q) (Zop (midQ r) shor0) = shor0 := by
  unfold shor0
  rw [tensor3_Z_mid (q:=r), tensor3_Z_mid (q:=q), Zop8_Zop8_blockPlus]

/-- Source contract for `QecReproduction.Shor9PauliAction.shor1_Z_mid` with the stated hypotheses. -/
lemma shor1_Z_mid (q r : Fin 3) :
    Zop (midQ q) (Zop (midQ r) shor1) = shor1 := by
  unfold shor1
  rw [tensor3_Z_mid (q:=r), tensor3_Z_mid (q:=q), Zop8_Zop8_blockMinus]

/-- Source contract for `QecReproduction.Shor9PauliAction.shor0_Z_high` with the stated hypotheses. -/
lemma shor0_Z_high (q r : Fin 3) :
    Zop (highQ q) (Zop (highQ r) shor0) = shor0 := by
  unfold shor0
  rw [tensor3_Z_high (q:=r), tensor3_Z_high (q:=q), Zop8_Zop8_blockPlus]

/-- Source contract for `QecReproduction.Shor9PauliAction.shor1_Z_high` with the stated hypotheses. -/
lemma shor1_Z_high (q r : Fin 3) :
    Zop (highQ q) (Zop (highQ r) shor1) = shor1 := by
  unfold shor1
  rw [tensor3_Z_high (q:=r), tensor3_Z_high (q:=q), Zop8_Zop8_blockMinus]

end Shor9PauliAction
end QecReproduction

namespace QecReproduction
namespace Shor9PauliAction
open Shor9EncodedStates

def XblockLow (v : Fin 512 → ℝ) : Fin 512 → ℝ :=
  Xop (lowQ 0) (Xop (lowQ 1) (Xop (lowQ 2) v))
def XblockMid (v : Fin 512 → ℝ) : Fin 512 → ℝ :=
  Xop (midQ 0) (Xop (midQ 1) (Xop (midQ 2) v))
def XblockHigh (v : Fin 512 → ℝ) : Fin 512 → ℝ :=
  Xop (highQ 0) (Xop (highQ 1) (Xop (highQ 2) v))

def flipBits3 (i : Fin 8) : Fin 8 :=
  let b := bits3 i
  idx3 (!b.1) (!b.2.1) (!b.2.2)

def blockX3 (v : Fin 8 → ℝ) : Fin 8 → ℝ :=
  fun i => v (flipBits3 i)

/-- Source contract for `QecReproduction.Shor9PauliAction.blockX3_plus` with the stated hypotheses. -/
lemma blockX3_plus : blockX3 blockPlus = blockPlus := by
  funext i
  fin_cases i <;> simp [blockX3, flipBits3, bits3, idx3, blockPlus, bitVal]

/-- Source contract for `QecReproduction.Shor9PauliAction.blockX3_minus` with the stated hypotheses. -/
lemma blockX3_minus : blockX3 blockMinus = - blockMinus := by
  funext i
  fin_cases i <;> simp [blockX3, flipBits3, bits3, idx3, blockMinus, bitVal]

def blockFlipAt (b : Fin 3) (p : ((Fin 8 × Fin 8) × Fin 8)) :
    ((Fin 8 × Fin 8) × Fin 8) :=
  if b = 0 then (p.1, flipBits3 p.2)
  else if b = 1 then ((p.1.1, flipBits3 p.1.2), p.2)
  else ((flipBits3 p.1.1, p.1.2), p.2)

def blockX3At (b : Fin 3) (v : Fin 512 → ℝ) : Fin 512 → ℝ :=
  fun i => v (triEquiv (blockFlipAt b (triEquiv.symm i)))

/-- Source contract for `QecReproduction.Shor9PauliAction.blockX3At_neg` with the stated hypotheses. -/
lemma blockX3At_neg (b : Fin 3) (v : Fin 512 → ℝ) :
    blockX3At b (-v) = - blockX3At b v := by
  funext i
  simp [blockX3At]

/-- Source contract for `QecReproduction.Shor9PauliAction.blockX3At_tensor0` with the stated hypotheses. -/
lemma blockX3At_tensor0 (v1 v2 v3 : Fin 8 → ℝ) :
    blockX3At 0 (tensor3 v1 v2 v3) = tensor3 (blockX3 v1) v2 v3 := by
  funext i
  simp [blockX3At, blockFlipAt, tensor3, blockX3, Equiv.symm_apply_apply]

/-- Source contract for `QecReproduction.Shor9PauliAction.blockX3At_tensor1` with the stated hypotheses. -/
lemma blockX3At_tensor1 (v1 v2 v3 : Fin 8 → ℝ) :
    blockX3At 1 (tensor3 v1 v2 v3) = tensor3 v1 (blockX3 v2) v3 := by
  funext i
  simp [blockX3At, blockFlipAt, tensor3, blockX3, Equiv.symm_apply_apply]

/-- Source contract for `QecReproduction.Shor9PauliAction.blockX3At_tensor2` with the stated hypotheses. -/
lemma blockX3At_tensor2 (v1 v2 v3 : Fin 8 → ℝ) :
    blockX3At 2 (tensor3 v1 v2 v3) = tensor3 v1 v2 (blockX3 v3) := by
  funext i
  simp [blockX3At, blockFlipAt, tensor3, blockX3, Equiv.symm_apply_apply]

/-- Source contract for `QecReproduction.Shor9PauliAction.blockX3At_shor0` with the stated hypotheses. -/
lemma blockX3At_shor0 (b : Fin 3) : blockX3At b shor0 = shor0 := by
  fin_cases b <;> simp [shor0, blockX3At_tensor0, blockX3At_tensor1,
    blockX3At_tensor2, blockX3_plus]

/-- Source contract for `QecReproduction.Shor9PauliAction.tensor3_neg0` with the stated hypotheses. -/
lemma tensor3_neg0 (v1 v2 v3 : Fin 8 → ℝ) :
    tensor3 (-v1) v2 v3 = - tensor3 v1 v2 v3 := by
  funext i
  simp [tensor3]

/-- Source contract for `QecReproduction.Shor9PauliAction.tensor3_neg1` with the stated hypotheses. -/
lemma tensor3_neg1 (v1 v2 v3 : Fin 8 → ℝ) :
    tensor3 v1 (-v2) v3 = - tensor3 v1 v2 v3 := by
  funext i
  simp [tensor3]

/-- Source contract for `QecReproduction.Shor9PauliAction.tensor3_neg2` with the stated hypotheses. -/
lemma tensor3_neg2 (v1 v2 v3 : Fin 8 → ℝ) :
    tensor3 v1 v2 (-v3) = - tensor3 v1 v2 v3 := by
  funext i
  simp [tensor3]

/-- Source contract for `QecReproduction.Shor9PauliAction.blockX3At_shor1` with the stated hypotheses. -/
lemma blockX3At_shor1 (b : Fin 3) : blockX3At b shor1 = - shor1 := by
  fin_cases b <;> simp [shor1, blockX3At_tensor0, blockX3At_tensor1,
    blockX3At_tensor2, blockX3_minus, tensor3_neg0, tensor3_neg1, tensor3_neg2]

def op0 : (Fin 512 → ℝ) → (Fin 512 → ℝ) := fun v => Zop (lowQ 0) (Zop (lowQ 1) v)
def op1 : (Fin 512 → ℝ) → (Fin 512 → ℝ) := fun v => Zop (lowQ 1) (Zop (lowQ 2) v)
def op2 : (Fin 512 → ℝ) → (Fin 512 → ℝ) := fun v => Zop (midQ 0) (Zop (midQ 1) v)
def op3 : (Fin 512 → ℝ) → (Fin 512 → ℝ) := fun v => Zop (midQ 1) (Zop (midQ 2) v)
def op4 : (Fin 512 → ℝ) → (Fin 512 → ℝ) := fun v => Zop (highQ 0) (Zop (highQ 1) v)
def op5 : (Fin 512 → ℝ) → (Fin 512 → ℝ) := fun v => Zop (highQ 1) (Zop (highQ 2) v)
def op6 : (Fin 512 → ℝ) → (Fin 512 → ℝ) := fun v => blockX3At 0 (blockX3At 1 v)
def op7 : (Fin 512 → ℝ) → (Fin 512 → ℝ) := fun v => blockX3At 1 (blockX3At 2 v)

def stabilizerOp : Fin 8 → (Fin 512 → ℝ) → (Fin 512 → ℝ) :=
  fun g =>
    if g = 0 then op0
    else if g = 1 then op1
    else if g = 2 then op2
    else if g = 3 then op3
    else if g = 4 then op4
    else if g = 5 then op5
    else if g = 6 then op6
    else op7

/-- Source contract for `QecReproduction.Shor9PauliAction.op6_shor0` with the stated hypotheses. -/
lemma op6_shor0 : op6 shor0 = shor0 := by
  unfold op6
  rw [blockX3At_shor0 1]
  exact blockX3At_shor0 0

/-- Source contract for `QecReproduction.Shor9PauliAction.op7_shor0` with the stated hypotheses. -/
lemma op7_shor0 : op7 shor0 = shor0 := by
  unfold op7
  rw [blockX3At_shor0 2]
  exact blockX3At_shor0 1

/-- Source contract for `QecReproduction.Shor9PauliAction.op6_shor1` with the stated hypotheses. -/
lemma op6_shor1 : op6 shor1 = shor1 := by
  unfold op6
  rw [blockX3At_shor1 1, blockX3At_neg, blockX3At_shor1 0]
  simp

/-- Source contract for `QecReproduction.Shor9PauliAction.op7_shor1` with the stated hypotheses. -/
lemma op7_shor1 : op7 shor1 = shor1 := by
  unfold op7
  rw [blockX3At_shor1 2, blockX3At_neg, blockX3At_shor1 1]
  simp

/-- Source contract for `QecReproduction.Shor9PauliAction.stabilizerOp_z_shor0` with the stated hypotheses. -/
theorem stabilizerOp_z_shor0 (g : Fin 6) :
    stabilizerOp (Fin.castAdd 2 g) shor0 = shor0 := by
  fin_cases g <;>
    simp [stabilizerOp, op0, op1, op2, op3, op4, op5,
      shor0_Z_low, shor0_Z_mid, shor0_Z_high]

/-- Source contract for `QecReproduction.Shor9PauliAction.stabilizerOp_z_shor1` with the stated hypotheses. -/
theorem stabilizerOp_z_shor1 (g : Fin 6) :
    stabilizerOp (Fin.castAdd 2 g) shor1 = shor1 := by
  fin_cases g <;>
    simp [stabilizerOp, op0, op1, op2, op3, op4, op5,
      shor1_Z_low, shor1_Z_mid, shor1_Z_high]

/-- Source contract for `QecReproduction.Shor9PauliAction.shor0_stabilizer_eigen` with the stated hypotheses. -/
theorem shor0_stabilizer_eigen (g : Fin 8) :
    stabilizerOp g shor0 = shor0 := by
  fin_cases g <;>
    simp [stabilizerOp, op0, op1, op2, op3, op4, op5, op6, op7,
      shor0_Z_low, shor0_Z_mid, shor0_Z_high,
      blockX3At_shor0]

/-- Source contract for `QecReproduction.Shor9PauliAction.shor1_stabilizer_eigen` with the stated hypotheses. -/
theorem shor1_stabilizer_eigen (g : Fin 8) :
    stabilizerOp g shor1 = shor1 := by
  fin_cases g <;>
    simp [stabilizerOp, op0, op1, op2, op3, op4, op5, op6, op7,
      shor1_Z_low, shor1_Z_mid, shor1_Z_high,
      blockX3At_shor1, blockX3At_neg]

end Shor9PauliAction
end QecReproduction
