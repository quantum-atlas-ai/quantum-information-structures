module

/-
# Shor9 single-block X factor and 512-dimensional orthogonality

This file aligns the global single-qubit `X` action with the three
8-dimensional GHZ blocks of the Shor nine-qubit state.  It proves:

* `blockX1` is the single-qubit X operator on one GHZ block, with involution
  and orthogonality to the plus/minus block states;
* `Xop_shor0_factor` and `Xop_shor1_factor` identify a global X error with a
  tensor product having one block acted on;
* `Xop_shor0_orthogonal` and `Xop_shor1_orthogonal`: the nine single-X error
  states are pairwise orthogonal;
* `Xop_corrects`: X errors are involutive on the encoded state.

This is a real-amplitude, X-error only statement.  Y errors need a complex
model; no syndrome projector, measurement circuit, or circuit-level correction
is claimed.
-/

public import QuantumInformationStructures.QecReproduction.Shor9PauliAction

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

namespace QecReproduction
namespace Shor9BlockFactor

open Shor9PauliAction
open Shor9EncodedStates
open PhaseFlipCircuit

/-- The single-qubit X operator on one 8-dimensional GHZ block. -/
def blockX1 (i : Fin 3) (v : Fin 8 → ℝ) : Fin 8 → ℝ :=
  fun idx => v (flip3 i idx)

lemma flip3_involutive (i : Fin 3) (idx : Fin 8) :
    flip3 i (flip3 i idx) = idx := by
  fin_cases i <;> fin_cases idx <;> rfl

lemma blockX1_involutive (i : Fin 3) (v : Fin 8 → ℝ) :
    blockX1 i (blockX1 i v) = v := by
  funext idx
  simp [blockX1, flip3_involutive]

lemma inner8_comm (u v : Fin 8 → ℝ) : inner8 u v = inner8 v u := by
  unfold inner8
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma blockX1_plus_orthogonal (i : Fin 3) :
    inner8 (blockX1 i blockPlus) blockPlus = 0 := by
  fin_cases i <;> simp [blockX1, flip3, bits3, idx3, bitVal, blockPlus,
    inner8, Fin.sum_univ_eight, s2_sq]

lemma blockX1_minus_orthogonal (i : Fin 3) :
    inner8 (blockX1 i blockMinus) blockMinus = 0 := by
  fin_cases i <;> simp [blockX1, flip3, bits3, idx3, bitVal, blockMinus,
    inner8, Fin.sum_univ_eight, s2_sq]

lemma blockX1_plus_plus_orthogonal (i j : Fin 3) (h : i ≠ j) :
    inner8 (blockX1 i blockPlus) (blockX1 j blockPlus) = 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [blockX1, flip3, bits3, idx3, bitVal, blockPlus, inner8,
      Fin.sum_univ_eight, s2_sq] <;> try contradiction

lemma blockX1_minus_minus_orthogonal (i j : Fin 3) (h : i ≠ j) :
    inner8 (blockX1 i blockMinus) (blockX1 j blockMinus) = 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [blockX1, flip3, bits3, idx3, bitVal, blockMinus, inner8,
      Fin.sum_univ_eight, s2_sq] <;> try contradiction

lemma blockPlus_Xop8_inner_symm (i : Fin 3) :
    inner8 blockPlus (blockX1 i blockPlus) = 0 := by
  rw [inner8_comm]
  exact blockX1_plus_orthogonal i

lemma blockMinus_Xop8_inner_symm (i : Fin 3) :
    inner8 blockMinus (blockX1 i blockMinus) = 0 := by
  rw [inner8_comm]
  exact blockX1_minus_orthogonal i

lemma blockX1_plus_minus_orthogonal (i j : Fin 3) :
    inner8 (blockX1 i blockPlus) (blockX1 j blockMinus) = 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [blockX1, flip3, bits3, idx3, bitVal, blockPlus, blockMinus,
      inner8, Fin.sum_univ_eight, s2_sq]

lemma triEquiv_symm_bitsToIdx (b : Fin 9 → Bool) :
    triEquiv.symm (bitsToIdx b) =
      (((idx3 (b 6) (b 7) (b 8), idx3 (b 3) (b 4) (b 5)),
        idx3 (b 0) (b 1) (b 2))) := by
  unfold bitsToIdx
  rw [idx512_eq_triEquiv]
  simp

lemma tensor3_apply (v1 v2 v3 : Fin 8 → ℝ) (i : Fin 512) :
    tensor3 v1 v2 v3 i =
      v3 (idx3 (idxToBits i 6) (idxToBits i 7) (idxToBits i 8)) *
      v2 (idx3 (idxToBits i 3) (idxToBits i 4) (idxToBits i 5)) *
      v1 (idx3 (idxToBits i 0) (idxToBits i 1) (idxToBits i 2)) := by
  unfold tensor3
  have hb : bitsToIdx (idxToBits i) = i := bitsToIdx_idxToBits i
  rw [← hb, triEquiv_symm_bitsToIdx, hb]

lemma idx3_update_low (i : Fin 3) (b : Fin 9 → Bool) :
    idx3 (Function.update b (lowQ i) (!b (lowQ i)) 0)
        (Function.update b (lowQ i) (!b (lowQ i)) 1)
        (Function.update b (lowQ i) (!b (lowQ i)) 2) =
      flip3 i (idx3 (b 0) (b 1) (b 2)) := by
  fin_cases i <;> cases h0 : b 0 <;> cases h1 : b 1 <;> cases h2 : b 2 <;>
    simp [lowQ, flip3, idx3, bits3, bitVal, Function.update, h0, h1, h2]

lemma idx3_update_mid (i : Fin 3) (b : Fin 9 → Bool) :
    idx3 (Function.update b (midQ i) (!b (midQ i)) 3)
        (Function.update b (midQ i) (!b (midQ i)) 4)
        (Function.update b (midQ i) (!b (midQ i)) 5) =
      flip3 i (idx3 (b 3) (b 4) (b 5)) := by
  fin_cases i <;> cases h3 : b 3 <;> cases h4 : b 4 <;> cases h5 : b 5 <;>
    simp [midQ, flip3, idx3, bits3, bitVal, Function.update, h3, h4, h5]

lemma idx3_update_high (i : Fin 3) (b : Fin 9 → Bool) :
    idx3 (Function.update b (highQ i) (!b (highQ i)) 6)
        (Function.update b (highQ i) (!b (highQ i)) 7)
        (Function.update b (highQ i) (!b (highQ i)) 8) =
      flip3 i (idx3 (b 6) (b 7) (b 8)) := by
  fin_cases i <;> cases h6 : b 6 <;> cases h7 : b 7 <;> cases h8 : b 8 <;>
    simp [highQ, flip3, idx3, bits3, bitVal, Function.update, h6, h7, h8]

lemma tensor3_X_low (i : Fin 3) (v1 v2 v3 : Fin 8 → ℝ) :
    Xop (lowQ i) (tensor3 v1 v2 v3) =
      tensor3 (blockX1 i v1) v2 v3 := by
  funext idx
  fin_cases i <;>
    change tensor3 v1 v2 v3 (flipBit (lowQ _) idx) =
      tensor3 (fun x => v1 (flip3 _ x)) v2 v3 idx
  all_goals
    rw [tensor3_apply, tensor3_apply]
    simp only [idxToBits_flipBit]
    rw [idx3_update_low]
    simp [lowQ, Function.update]

lemma tensor3_X_mid (i : Fin 3) (v1 v2 v3 : Fin 8 → ℝ) :
    Xop (midQ i) (tensor3 v1 v2 v3) =
      tensor3 v1 (blockX1 i v2) v3 := by
  funext idx
  fin_cases i <;>
    change tensor3 v1 v2 v3 (flipBit (midQ _) idx) =
      tensor3 v1 (fun x => v2 (flip3 _ x)) v3 idx
  all_goals
    rw [tensor3_apply, tensor3_apply]
    simp only [idxToBits_flipBit]
    rw [idx3_update_mid]
    simp [midQ, Function.update]

lemma tensor3_X_high (i : Fin 3) (v1 v2 v3 : Fin 8 → ℝ) :
    Xop (highQ i) (tensor3 v1 v2 v3) =
      tensor3 v1 v2 (blockX1 i v3) := by
  funext idx
  fin_cases i <;>
    change tensor3 v1 v2 v3 (flipBit (highQ _) idx) =
      tensor3 v1 v2 (fun x => v3 (flip3 _ x)) idx
  all_goals
    rw [tensor3_apply, tensor3_apply]
    simp only [idxToBits_flipBit]
    rw [idx3_update_high]
    simp [highQ, Function.update]

def posInBlock (q : Fin 9) : Fin 3 :=
  ⟨q.val % 3, by omega⟩

lemma Xop_shor0_low (i : Fin 3) :
    Xop (lowQ i) shor0 = tensor3 (blockX1 i blockPlus) blockPlus blockPlus := by
  unfold shor0
  rw [tensor3_X_low]

lemma Xop_shor0_mid (i : Fin 3) :
    Xop (midQ i) shor0 = tensor3 blockPlus (blockX1 i blockPlus) blockPlus := by
  unfold shor0
  rw [tensor3_X_mid]

lemma Xop_shor0_high (i : Fin 3) :
    Xop (highQ i) shor0 = tensor3 blockPlus blockPlus (blockX1 i blockPlus) := by
  unfold shor0
  rw [tensor3_X_high]

lemma Xop_shor1_low (i : Fin 3) :
    Xop (lowQ i) shor1 = tensor3 (blockX1 i blockMinus) blockMinus blockMinus := by
  unfold shor1
  rw [tensor3_X_low]

lemma Xop_shor1_mid (i : Fin 3) :
    Xop (midQ i) shor1 = tensor3 blockMinus (blockX1 i blockMinus) blockMinus := by
  unfold shor1
  rw [tensor3_X_mid]

lemma Xop_shor1_high (i : Fin 3) :
    Xop (highQ i) shor1 = tensor3 blockMinus blockMinus (blockX1 i blockMinus) := by
  unfold shor1
  rw [tensor3_X_high]

/-- A global X error on `shor0` is a tensor product with one block flipped. -/
theorem Xop_shor0_factor (q : Fin 9) :
    Xop q shor0 =
      if q.val < 3 then tensor3 (blockX1 (posInBlock q) blockPlus) blockPlus blockPlus
      else if q.val < 6 then tensor3 blockPlus (blockX1 (posInBlock q) blockPlus) blockPlus
      else tensor3 blockPlus blockPlus (blockX1 (posInBlock q) blockPlus) := by
  fin_cases q
  · simpa [posInBlock, lowQ] using Xop_shor0_low 0
  · simpa [posInBlock, lowQ] using Xop_shor0_low 1
  · simpa [posInBlock, lowQ] using Xop_shor0_low 2
  · simpa [posInBlock, midQ] using Xop_shor0_mid 0
  · simpa [posInBlock, midQ] using Xop_shor0_mid 1
  · simpa [posInBlock, midQ] using Xop_shor0_mid 2
  · simpa [posInBlock, highQ] using Xop_shor0_high 0
  · simpa [posInBlock, highQ] using Xop_shor0_high 1
  · simpa [posInBlock, highQ] using Xop_shor0_high 2

/-- A global X error on `shor1` is a tensor product with one block flipped. -/
theorem Xop_shor1_factor (q : Fin 9) :
    Xop q shor1 =
      if q.val < 3 then tensor3 (blockX1 (posInBlock q) blockMinus) blockMinus blockMinus
      else if q.val < 6 then tensor3 blockMinus (blockX1 (posInBlock q) blockMinus) blockMinus
      else tensor3 blockMinus blockMinus (blockX1 (posInBlock q) blockMinus) := by
  fin_cases q
  · simpa [posInBlock, lowQ] using Xop_shor1_low 0
  · simpa [posInBlock, lowQ] using Xop_shor1_low 1
  · simpa [posInBlock, lowQ] using Xop_shor1_low 2
  · simpa [posInBlock, midQ] using Xop_shor1_mid 0
  · simpa [posInBlock, midQ] using Xop_shor1_mid 1
  · simpa [posInBlock, midQ] using Xop_shor1_mid 2
  · simpa [posInBlock, highQ] using Xop_shor1_high 0
  · simpa [posInBlock, highQ] using Xop_shor1_high 1
  · simpa [posInBlock, highQ] using Xop_shor1_high 2

lemma Xop_shor0_orthogonal (q q' : Fin 9) (h : q ≠ q') :
    inner512 (Xop q shor0) (Xop q' shor0) = 0 := by
  fin_cases q <;> fin_cases q' <;>
    simp [Xop_shor0_factor, posInBlock, tensor3_inner, blockX1_plus_orthogonal,
      blockPlus_Xop8_inner_symm, blockX1_plus_plus_orthogonal, inner8_comm] <;>
      try contradiction

lemma Xop_shor1_orthogonal (q q' : Fin 9) (h : q ≠ q') :
    inner512 (Xop q shor1) (Xop q' shor1) = 0 := by
  fin_cases q <;> fin_cases q' <;>
    simp [Xop_shor1_factor, posInBlock, tensor3_inner, blockX1_minus_orthogonal,
      blockMinus_Xop8_inner_symm, blockX1_minus_minus_orthogonal, inner8_comm] <;>
      try contradiction

/-- A single X error is corrected by applying the same X again. -/
theorem Xop_corrects (q : Fin 9) : Xop q (Xop q shor0) = shor0 := by
  simpa using Xop_involutive q shor0

lemma Xop_shor1_corrects (q : Fin 9) : Xop q (Xop q shor1) = shor1 := by
  simpa using Xop_involutive q shor1

end Shor9BlockFactor
end QecReproduction
