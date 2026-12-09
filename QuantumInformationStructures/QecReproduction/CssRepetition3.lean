module

public import Qatlib.Concepts.CodingDecoding.CssRecovery.CodingDecoding
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic

/-!
# Three-qubit repetition code with asymmetric distance

This file models the qpanda `make_repetition()` table as a CSS data object:

* `Hx` is the empty `0 × 3` matrix;
* `Hz` has the two adjacent Z checks `ZZI` and `IZZ`.

Thus the code has `n = 3`, `k = 1`, conservative symmetric distance `1`, and
directional distances `dX = 3` (the `XXX` representative) and `dZ = 1`
(the `ZII` representative).  The two directions are kept separate; this file
never claims a uniform distance of 3.

The certificate uses a three-row X-direction decoder table.  A single Z error
is a logical error, so the code is not a full single-Pauli corrector.
-/

@[expose] public section

open Qatlib.Concepts.CodingDecoding.CssTesters
open Qatlib.Concepts.CodingDecoding.CssTesters.CssCode
open Qatlib.Concepts.CodingDecoding.CssTesters.CodingDecoding
open Qatlib.Concepts.CodingDecoding.CssRecovery
open Matrix
open scoped ENNReal

namespace QecReproduction

def repRow (s : Finset (Fin 3)) : Fin 3 → ZMod 2 := fun j => if j ∈ s then 1 else 0

def repetitionHx : Matrix (Fin 0) (Fin 3) (ZMod 2) := 0

def repetitionHz : Matrix (Fin 2) (Fin 3) (ZMod 2) :=
  ![repRow ({0, 1} : Finset (Fin 3)), repRow ({1, 2} : Finset (Fin 3))]

/-- Source contract for `QecReproduction.repetition_compat` with the stated hypotheses. -/
theorem repetition_compat : repetitionHx * repetitionHzᵀ = 0 := by
  ext i j
  fin_cases i

def repetition3 : CssData (Fin 3) (Fin 0) (Fin 2) where
  hX := repetitionHx
  hZ := repetitionHz
  hcompat := repetition_compat

def repetitionXLogical : Fin 3 → ZMod 2 := repRow ({0, 1, 2} : Finset (Fin 3))
def repetitionZLogical : Fin 3 → ZMod 2 := repRow ({0} : Finset (Fin 3))

/-- Source contract for `QecReproduction.repetitionHz_XLogical` with the stated hypotheses. -/
lemma repetitionHz_XLogical : repetitionHz *ᵥ repetitionXLogical = 0 := by decide
/-- Source contract for `QecReproduction.repetitionHx_ZLogical` with the stated hypotheses. -/
lemma repetitionHx_ZLogical : repetitionHx *ᵥ repetitionZLogical = 0 := by
  simp [repetitionHx]
/-- Source contract for `QecReproduction.repetitionXLogical_weight` with the stated hypotheses. -/
lemma repetitionXLogical_weight : bitWeight repetitionXLogical = 3 := by decide
/-- Source contract for `QecReproduction.repetitionZLogical_weight` with the stated hypotheses. -/
lemma repetitionZLogical_weight : bitWeight repetitionZLogical = 1 := by decide

/-- Source contract for `QecReproduction.cssRepetition3_pauliWeight_zero_left` with the stated hypotheses. -/
lemma cssRepetition3_pauliWeight_zero_left {ι : Type*} [Fintype ι] [_decidableEqι : DecidableEq ι]
    (z : ι → ZMod 2) : pauliWeight (0 : ι → ZMod 2) z = bitWeight z := by
  simp [pauliWeight, bitWeight]

/-! ## Row ranks and encoded dimension -/

/-- Source contract for `QecReproduction.repetitionHx_rank` with the stated hypotheses. -/
lemma repetitionHx_rank : repetitionHx.rank = 0 := by
  apply le_antisymm
  · exact Matrix.rank_le_height repetitionHx
  · exact Nat.zero_le _

def repetitionHzCols : Fin 2 → Fin 3
  | 0 => 0 | 1 => 1

def repetitionHzSub : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  repetitionHz.submatrix id repetitionHzCols

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Source contract for `QecReproduction.repetitionHzSub_det` with the stated hypotheses. -/
lemma repetitionHzSub_det : repetitionHzSub.det ≠ 0 := by decide

/-- Source contract for `QecReproduction.repetitionHzSub_rank` with the stated hypotheses. -/
lemma repetitionHzSub_rank : repetitionHzSub.rank = 2 := by
  have hunit : IsUnit repetitionHzSub := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr repetitionHzSub_det
  calc
    repetitionHzSub.rank = Fintype.card (Fin 2) := Matrix.rank_of_isUnit _ hunit
    _ = 2 := by norm_num

/-- Source contract for `QecReproduction.repetitionHz_rank` with the stated hypotheses. -/
lemma repetitionHz_rank : repetitionHz.rank = 2 := by
  apply le_antisymm
  · exact Matrix.rank_le_height repetitionHz
  · have hle : repetitionHzSub.rank ≤ repetitionHz.rank := by
      simpa [repetitionHzSub] using
        Matrix.rank_submatrix_le repetitionHz id repetitionHzCols
    rwa [repetitionHzSub_rank] at hle

/-- Source contract for `QecReproduction.repetition3_encodedQubits` with the stated hypotheses. -/
lemma repetition3_encodedQubits : repetition3.encodedQubits = 1 := by
  unfold CssData.encodedQubits
  change 3 - repetitionHx.rank - repetitionHz.rank = 1
  rw [repetitionHx_rank, repetitionHz_rank]

/-! ## Generic finite-cssRepetition3_support helpers -/

def cssRepetition3_support {ι : Type*} [Fintype ι] [_decidableEqι : DecidableEq ι] (v : ι → ZMod 2) : Finset ι :=
  Finset.univ.filter (fun i => v i ≠ 0)

/-- Source contract for `QecReproduction.cssRepetition3_bitWeight_eq_support_card` with the stated hypotheses. -/
lemma cssRepetition3_bitWeight_eq_support_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → ZMod 2) : bitWeight v = (cssRepetition3_support v).card := rfl

/-- Source contract for `QecReproduction.cssRepetition3_zmod_eq_zero_or_one` with the stated hypotheses. -/
lemma cssRepetition3_zmod_eq_zero_or_one : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

/-- Source contract for `QecReproduction.cssRepetition3_low_weight_cases` with the stated hypotheses. -/
lemma cssRepetition3_low_weight_cases {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ι → ZMod 2) (hw : bitWeight z ≤ 2) :
    z = 0 ∨ (∃ i : ι, z = Pi.single i (1 : ZMod 2)) ∨
      (∃ i j : ι, i ≠ j ∧ z = Pi.single i (1 : ZMod 2) + Pi.single j (1 : ZMod 2)) := by
  classical
  have hcard : (cssRepetition3_support z).card ≤ 2 := by simpa [cssRepetition3_bitWeight_eq_support_card] using hw
  interval_cases h : (cssRepetition3_support z).card
  · left
    have hsupp : cssRepetition3_support z = ∅ := Finset.card_eq_zero.mp h
    funext i
    have hi : i ∉ cssRepetition3_support z := by simp [hsupp]
    have h0 : z i = 0 := by
      by_contra hne
      exact hi (by simp [cssRepetition3_support, hne])
    simpa using h0
  · right; left
    rcases Finset.card_eq_one.mp h with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    funext j
    by_cases hji : j = i
    · subst hji
      have hmem : j ∈ cssRepetition3_support z := by simp [hi]
      have hne : z j ≠ 0 := by simpa [cssRepetition3_support] using hmem
      rcases cssRepetition3_zmod_eq_zero_or_one (z j) with h0 | h1
      · exact (hne h0).elim
      · simp [h1]
    · have hnot : j ∉ cssRepetition3_support z := by simp [hi, hji]
      have h0 : z j = 0 := by
        by_contra hne
        exact hnot (by simp [cssRepetition3_support, hne])
      simp [hji, h0]
  · right; right
    rcases Finset.card_eq_two.mp h with ⟨i, j, hij, hsupp⟩
    refine ⟨i, j, hij, ?_⟩
    funext k
    by_cases hki : k = i
    · subst hki
      have hmem : k ∈ cssRepetition3_support z := by simp [hsupp]
      have hne : z k ≠ 0 := by simpa [cssRepetition3_support] using hmem
      rcases cssRepetition3_zmod_eq_zero_or_one (z k) with h0 | h1
      · exact (hne h0).elim
      · simp [h1, hij]
    · by_cases hkj : k = j
      · subst hkj
        have hmem : k ∈ cssRepetition3_support z := by simp [hsupp]
        have hne : z k ≠ 0 := by simpa [cssRepetition3_support] using hmem
        rcases cssRepetition3_zmod_eq_zero_or_one (z k) with h0 | h1
        · exact (hne h0).elim
        · simp [h1, hki]
      · have hnot : k ∉ cssRepetition3_support z := by simp [hsupp, hki, hkj]
        have h0 : z k = 0 := by
          by_contra hne
          exact hnot (by simp [cssRepetition3_support, hne])
        simp [hki, hkj, h0]

/-- Source contract for `QecReproduction.cssRepetition3_not_mem_range_of_separator` with the stated hypotheses. -/
lemma cssRepetition3_not_mem_range_of_separator {κ ι : Type*} [Fintype κ] [Fintype ι]
    (H : Matrix κ ι (ZMod 2)) (x l : ι → ZMod 2)
    (hHl : H *ᵥ l = 0) (hxl : x ⬝ᵥ l = 1) :
    x ∉ LinearMap.range (Matrix.mulVecLin Hᵀ) := by
  intro hx
  rcases hx with ⟨a, ha⟩
  have hxa0 : x = Matrix.vecMul a H := by simpa [Matrix.mulVecLin_apply] using ha.symm
  have hxa1 : Matrix.vecMul a H = Hᵀ *ᵥ a := by
    simpa using Matrix.vecMul_transpose Hᵀ a
  have hxa : x = Hᵀ *ᵥ a := hxa0.trans hxa1
  rw [hxa] at hxl
  have hcomm : (Hᵀ *ᵥ a) ⬝ᵥ l = l ⬝ᵥ (Hᵀ *ᵥ a) := by
    simp [dotProduct, mul_comm]
  rw [hcomm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hHl, zero_dotProduct] at hxl
  norm_num at hxl

/-! ## Directional distances

The symmetric `cssDistance` is the minimum of the X- and Z-directional
distances.  For the repetition code it is 1 because the Z representative
`ZII` has weight 1.  The X direction has distance 3.
-/

noncomputable def cssXDistance {ι κX κZ : Type*} [Fintype ι] [Fintype κX] [_fintypeκZ : Fintype κZ]
    [_decidableEqι : DecidableEq ι] (c : CssData ι κX κZ) : ℕ∞ :=
  sInf {w : ℕ∞ | ∃ x : ι → ZMod 2,
    c.hZ *ᵥ x = 0 ∧ x ∉ LinearMap.range (Matrix.mulVecLin c.hXᵀ) ∧
      (bitWeight x : ℕ∞) = w}

noncomputable def cssZDistance {ι κX κZ : Type*} [Fintype ι] [_fintypeκX : Fintype κX] [Fintype κZ]
    [_decidableEqι : DecidableEq ι] (c : CssData ι κX κZ) : ℕ∞ :=
  sInf {w : ℕ∞ | ∃ z : ι → ZMod 2,
    c.hX *ᵥ z = 0 ∧ z ∉ LinearMap.range (Matrix.mulVecLin c.hZᵀ) ∧
      (bitWeight z : ℕ∞) = w}

/-- Source contract for `QecReproduction.repetitionXLogical_not_mem_Hx` with the stated hypotheses. -/
lemma repetitionXLogical_not_mem_Hx :
    repetitionXLogical ∉ LinearMap.range (Matrix.mulVecLin repetitionHxᵀ) := by
  intro h
  have hzero : repetitionXLogical = 0 := by
    simpa [repetitionHx] using h
  have hne : repetitionXLogical ≠ 0 := by decide
  exact hne hzero

/-- Source contract for `QecReproduction.repetitionZLogical_not_mem_Hz` with the stated hypotheses. -/
lemma repetitionZLogical_not_mem_Hz :
    repetitionZLogical ∉ LinearMap.range (Matrix.mulVecLin repetitionHzᵀ) :=
  cssRepetition3_not_mem_range_of_separator repetitionHz repetitionZLogical repetitionXLogical
    repetitionHz_XLogical (by decide)

/-- Source contract for `QecReproduction.repetition_no_x_logical_of_low_weight` with the stated hypotheses. -/
lemma repetition_no_x_logical_of_low_weight (x : Fin 3 → ZMod 2)
    (hw : bitWeight x ≤ 2) (hx : repetitionHz *ᵥ x = 0)
    (hxout : x ∉ LinearMap.range (Matrix.mulVecLin repetitionHxᵀ)) : False := by
  rcases cssRepetition3_low_weight_cases x hw with rfl | ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩
  · exact hxout (zero_mem_range_mulVecLin repetitionHxᵀ)
  · exact (by decide : ∀ i : Fin 3,
      repetitionHz *ᵥ Pi.single i (1 : ZMod 2) ≠ 0) i hx
  · exact (by decide : ∀ i j : Fin 3, i ≠ j →
      repetitionHz *ᵥ (Pi.single i (1 : ZMod 2) + Pi.single j (1 : ZMod 2)) ≠ 0)
      i j hij hx

/-- Source contract for `QecReproduction.repetition3_cssXDistance_le_three` with the stated hypotheses. -/
lemma repetition3_cssXDistance_le_three : cssXDistance repetition3 ≤ 3 := by
  unfold cssXDistance
  apply sInf_le
  refine ⟨repetitionXLogical, repetitionHz_XLogical, repetitionXLogical_not_mem_Hx, ?_⟩
  exact_mod_cast repetitionXLogical_weight

/-- Source contract for `QecReproduction.repetition3_cssXDistance_ge_three` with the stated hypotheses. -/
lemma repetition3_cssXDistance_ge_three : 3 ≤ cssXDistance repetition3 := by
  unfold cssXDistance
  apply le_sInf
  rintro w ⟨x, hx, hxout, hw⟩
  rw [← hw]
  by_contra h
  have hlt : bitWeight x < 3 := by exact_mod_cast (not_le.mp h)
  have hle : bitWeight x ≤ 2 := by omega
  exact repetition_no_x_logical_of_low_weight x hle hx hxout

/-- Source contract for `QecReproduction.repetition3_cssXDistance_eq_three` with the stated hypotheses. -/
theorem repetition3_cssXDistance_eq_three : cssXDistance repetition3 = 3 :=
  le_antisymm repetition3_cssXDistance_le_three repetition3_cssXDistance_ge_three

/-- Source contract for `QecReproduction.repetition3_cssZDistance_le_one` with the stated hypotheses. -/
lemma repetition3_cssZDistance_le_one : cssZDistance repetition3 ≤ 1 := by
  unfold cssZDistance
  apply sInf_le
  refine ⟨repetitionZLogical, repetitionHx_ZLogical, repetitionZLogical_not_mem_Hz, ?_⟩
  exact_mod_cast repetitionZLogical_weight

/-- Source contract for `QecReproduction.repetition3_cssZDistance_ge_one` with the stated hypotheses. -/
lemma repetition3_cssZDistance_ge_one : 1 ≤ cssZDistance repetition3 := by
  unfold cssZDistance
  apply le_sInf
  rintro w ⟨z, _hz, hzout, hw⟩
  rw [← hw]
  have hz0 : z ≠ 0 := by
    intro h0
    subst h0
    exact hzout (zero_mem_range_mulVecLin repetitionHzᵀ)
  have hp : 0 < bitWeight z := bitWeight_pos_of_ne_zero hz0
  exact_mod_cast Nat.succ_le_of_lt hp

/-- Source contract for `QecReproduction.repetition3_cssZDistance_eq_one` with the stated hypotheses. -/
theorem repetition3_cssZDistance_eq_one : cssZDistance repetition3 = 1 :=
  le_antisymm repetition3_cssZDistance_le_one repetition3_cssZDistance_ge_one

/-- Source contract for `QecReproduction.repetition3_cssDistance_le_one` with the stated hypotheses. -/
lemma repetition3_cssDistance_le_one : cssDistance repetition3 ≤ 1 := by
  rw [cssDistance_eq_logical]
  apply sInf_le
  refine ⟨0, repetitionZLogical, ?_, ?_, ?_, ?_⟩
  · simp [repetition3, repetitionHx]
  · simp
  · intro h
    exact repetitionZLogical_not_mem_Hz h.2
  · rw [cssRepetition3_pauliWeight_zero_left, repetitionZLogical_weight]
    norm_num

/-- Source contract for `QecReproduction.repetition3_cssDistance_eq_one` with the stated hypotheses. -/
theorem repetition3_cssDistance_eq_one : cssDistance repetition3 = 1 :=
  le_antisymm repetition3_cssDistance_le_one (one_le_cssDistance repetition3)

end QecReproduction
