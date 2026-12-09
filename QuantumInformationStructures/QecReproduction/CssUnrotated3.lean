module

public import Qatlib.Concepts.CodingDecoding.CssRecovery.CodingDecoding
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic

@[expose] public section

open Qatlib.Concepts.CodingDecoding.CssTesters
open Qatlib.Concepts.CodingDecoding.CssTesters.CssCode
open Qatlib.Concepts.CodingDecoding.CssTesters.CodingDecoding
open Qatlib.Concepts.CodingDecoding.CssRecovery
open Matrix
open scoped ENNReal

namespace QecReproduction

def cssUnrotated3_x0 : Finset (Fin 13) := {0, 5, 3}
def cssUnrotated3_x1 : Finset (Fin 13) := {1, 6, 3, 4}
def cssUnrotated3_x2 : Finset (Fin 13) := {2, 7, 4}
def cssUnrotated3_x3 : Finset (Fin 13) := {5, 10, 8}
def x4 : Finset (Fin 13) := {6, 11, 8, 9}
def x5 : Finset (Fin 13) := {7, 12, 9}

def cssUnrotated3_z0 : Finset (Fin 13) := {3, 0, 1}
def cssUnrotated3_z1 : Finset (Fin 13) := {4, 1, 2}
def cssUnrotated3_z2 : Finset (Fin 13) := {3, 8, 5, 6}
def cssUnrotated3_z3 : Finset (Fin 13) := {4, 9, 6, 7}
def z4 : Finset (Fin 13) := {8, 10, 11}
def z5 : Finset (Fin 13) := {9, 11, 12}

def unrotatedrow (s : Finset (Fin 13)) : Fin 13 → ZMod 2 := fun j => if j ∈ s then 1 else 0

def unrotatedHx : Matrix (Fin 6) (Fin 13) (ZMod 2) :=
  ![unrotatedrow cssUnrotated3_x0, unrotatedrow cssUnrotated3_x1, unrotatedrow cssUnrotated3_x2, unrotatedrow cssUnrotated3_x3, unrotatedrow x4, unrotatedrow x5]

def unrotatedHz : Matrix (Fin 6) (Fin 13) (ZMod 2) :=
  ![unrotatedrow cssUnrotated3_z0, unrotatedrow cssUnrotated3_z1, unrotatedrow cssUnrotated3_z2, unrotatedrow cssUnrotated3_z3, unrotatedrow z4, unrotatedrow z5]

/-- Source contract for `QecReproduction.unrotated_compat` with the stated hypotheses. -/
theorem unrotated_compat : unrotatedHx * unrotatedHzᵀ = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

def unrotatedHxCols : Fin 6 → Fin 13
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 5 | 4 => 6 | 5 => 7

def unrotatedHzCols : Fin 6 → Fin 13
  | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 4 | 4 => 8 | 5 => 9

def unrotatedHxSub : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  unrotatedHx.submatrix id unrotatedHxCols

def unrotatedHzSub : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  unrotatedHz.submatrix id unrotatedHzCols

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Source contract for `QecReproduction.unrotatedHxSub_det` with the stated hypotheses. -/
lemma unrotatedHxSub_det : unrotatedHxSub.det ≠ 0 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Source contract for `QecReproduction.unrotatedHzSub_det` with the stated hypotheses. -/
lemma unrotatedHzSub_det : unrotatedHzSub.det ≠ 0 := by decide

/-- Source contract for `QecReproduction.unrotatedHxSub_rank` with the stated hypotheses. -/
lemma unrotatedHxSub_rank : unrotatedHxSub.rank = 6 := by
  have hunit : IsUnit unrotatedHxSub := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr unrotatedHxSub_det
  calc
    unrotatedHxSub.rank = Fintype.card (Fin 6) := Matrix.rank_of_isUnit _ hunit
    _ = 6 := by norm_num

/-- Source contract for `QecReproduction.unrotatedHx_rank` with the stated hypotheses. -/
lemma unrotatedHx_rank : unrotatedHx.rank = 6 := by
  apply le_antisymm
  · exact Matrix.rank_le_height unrotatedHx
  · have hle : unrotatedHxSub.rank ≤ unrotatedHx.rank := by
      simpa [unrotatedHxSub] using Matrix.rank_submatrix_le unrotatedHx id unrotatedHxCols
    rwa [unrotatedHxSub_rank] at hle

/-- Source contract for `QecReproduction.unrotatedHzSub_rank` with the stated hypotheses. -/
lemma unrotatedHzSub_rank : unrotatedHzSub.rank = 6 := by
  have hunit : IsUnit unrotatedHzSub := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr unrotatedHzSub_det
  calc
    unrotatedHzSub.rank = Fintype.card (Fin 6) := Matrix.rank_of_isUnit _ hunit
    _ = 6 := by norm_num

/-- Source contract for `QecReproduction.unrotatedHz_rank` with the stated hypotheses. -/
lemma unrotatedHz_rank : unrotatedHz.rank = 6 := by
  apply le_antisymm
  · exact Matrix.rank_le_height unrotatedHz
  · have hle : unrotatedHzSub.rank ≤ unrotatedHz.rank := by
      simpa [unrotatedHzSub] using Matrix.rank_submatrix_le unrotatedHz id unrotatedHzCols
    rwa [unrotatedHzSub_rank] at hle

def unrotated3 : CssData (Fin 13) (Fin 6) (Fin 6) where
  hX := unrotatedHx
  hZ := unrotatedHz
  hcompat := unrotated_compat

/-- Source contract for `QecReproduction.unrotated3_encodedQubits` with the stated hypotheses. -/
lemma unrotated3_encodedQubits : unrotated3.encodedQubits = 1 := by
  unfold CssData.encodedQubits
  change 13 - unrotatedHx.rank - unrotatedHz.rank = 1
  rw [unrotatedHx_rank, unrotatedHz_rank]

def cssUnrotated3_support {ι : Type*} [Fintype ι] [_decidableEqι : DecidableEq ι] (v : ι → ZMod 2) : Finset ι :=
  Finset.univ.filter (fun i => v i ≠ 0)

/-- Source contract for `QecReproduction.cssUnrotated3_bitWeight_eq_support_card` with the stated hypotheses. -/
lemma cssUnrotated3_bitWeight_eq_support_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → ZMod 2) : bitWeight v = (cssUnrotated3_support v).card := rfl

/-- Source contract for `QecReproduction.cssUnrotated3_zmod_eq_zero_or_one` with the stated hypotheses. -/
lemma cssUnrotated3_zmod_eq_zero_or_one : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

/-- Source contract for `QecReproduction.cssUnrotated3_low_weight_cases` with the stated hypotheses. -/
lemma cssUnrotated3_low_weight_cases {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ι → ZMod 2) (hw : bitWeight z ≤ 2) :
    z = 0 ∨ (∃ i : ι, z = Pi.single i (1 : ZMod 2)) ∨
      (∃ i j : ι, i ≠ j ∧ z = Pi.single i (1 : ZMod 2) + Pi.single j (1 : ZMod 2)) := by
  classical
  have hcard : (cssUnrotated3_support z).card ≤ 2 := by simpa [cssUnrotated3_bitWeight_eq_support_card] using hw
  interval_cases h : (cssUnrotated3_support z).card
  · left
    have hsupp : cssUnrotated3_support z = ∅ := Finset.card_eq_zero.mp h
    funext i
    have hi : i ∉ cssUnrotated3_support z := by simp [hsupp]
    have h0 : z i = 0 := by
      by_contra hne
      exact hi (by simp [cssUnrotated3_support, hne])
    simpa using h0
  · right; left
    rcases Finset.card_eq_one.mp h with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    funext j
    by_cases hji : j = i
    · subst hji
      have hmem : j ∈ cssUnrotated3_support z := by simp [hi]
      have hne : z j ≠ 0 := by simpa [cssUnrotated3_support] using hmem
      rcases cssUnrotated3_zmod_eq_zero_or_one (z j) with h0 | h1
      · exact (hne h0).elim
      · simp [h1]
    · have hnot : j ∉ cssUnrotated3_support z := by simp [hi, hji]
      have h0 : z j = 0 := by
        by_contra hne
        exact hnot (by simp [cssUnrotated3_support, hne])
      simp [hji, h0]
  · right; right
    rcases Finset.card_eq_two.mp h with ⟨i, j, hij, hsupp⟩
    refine ⟨i, j, hij, ?_⟩
    funext k
    by_cases hki : k = i
    · subst hki
      have hmem : k ∈ cssUnrotated3_support z := by simp [hsupp]
      have hne : z k ≠ 0 := by simpa [cssUnrotated3_support] using hmem
      rcases cssUnrotated3_zmod_eq_zero_or_one (z k) with h0 | h1
      · exact (hne h0).elim
      · simp [h1, hij]
    · by_cases hkj : k = j
      · subst hkj
        have hmem : k ∈ cssUnrotated3_support z := by simp [hsupp]
        have hne : z k ≠ 0 := by simpa [cssUnrotated3_support] using hmem
        rcases cssUnrotated3_zmod_eq_zero_or_one (z k) with h0 | h1
        · exact (hne h0).elim
        · simp [h1, hki]
      · have hnot : k ∉ cssUnrotated3_support z := by simp [hsupp, hki, hkj]
        have h0 : z k = 0 := by
          by_contra hne
          exact hnot (by simp [cssUnrotated3_support, hne])
        simp [hki, hkj, h0]

/-- Source contract for `QecReproduction.cssUnrotated3_not_mem_range_of_separator` with the stated hypotheses. -/
lemma cssUnrotated3_not_mem_range_of_separator {κ ι : Type*} [Fintype κ] [Fintype ι]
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

/-- Source contract for `QecReproduction.cssUnrotated3_cssDistance_ge_three_of_low_weight` with the stated hypotheses. -/
lemma cssUnrotated3_cssDistance_ge_three_of_low_weight {ι κX κZ : Type*} [Fintype ι] [Fintype κX]
    [Fintype κZ] (c : CssData ι κX κZ)
    (hZ : ∀ z : ι → ZMod 2, c.hX *ᵥ z = 0 → bitWeight z ≤ 2 →
      z ∈ LinearMap.range (Matrix.mulVecLin c.hZᵀ))
    (hX : ∀ x : ι → ZMod 2, c.hZ *ᵥ x = 0 → bitWeight x ≤ 2 →
      x ∈ LinearMap.range (Matrix.mulVecLin c.hXᵀ)) :
    3 ≤ cssDistance c := by
  unfold cssDistance
  apply le_min
  · apply le_sInf
    rintro w ⟨z, hz, hzout, hw⟩
    rw [← hw]
    by_contra h
    have hlt : bitWeight z < 3 := by exact_mod_cast (not_le.mp h)
    have hle : bitWeight z ≤ 2 := by omega
    exact hzout (hZ z hz hle)
  · apply le_sInf
    rintro w ⟨x, hx, hxout, hw⟩
    rw [← hw]
    by_contra h
    have hlt : bitWeight x < 3 := by exact_mod_cast (not_le.mp h)
    have hle : bitWeight x ≤ 2 := by omega
    exact hxout (hX x hx hle)



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Source contract for `QecReproduction.unrotated_Hz_stab_of_low_weight` with the stated hypotheses. -/
lemma unrotated_Hz_stab_of_low_weight (z : Fin 13 → ZMod 2)
    (hw : bitWeight z ≤ 2) (hz : unrotatedHx *ᵥ z = 0) :
    ∃ a : Fin 6 → ZMod 2, unrotatedHzᵀ *ᵥ a = z := by
  rcases cssUnrotated3_low_weight_cases z hw with rfl | ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩
  · exact ⟨0, by simp⟩
  · exact (by decide : ∀ i : Fin 13,
      unrotatedHx *ᵥ (Pi.single i (1 : ZMod 2)) = 0 →
      ∃ a : Fin 6 → ZMod 2, unrotatedHzᵀ *ᵥ a = Pi.single i (1 : ZMod 2)) i hz
  · exact (by decide : ∀ i j : Fin 13, i ≠ j →
      unrotatedHx *ᵥ (Pi.single i (1 : ZMod 2) + Pi.single j (1 : ZMod 2)) = 0 →
      ∃ a : Fin 6 → ZMod 2, unrotatedHzᵀ *ᵥ a =
        Pi.single i (1 : ZMod 2) + Pi.single j (1 : ZMod 2)) i j hij hz

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Source contract for `QecReproduction.unrotated_Hx_stab_of_low_weight` with the stated hypotheses. -/
lemma unrotated_Hx_stab_of_low_weight (x : Fin 13 → ZMod 2)
    (hw : bitWeight x ≤ 2) (hx : unrotatedHz *ᵥ x = 0) :
    ∃ a : Fin 6 → ZMod 2, unrotatedHxᵀ *ᵥ a = x := by
  rcases cssUnrotated3_low_weight_cases x hw with rfl | ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩
  · exact ⟨0, by simp⟩
  · exact (by decide : ∀ i : Fin 13,
      unrotatedHz *ᵥ (Pi.single i (1 : ZMod 2)) = 0 →
      ∃ a : Fin 6 → ZMod 2, unrotatedHxᵀ *ᵥ a = Pi.single i (1 : ZMod 2)) i hx
  · exact (by decide : ∀ i j : Fin 13, i ≠ j →
      unrotatedHz *ᵥ (Pi.single i (1 : ZMod 2) + Pi.single j (1 : ZMod 2)) = 0 →
      ∃ a : Fin 6 → ZMod 2, unrotatedHxᵀ *ᵥ a =
        Pi.single i (1 : ZMod 2) + Pi.single j (1 : ZMod 2)) i j hij hx

def unrotatedXLogical : Fin 13 → ZMod 2 := unrotatedrow ({0, 1, 2} : Finset (Fin 13))
def unrotatedZLogical : Fin 13 → ZMod 2 := unrotatedrow ({0, 5, 10} : Finset (Fin 13))

/-- Source contract for `QecReproduction.unrotatedXLogical_Hz` with the stated hypotheses. -/
lemma unrotatedXLogical_Hz : unrotatedHz *ᵥ unrotatedXLogical = 0 := by decide
/-- Source contract for `QecReproduction.unrotatedZLogical_Hx` with the stated hypotheses. -/
lemma unrotatedZLogical_Hx : unrotatedHx *ᵥ unrotatedZLogical = 0 := by decide
/-- Source contract for `QecReproduction.unrotatedXLogical_not_mem` with the stated hypotheses. -/
lemma unrotatedXLogical_not_mem : unrotatedXLogical ∉ LinearMap.range (Matrix.mulVecLin unrotatedHxᵀ) :=
  cssUnrotated3_not_mem_range_of_separator unrotatedHx unrotatedXLogical unrotatedZLogical unrotatedZLogical_Hx (by decide)

/-- Source contract for `QecReproduction.unrotated3_cssDistance_eq_three` with the stated hypotheses. -/
lemma unrotated3_cssDistance_eq_three : cssDistance unrotated3 = 3 := by
  apply le_antisymm
  · rw [cssDistance_eq_logical]
    apply sInf_le
    refine ⟨unrotatedXLogical, 0, by simp, unrotatedXLogical_Hz, ?_, ?_⟩
    · intro h; exact unrotatedXLogical_not_mem h.1
    · decide
  · exact cssUnrotated3_cssDistance_ge_three_of_low_weight unrotated3
      (fun z hz hw => by
        rcases unrotated_Hz_stab_of_low_weight z hw hz with ⟨a, ha⟩
        refine ⟨a, ?_⟩
        have hvec : a ᵥ* unrotatedHz = unrotatedHzᵀ *ᵥ a := by
          simpa using Matrix.vecMul_transpose unrotatedHzᵀ a
        simpa [Matrix.mulVecLin_apply, unrotated3] using hvec.trans ha)
      (fun x hx hw => by
        rcases unrotated_Hx_stab_of_low_weight x hw hx with ⟨a, ha⟩
        refine ⟨a, ?_⟩
        have hvec : a ᵥ* unrotatedHx = unrotatedHxᵀ *ᵥ a := by
          simpa using Matrix.vecMul_transpose unrotatedHxᵀ a
        simpa [Matrix.mulVecLin_apply, unrotated3] using hvec.trans ha)

/-- Source contract for `QecReproduction.unrotated3_correctsUpTo_one` with the stated hypotheses. -/
theorem unrotated3_correctsUpTo_one : CorrectsUpTo (clause1Prog unrotated3) 1 := by
  apply clause1Prog_correctsUpTo
  rw [unrotated3_cssDistance_eq_three]
  norm_num

/-- Source contract for `QecReproduction.unrotated3_minimumWeightSound` with the stated hypotheses. -/
theorem unrotated3_minimumWeightSound : MinimumWeightSound (clause1Prog unrotated3) :=
  clause1Prog_minimumWeightSound unrotated3

end QecReproduction
