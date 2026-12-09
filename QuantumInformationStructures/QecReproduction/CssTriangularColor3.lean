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

def cssTriangularColor3_x0 : Finset (Fin 7) := {0, 1, 2, 3}
def cssTriangularColor3_x1 : Finset (Fin 7) := {1, 2, 4, 5}
def cssTriangularColor3_x2 : Finset (Fin 7) := {2, 3, 5, 6}

def cssTriangularColor3_z0 : Finset (Fin 7) := {0, 1, 2, 3}
def cssTriangularColor3_z1 : Finset (Fin 7) := {1, 2, 4, 5}
def cssTriangularColor3_z2 : Finset (Fin 7) := {2, 3, 5, 6}

def colorrow (s : Finset (Fin 7)) : Fin 7 → ZMod 2 := fun j => if j ∈ s then 1 else 0

def colorHx : Matrix (Fin 3) (Fin 7) (ZMod 2) :=
  ![colorrow cssTriangularColor3_x0, colorrow cssTriangularColor3_x1, colorrow cssTriangularColor3_x2]

def colorHz : Matrix (Fin 3) (Fin 7) (ZMod 2) :=
  ![colorrow cssTriangularColor3_z0, colorrow cssTriangularColor3_z1, colorrow cssTriangularColor3_z2]

/-- Source contract for `QecReproduction.color_compat` with the stated hypotheses. -/
theorem color_compat : colorHx * colorHzᵀ = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

def colorHxCols : Fin 3 → Fin 7
  | 0 => 0 | 1 => 1 | 2 => 2

def colorHzCols : Fin 3 → Fin 7
  | 0 => 0 | 1 => 1 | 2 => 2

def colorHxSub : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  colorHx.submatrix id colorHxCols

def colorHzSub : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  colorHz.submatrix id colorHzCols

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Source contract for `QecReproduction.colorHxSub_det` with the stated hypotheses. -/
lemma colorHxSub_det : colorHxSub.det ≠ 0 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Source contract for `QecReproduction.colorHzSub_det` with the stated hypotheses. -/
lemma colorHzSub_det : colorHzSub.det ≠ 0 := by decide

/-- Source contract for `QecReproduction.colorHxSub_rank` with the stated hypotheses. -/
lemma colorHxSub_rank : colorHxSub.rank = 3 := by
  have hunit : IsUnit colorHxSub := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr colorHxSub_det
  calc
    colorHxSub.rank = Fintype.card (Fin 3) := Matrix.rank_of_isUnit _ hunit
    _ = 3 := by norm_num

/-- Source contract for `QecReproduction.colorHx_rank` with the stated hypotheses. -/
lemma colorHx_rank : colorHx.rank = 3 := by
  apply le_antisymm
  · exact Matrix.rank_le_height colorHx
  · have hle : colorHxSub.rank ≤ colorHx.rank := by
      simpa [colorHxSub] using Matrix.rank_submatrix_le colorHx id colorHxCols
    rwa [colorHxSub_rank] at hle

/-- Source contract for `QecReproduction.colorHzSub_rank` with the stated hypotheses. -/
lemma colorHzSub_rank : colorHzSub.rank = 3 := by
  have hunit : IsUnit colorHzSub := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr colorHzSub_det
  calc
    colorHzSub.rank = Fintype.card (Fin 3) := Matrix.rank_of_isUnit _ hunit
    _ = 3 := by norm_num

/-- Source contract for `QecReproduction.colorHz_rank` with the stated hypotheses. -/
lemma colorHz_rank : colorHz.rank = 3 := by
  apply le_antisymm
  · exact Matrix.rank_le_height colorHz
  · have hle : colorHzSub.rank ≤ colorHz.rank := by
      simpa [colorHzSub] using Matrix.rank_submatrix_le colorHz id colorHzCols
    rwa [colorHzSub_rank] at hle

def color3 : CssData (Fin 7) (Fin 3) (Fin 3) where
  hX := colorHx
  hZ := colorHz
  hcompat := color_compat

/-- Source contract for `QecReproduction.color3_encodedQubits` with the stated hypotheses. -/
lemma color3_encodedQubits : color3.encodedQubits = 1 := by
  unfold CssData.encodedQubits
  change 7 - colorHx.rank - colorHz.rank = 1
  rw [colorHx_rank, colorHz_rank]

def cssTriangularColor3_support {ι : Type*} [Fintype ι] [_decidableEqι : DecidableEq ι] (v : ι → ZMod 2) : Finset ι :=
  Finset.univ.filter (fun i => v i ≠ 0)

/-- Source contract for `QecReproduction.cssTriangularColor3_bitWeight_eq_support_card` with the stated hypotheses. -/
lemma cssTriangularColor3_bitWeight_eq_support_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → ZMod 2) : bitWeight v = (cssTriangularColor3_support v).card := rfl

/-- Source contract for `QecReproduction.cssTriangularColor3_zmod_eq_zero_or_one` with the stated hypotheses. -/
lemma cssTriangularColor3_zmod_eq_zero_or_one : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

/-- Source contract for `QecReproduction.cssTriangularColor3_low_weight_cases` with the stated hypotheses. -/
lemma cssTriangularColor3_low_weight_cases {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ι → ZMod 2) (hw : bitWeight z ≤ 2) :
    z = 0 ∨ (∃ i : ι, z = Pi.single i (1 : ZMod 2)) ∨
      (∃ i j : ι, i ≠ j ∧ z = Pi.single i (1 : ZMod 2) + Pi.single j (1 : ZMod 2)) := by
  classical
  have hcard : (cssTriangularColor3_support z).card ≤ 2 := by simpa [cssTriangularColor3_bitWeight_eq_support_card] using hw
  interval_cases h : (cssTriangularColor3_support z).card
  · left
    have hsupp : cssTriangularColor3_support z = ∅ := Finset.card_eq_zero.mp h
    funext i
    have hi : i ∉ cssTriangularColor3_support z := by simp [hsupp]
    have h0 : z i = 0 := by
      by_contra hne
      exact hi (by simp [cssTriangularColor3_support, hne])
    simpa using h0
  · right; left
    rcases Finset.card_eq_one.mp h with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    funext j
    by_cases hji : j = i
    · subst hji
      have hmem : j ∈ cssTriangularColor3_support z := by simp [hi]
      have hne : z j ≠ 0 := by simpa [cssTriangularColor3_support] using hmem
      rcases cssTriangularColor3_zmod_eq_zero_or_one (z j) with h0 | h1
      · exact (hne h0).elim
      · simp [h1]
    · have hnot : j ∉ cssTriangularColor3_support z := by simp [hi, hji]
      have h0 : z j = 0 := by
        by_contra hne
        exact hnot (by simp [cssTriangularColor3_support, hne])
      simp [hji, h0]
  · right; right
    rcases Finset.card_eq_two.mp h with ⟨i, j, hij, hsupp⟩
    refine ⟨i, j, hij, ?_⟩
    funext k
    by_cases hki : k = i
    · subst hki
      have hmem : k ∈ cssTriangularColor3_support z := by simp [hsupp]
      have hne : z k ≠ 0 := by simpa [cssTriangularColor3_support] using hmem
      rcases cssTriangularColor3_zmod_eq_zero_or_one (z k) with h0 | h1
      · exact (hne h0).elim
      · simp [h1, hij]
    · by_cases hkj : k = j
      · subst hkj
        have hmem : k ∈ cssTriangularColor3_support z := by simp [hsupp]
        have hne : z k ≠ 0 := by simpa [cssTriangularColor3_support] using hmem
        rcases cssTriangularColor3_zmod_eq_zero_or_one (z k) with h0 | h1
        · exact (hne h0).elim
        · simp [h1, hki]
      · have hnot : k ∉ cssTriangularColor3_support z := by simp [hsupp, hki, hkj]
        have h0 : z k = 0 := by
          by_contra hne
          exact hnot (by simp [cssTriangularColor3_support, hne])
        simp [hki, hkj, h0]

/-- Source contract for `QecReproduction.cssTriangularColor3_not_mem_range_of_separator` with the stated hypotheses. -/
lemma cssTriangularColor3_not_mem_range_of_separator {κ ι : Type*} [Fintype κ] [Fintype ι]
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

/-- Source contract for `QecReproduction.cssTriangularColor3_cssDistance_ge_three_of_low_weight` with the stated hypotheses. -/
lemma cssTriangularColor3_cssDistance_ge_three_of_low_weight {ι κX κZ : Type*} [Fintype ι] [Fintype κX]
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
/-- Source contract for `QecReproduction.color_Hz_stab_of_low_weight` with the stated hypotheses. -/
lemma color_Hz_stab_of_low_weight (z : Fin 7 → ZMod 2)
    (hw : bitWeight z ≤ 2) (hz : colorHx *ᵥ z = 0) :
    ∃ a : Fin 3 → ZMod 2, colorHzᵀ *ᵥ a = z := by
  rcases cssTriangularColor3_low_weight_cases z hw with rfl | ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩
  · exact ⟨0, by simp⟩
  · exact (by decide : ∀ i : Fin 7,
      colorHx *ᵥ (Pi.single i (1 : ZMod 2)) = 0 →
      ∃ a : Fin 3 → ZMod 2, colorHzᵀ *ᵥ a = Pi.single i (1 : ZMod 2)) i hz
  · exact (by decide : ∀ i j : Fin 7, i ≠ j →
      colorHx *ᵥ (Pi.single i (1 : ZMod 2) + Pi.single j (1 : ZMod 2)) = 0 →
      ∃ a : Fin 3 → ZMod 2, colorHzᵀ *ᵥ a =
        Pi.single i (1 : ZMod 2) + Pi.single j (1 : ZMod 2)) i j hij hz

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Source contract for `QecReproduction.color_Hx_stab_of_low_weight` with the stated hypotheses. -/
lemma color_Hx_stab_of_low_weight (x : Fin 7 → ZMod 2)
    (hw : bitWeight x ≤ 2) (hx : colorHz *ᵥ x = 0) :
    ∃ a : Fin 3 → ZMod 2, colorHxᵀ *ᵥ a = x := by
  rcases cssTriangularColor3_low_weight_cases x hw with rfl | ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩
  · exact ⟨0, by simp⟩
  · exact (by decide : ∀ i : Fin 7,
      colorHz *ᵥ (Pi.single i (1 : ZMod 2)) = 0 →
      ∃ a : Fin 3 → ZMod 2, colorHxᵀ *ᵥ a = Pi.single i (1 : ZMod 2)) i hx
  · exact (by decide : ∀ i j : Fin 7, i ≠ j →
      colorHz *ᵥ (Pi.single i (1 : ZMod 2) + Pi.single j (1 : ZMod 2)) = 0 →
      ∃ a : Fin 3 → ZMod 2, colorHxᵀ *ᵥ a =
        Pi.single i (1 : ZMod 2) + Pi.single j (1 : ZMod 2)) i j hij hx

def colorXLogical : Fin 7 → ZMod 2 := colorrow ({0, 1, 4} : Finset (Fin 7))
def colorZLogical : Fin 7 → ZMod 2 := colorrow ({0, 1, 4} : Finset (Fin 7))

/-- Source contract for `QecReproduction.colorXLogical_Hz` with the stated hypotheses. -/
lemma colorXLogical_Hz : colorHz *ᵥ colorXLogical = 0 := by decide
/-- Source contract for `QecReproduction.colorZLogical_Hx` with the stated hypotheses. -/
lemma colorZLogical_Hx : colorHx *ᵥ colorZLogical = 0 := by decide
/-- Source contract for `QecReproduction.colorXLogical_not_mem` with the stated hypotheses. -/
lemma colorXLogical_not_mem : colorXLogical ∉ LinearMap.range (Matrix.mulVecLin colorHxᵀ) :=
  cssTriangularColor3_not_mem_range_of_separator colorHx colorXLogical colorZLogical colorZLogical_Hx (by decide)

/-- Source contract for `QecReproduction.color3_cssDistance_eq_three` with the stated hypotheses. -/
lemma color3_cssDistance_eq_three : cssDistance color3 = 3 := by
  apply le_antisymm
  · rw [cssDistance_eq_logical]
    apply sInf_le
    refine ⟨colorXLogical, 0, by simp, colorXLogical_Hz, ?_, ?_⟩
    · intro h; exact colorXLogical_not_mem h.1
    · decide
  · exact cssTriangularColor3_cssDistance_ge_three_of_low_weight color3
      (fun z hz hw => by
        rcases color_Hz_stab_of_low_weight z hw hz with ⟨a, ha⟩
        refine ⟨a, ?_⟩
        have hvec : a ᵥ* colorHz = colorHzᵀ *ᵥ a := by
          simpa using Matrix.vecMul_transpose colorHzᵀ a
        simpa [Matrix.mulVecLin_apply, color3] using hvec.trans ha)
      (fun x hx hw => by
        rcases color_Hx_stab_of_low_weight x hw hx with ⟨a, ha⟩
        refine ⟨a, ?_⟩
        have hvec : a ᵥ* colorHx = colorHxᵀ *ᵥ a := by
          simpa using Matrix.vecMul_transpose colorHxᵀ a
        simpa [Matrix.mulVecLin_apply, color3] using hvec.trans ha)

/-- Source contract for `QecReproduction.color3_correctsUpTo_one` with the stated hypotheses. -/
theorem color3_correctsUpTo_one : CorrectsUpTo (clause1Prog color3) 1 := by
  apply clause1Prog_correctsUpTo
  rw [color3_cssDistance_eq_three]
  norm_num

/-- Source contract for `QecReproduction.color3_minimumWeightSound` with the stated hypotheses. -/
theorem color3_minimumWeightSound : MinimumWeightSound (clause1Prog color3) :=
  clause1Prog_minimumWeightSound color3

end QecReproduction
