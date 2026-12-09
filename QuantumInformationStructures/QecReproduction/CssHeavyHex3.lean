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

/-! Heavy-hex **surface embedding**: the data-code table is the rotated surface
    code; this is not the full heavy-hexagon subsystem/flag code. -/

namespace QecReproduction

def cssHeavyHex3_x0 : Finset (Fin 9) := {0, 1, 3, 4}
def cssHeavyHex3_x1 : Finset (Fin 9) := {4, 5, 7, 8}
def cssHeavyHex3_x2 : Finset (Fin 9) := {2, 5}
def cssHeavyHex3_x3 : Finset (Fin 9) := {3, 6}

def cssHeavyHex3_z0 : Finset (Fin 9) := {1, 2, 4, 5}
def cssHeavyHex3_z1 : Finset (Fin 9) := {3, 4, 6, 7}
def cssHeavyHex3_z2 : Finset (Fin 9) := {0, 1}
def cssHeavyHex3_z3 : Finset (Fin 9) := {7, 8}

def heavyrow (s : Finset (Fin 9)) : Fin 9 → ZMod 2 := fun j => if j ∈ s then 1 else 0

def heavyHx : Matrix (Fin 4) (Fin 9) (ZMod 2) :=
  ![heavyrow cssHeavyHex3_x0, heavyrow cssHeavyHex3_x1, heavyrow cssHeavyHex3_x2, heavyrow cssHeavyHex3_x3]

def heavyHz : Matrix (Fin 4) (Fin 9) (ZMod 2) :=
  ![heavyrow cssHeavyHex3_z0, heavyrow cssHeavyHex3_z1, heavyrow cssHeavyHex3_z2, heavyrow cssHeavyHex3_z3]

/-- Source contract for `QecReproduction.heavy_compat` with the stated hypotheses. -/
theorem heavy_compat : heavyHx * heavyHzᵀ = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

def heavyHxCols : Fin 4 → Fin 9
  | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 4

def heavyHzCols : Fin 4 → Fin 9
  | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 7

def heavyHxSub : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  heavyHx.submatrix id heavyHxCols

def heavyHzSub : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  heavyHz.submatrix id heavyHzCols

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Source contract for `QecReproduction.heavyHxSub_det` with the stated hypotheses. -/
lemma heavyHxSub_det : heavyHxSub.det ≠ 0 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Source contract for `QecReproduction.heavyHzSub_det` with the stated hypotheses. -/
lemma heavyHzSub_det : heavyHzSub.det ≠ 0 := by decide

/-- Source contract for `QecReproduction.heavyHxSub_rank` with the stated hypotheses. -/
lemma heavyHxSub_rank : heavyHxSub.rank = 4 := by
  have hunit : IsUnit heavyHxSub := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr heavyHxSub_det
  calc
    heavyHxSub.rank = Fintype.card (Fin 4) := Matrix.rank_of_isUnit _ hunit
    _ = 4 := by norm_num

/-- Source contract for `QecReproduction.heavyHx_rank` with the stated hypotheses. -/
lemma heavyHx_rank : heavyHx.rank = 4 := by
  apply le_antisymm
  · exact Matrix.rank_le_height heavyHx
  · have hle : heavyHxSub.rank ≤ heavyHx.rank := by
      simpa [heavyHxSub] using Matrix.rank_submatrix_le heavyHx id heavyHxCols
    rwa [heavyHxSub_rank] at hle

/-- Source contract for `QecReproduction.heavyHzSub_rank` with the stated hypotheses. -/
lemma heavyHzSub_rank : heavyHzSub.rank = 4 := by
  have hunit : IsUnit heavyHzSub := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr heavyHzSub_det
  calc
    heavyHzSub.rank = Fintype.card (Fin 4) := Matrix.rank_of_isUnit _ hunit
    _ = 4 := by norm_num

/-- Source contract for `QecReproduction.heavyHz_rank` with the stated hypotheses. -/
lemma heavyHz_rank : heavyHz.rank = 4 := by
  apply le_antisymm
  · exact Matrix.rank_le_height heavyHz
  · have hle : heavyHzSub.rank ≤ heavyHz.rank := by
      simpa [heavyHzSub] using Matrix.rank_submatrix_le heavyHz id heavyHzCols
    rwa [heavyHzSub_rank] at hle

def heavy3 : CssData (Fin 9) (Fin 4) (Fin 4) where
  hX := heavyHx
  hZ := heavyHz
  hcompat := heavy_compat

/-- Source contract for `QecReproduction.heavy3_encodedQubits` with the stated hypotheses. -/
lemma heavy3_encodedQubits : heavy3.encodedQubits = 1 := by
  unfold CssData.encodedQubits
  change 9 - heavyHx.rank - heavyHz.rank = 1
  rw [heavyHx_rank, heavyHz_rank]

def cssHeavyHex3_support {ι : Type*} [Fintype ι] [_decidableEqι : DecidableEq ι] (v : ι → ZMod 2) : Finset ι :=
  Finset.univ.filter (fun i => v i ≠ 0)

/-- Source contract for `QecReproduction.cssHeavyHex3_bitWeight_eq_support_card` with the stated hypotheses. -/
lemma cssHeavyHex3_bitWeight_eq_support_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → ZMod 2) : bitWeight v = (cssHeavyHex3_support v).card := rfl

/-- Source contract for `QecReproduction.cssHeavyHex3_zmod_eq_zero_or_one` with the stated hypotheses. -/
lemma cssHeavyHex3_zmod_eq_zero_or_one : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

/-- Source contract for `QecReproduction.cssHeavyHex3_low_weight_cases` with the stated hypotheses. -/
lemma cssHeavyHex3_low_weight_cases {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ι → ZMod 2) (hw : bitWeight z ≤ 2) :
    z = 0 ∨ (∃ i : ι, z = Pi.single i (1 : ZMod 2)) ∨
      (∃ i j : ι, i ≠ j ∧ z = Pi.single i (1 : ZMod 2) + Pi.single j (1 : ZMod 2)) := by
  classical
  have hcard : (cssHeavyHex3_support z).card ≤ 2 := by simpa [cssHeavyHex3_bitWeight_eq_support_card] using hw
  interval_cases h : (cssHeavyHex3_support z).card
  · left
    have hsupp : cssHeavyHex3_support z = ∅ := Finset.card_eq_zero.mp h
    funext i
    have hi : i ∉ cssHeavyHex3_support z := by simp [hsupp]
    have h0 : z i = 0 := by
      by_contra hne
      exact hi (by simp [cssHeavyHex3_support, hne])
    simpa using h0
  · right; left
    rcases Finset.card_eq_one.mp h with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    funext j
    by_cases hji : j = i
    · subst hji
      have hmem : j ∈ cssHeavyHex3_support z := by simp [hi]
      have hne : z j ≠ 0 := by simpa [cssHeavyHex3_support] using hmem
      rcases cssHeavyHex3_zmod_eq_zero_or_one (z j) with h0 | h1
      · exact (hne h0).elim
      · simp [h1]
    · have hnot : j ∉ cssHeavyHex3_support z := by simp [hi, hji]
      have h0 : z j = 0 := by
        by_contra hne
        exact hnot (by simp [cssHeavyHex3_support, hne])
      simp [hji, h0]
  · right; right
    rcases Finset.card_eq_two.mp h with ⟨i, j, hij, hsupp⟩
    refine ⟨i, j, hij, ?_⟩
    funext k
    by_cases hki : k = i
    · subst hki
      have hmem : k ∈ cssHeavyHex3_support z := by simp [hsupp]
      have hne : z k ≠ 0 := by simpa [cssHeavyHex3_support] using hmem
      rcases cssHeavyHex3_zmod_eq_zero_or_one (z k) with h0 | h1
      · exact (hne h0).elim
      · simp [h1, hij]
    · by_cases hkj : k = j
      · subst hkj
        have hmem : k ∈ cssHeavyHex3_support z := by simp [hsupp]
        have hne : z k ≠ 0 := by simpa [cssHeavyHex3_support] using hmem
        rcases cssHeavyHex3_zmod_eq_zero_or_one (z k) with h0 | h1
        · exact (hne h0).elim
        · simp [h1, hki]
      · have hnot : k ∉ cssHeavyHex3_support z := by simp [hsupp, hki, hkj]
        have h0 : z k = 0 := by
          by_contra hne
          exact hnot (by simp [cssHeavyHex3_support, hne])
        simp [hki, hkj, h0]

/-- Source contract for `QecReproduction.cssHeavyHex3_not_mem_range_of_separator` with the stated hypotheses. -/
lemma cssHeavyHex3_not_mem_range_of_separator {κ ι : Type*} [Fintype κ] [Fintype ι]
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

/-- Source contract for `QecReproduction.cssHeavyHex3_cssDistance_ge_three_of_low_weight` with the stated hypotheses. -/
lemma cssHeavyHex3_cssDistance_ge_three_of_low_weight {ι κX κZ : Type*} [Fintype ι] [Fintype κX]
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
/-- Source contract for `QecReproduction.heavy_Hz_stab_of_low_weight` with the stated hypotheses. -/
lemma heavy_Hz_stab_of_low_weight (z : Fin 9 → ZMod 2)
    (hw : bitWeight z ≤ 2) (hz : heavyHx *ᵥ z = 0) :
    ∃ a : Fin 4 → ZMod 2, heavyHzᵀ *ᵥ a = z := by
  rcases cssHeavyHex3_low_weight_cases z hw with rfl | ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩
  · exact ⟨0, by simp⟩
  · exact (by decide : ∀ i : Fin 9,
      heavyHx *ᵥ (Pi.single i (1 : ZMod 2)) = 0 →
      ∃ a : Fin 4 → ZMod 2, heavyHzᵀ *ᵥ a = Pi.single i (1 : ZMod 2)) i hz
  · exact (by decide : ∀ i j : Fin 9, i ≠ j →
      heavyHx *ᵥ (Pi.single i (1 : ZMod 2) + Pi.single j (1 : ZMod 2)) = 0 →
      ∃ a : Fin 4 → ZMod 2, heavyHzᵀ *ᵥ a =
        Pi.single i (1 : ZMod 2) + Pi.single j (1 : ZMod 2)) i j hij hz

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Source contract for `QecReproduction.heavy_Hx_stab_of_low_weight` with the stated hypotheses. -/
lemma heavy_Hx_stab_of_low_weight (x : Fin 9 → ZMod 2)
    (hw : bitWeight x ≤ 2) (hx : heavyHz *ᵥ x = 0) :
    ∃ a : Fin 4 → ZMod 2, heavyHxᵀ *ᵥ a = x := by
  rcases cssHeavyHex3_low_weight_cases x hw with rfl | ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩
  · exact ⟨0, by simp⟩
  · exact (by decide : ∀ i : Fin 9,
      heavyHz *ᵥ (Pi.single i (1 : ZMod 2)) = 0 →
      ∃ a : Fin 4 → ZMod 2, heavyHxᵀ *ᵥ a = Pi.single i (1 : ZMod 2)) i hx
  · exact (by decide : ∀ i j : Fin 9, i ≠ j →
      heavyHz *ᵥ (Pi.single i (1 : ZMod 2) + Pi.single j (1 : ZMod 2)) = 0 →
      ∃ a : Fin 4 → ZMod 2, heavyHxᵀ *ᵥ a =
        Pi.single i (1 : ZMod 2) + Pi.single j (1 : ZMod 2)) i j hij hx

def heavyXLogical : Fin 9 → ZMod 2 := heavyrow ({0, 1, 2} : Finset (Fin 9))
def heavyZLogical : Fin 9 → ZMod 2 := heavyrow ({0, 3, 6} : Finset (Fin 9))

/-- Source contract for `QecReproduction.heavyXLogical_Hz` with the stated hypotheses. -/
lemma heavyXLogical_Hz : heavyHz *ᵥ heavyXLogical = 0 := by decide
/-- Source contract for `QecReproduction.heavyZLogical_Hx` with the stated hypotheses. -/
lemma heavyZLogical_Hx : heavyHx *ᵥ heavyZLogical = 0 := by decide
/-- Source contract for `QecReproduction.heavyXLogical_not_mem` with the stated hypotheses. -/
lemma heavyXLogical_not_mem : heavyXLogical ∉ LinearMap.range (Matrix.mulVecLin heavyHxᵀ) :=
  cssHeavyHex3_not_mem_range_of_separator heavyHx heavyXLogical heavyZLogical heavyZLogical_Hx (by decide)

/-- Source contract for `QecReproduction.heavy3_cssDistance_eq_three` with the stated hypotheses. -/
lemma heavy3_cssDistance_eq_three : cssDistance heavy3 = 3 := by
  apply le_antisymm
  · rw [cssDistance_eq_logical]
    apply sInf_le
    refine ⟨heavyXLogical, 0, by simp, heavyXLogical_Hz, ?_, ?_⟩
    · intro h; exact heavyXLogical_not_mem h.1
    · decide
  · exact cssHeavyHex3_cssDistance_ge_three_of_low_weight heavy3
      (fun z hz hw => by
        rcases heavy_Hz_stab_of_low_weight z hw hz with ⟨a, ha⟩
        refine ⟨a, ?_⟩
        have hvec : a ᵥ* heavyHz = heavyHzᵀ *ᵥ a := by
          simpa using Matrix.vecMul_transpose heavyHzᵀ a
        simpa [Matrix.mulVecLin_apply, heavy3] using hvec.trans ha)
      (fun x hx hw => by
        rcases heavy_Hx_stab_of_low_weight x hw hx with ⟨a, ha⟩
        refine ⟨a, ?_⟩
        have hvec : a ᵥ* heavyHx = heavyHxᵀ *ᵥ a := by
          simpa using Matrix.vecMul_transpose heavyHxᵀ a
        simpa [Matrix.mulVecLin_apply, heavy3] using hvec.trans ha)

/-- Source contract for `QecReproduction.heavy3_correctsUpTo_one` with the stated hypotheses. -/
theorem heavy3_correctsUpTo_one : CorrectsUpTo (clause1Prog heavy3) 1 := by
  apply clause1Prog_correctsUpTo
  rw [heavy3_cssDistance_eq_three]
  norm_num

/-- Source contract for `QecReproduction.heavy3_minimumWeightSound` with the stated hypotheses. -/
theorem heavy3_minimumWeightSound : MinimumWeightSound (clause1Prog heavy3) :=
  clause1Prog_minimumWeightSound heavy3

end QecReproduction
