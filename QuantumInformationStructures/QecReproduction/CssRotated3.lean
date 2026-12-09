module

public import Qatlib.Concepts.CodingDecoding.CssRecovery.CodingDecoding

/-!
# Rotated surface code `[[9,1,3]]` as a Frozen `CssData`

This file connects the qpanda certificate table for the rotated surface code
to the Frozen CSS interface.  It proves the CSS compatibility condition
`Hx * Hzᵀ = 0`; rank/distance and the decoder table are later increments.
-/

@[expose] public section

open Qatlib.Concepts.CodingDecoding.CssTesters
open Qatlib.Concepts.CodingDecoding.CssTesters.CssCode
open Qatlib.Concepts.CodingDecoding.CssTesters.CodingDecoding
open Qatlib.Concepts.CodingDecoding.CssRecovery
open Matrix

namespace QecReproduction

def sx0 : Finset (Fin 9) := {0, 1, 3, 4}
def sx1 : Finset (Fin 9) := {4, 5, 7, 8}
def sx2 : Finset (Fin 9) := {2, 5}
def sx3 : Finset (Fin 9) := {3, 6}

def sz0 : Finset (Fin 9) := {1, 2, 4, 5}
def sz1 : Finset (Fin 9) := {3, 4, 6, 7}
def sz2 : Finset (Fin 9) := {0, 1}
def sz3 : Finset (Fin 9) := {7, 8}

def row (s : Finset (Fin 9)) : Fin 9 → ZMod 2 := fun j => if j ∈ s then 1 else 0

def rotated3Hx : Matrix (Fin 4) (Fin 9) (ZMod 2) :=
  ![row sx0, row sx1, row sx2, row sx3]

def rotated3Hz : Matrix (Fin 4) (Fin 9) (ZMod 2) :=
  ![row sz0, row sz1, row sz2, row sz3]

/-- Source contract for `QecReproduction.rotated3_compat` with the stated hypotheses. -/
theorem rotated3_compat : rotated3Hx * rotated3Hzᵀ = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

def rotated3 : CssData (Fin 9) (Fin 4) (Fin 4) where
  hX := rotated3Hx
  hZ := rotated3Hz
  hcompat := rotated3_compat

example : rotated3.numQubits = 9 := rfl

open scoped Matrix

def cssRotated3_support {ι : Type*} [Fintype ι] [_decidableEqι : DecidableEq ι] (v : ι → ZMod 2) : Finset ι :=
  Finset.univ.filter (fun i => v i ≠ 0)

/-- Source contract for `QecReproduction.cssRotated3_bitWeight_eq_support_card` with the stated hypotheses. -/
lemma cssRotated3_bitWeight_eq_support_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → ZMod 2) : bitWeight v = (cssRotated3_support v).card := rfl

/-- Source contract for `QecReproduction.cssRotated3_zmod_eq_zero_or_one` with the stated hypotheses. -/
lemma cssRotated3_zmod_eq_zero_or_one : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

/-- Source contract for `QecReproduction.cssRotated3_low_weight_cases` with the stated hypotheses. -/
lemma cssRotated3_low_weight_cases {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ι → ZMod 2) (hw : bitWeight z ≤ 2) :
    z = 0 ∨ (∃ i : ι, z = Pi.single i (1 : ZMod 2)) ∨
      (∃ i j : ι, i ≠ j ∧ z = Pi.single i (1 : ZMod 2) + Pi.single j (1 : ZMod 2)) := by
  classical
  have hcard : (cssRotated3_support z).card ≤ 2 := by simpa [cssRotated3_bitWeight_eq_support_card] using hw
  interval_cases h : (cssRotated3_support z).card
  · left
    have hsupp : cssRotated3_support z = ∅ := Finset.card_eq_zero.mp h
    funext i
    have hi : i ∉ cssRotated3_support z := by simp [hsupp]
    have h0 : z i = 0 := by
      by_contra hne
      exact hi (by simp [cssRotated3_support, hne])
    simpa using h0
  · right; left
    rcases Finset.card_eq_one.mp h with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    funext j
    by_cases hji : j = i
    · subst hji
      have hmem : j ∈ cssRotated3_support z := by simp [hi]
      have hne : z j ≠ 0 := by simpa [cssRotated3_support] using hmem
      rcases cssRotated3_zmod_eq_zero_or_one (z j) with h0 | h1
      · exact (hne h0).elim
      · simp [h1]
    · have hnot : j ∉ cssRotated3_support z := by simp [hi, hji]
      have h0 : z j = 0 := by
        by_contra hne
        exact hnot (by simp [cssRotated3_support, hne])
      simp [hji, h0]
  · right; right
    rcases Finset.card_eq_two.mp h with ⟨i, j, hij, hsupp⟩
    refine ⟨i, j, hij, ?_⟩
    funext k
    by_cases hki : k = i
    · subst hki
      have hmem : k ∈ cssRotated3_support z := by simp [hsupp]
      have hne : z k ≠ 0 := by simpa [cssRotated3_support] using hmem
      rcases cssRotated3_zmod_eq_zero_or_one (z k) with h0 | h1
      · exact (hne h0).elim
      · simp [h1, hij]
    · by_cases hkj : k = j
      · subst hkj
        have hmem : k ∈ cssRotated3_support z := by simp [hsupp]
        have hne : z k ≠ 0 := by simpa [cssRotated3_support] using hmem
        rcases cssRotated3_zmod_eq_zero_or_one (z k) with h0 | h1
        · exact (hne h0).elim
        · simp [h1, hki]
      · have hnot : k ∉ cssRotated3_support z := by simp [hsupp, hki, hkj]
        have h0 : z k = 0 := by
          by_contra hne
          exact hnot (by simp [cssRotated3_support, hne])
        simp [hki, hkj, h0]

set_option maxHeartbeats 0 in
/-- Source contract for `QecReproduction.rotated3_Hz_stab_of_low_weight` with the stated hypotheses. -/
lemma rotated3_Hz_stab_of_low_weight (z : Fin 9 → ZMod 2)
    (hw : bitWeight z ≤ 2) (hz : rotated3Hx *ᵥ z = 0) :
    ∃ a : Fin 4 → ZMod 2, rotated3Hzᵀ *ᵥ a = z := by
  rcases cssRotated3_low_weight_cases z hw with rfl | ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩
  · exact ⟨0, by simp⟩
  · exact (by decide : ∀ i : Fin 9,
      rotated3Hx *ᵥ (Pi.single i (1 : ZMod 2)) = 0 →
      ∃ a : Fin 4 → ZMod 2, rotated3Hzᵀ *ᵥ a = Pi.single i (1 : ZMod 2)) i hz
  · exact (by decide : ∀ i j : Fin 9, i ≠ j →
      rotated3Hx *ᵥ (Pi.single i (1 : ZMod 2) + Pi.single j (1 : ZMod 2)) = 0 →
      ∃ a : Fin 4 → ZMod 2, rotated3Hzᵀ *ᵥ a =
        Pi.single i (1 : ZMod 2) + Pi.single j (1 : ZMod 2)) i j hij hz

set_option maxHeartbeats 0 in
/-- Source contract for `QecReproduction.rotated3_Hx_stab_of_low_weight` with the stated hypotheses. -/
lemma rotated3_Hx_stab_of_low_weight (x : Fin 9 → ZMod 2)
    (hw : bitWeight x ≤ 2) (hx : rotated3Hz *ᵥ x = 0) :
    ∃ a : Fin 4 → ZMod 2, rotated3Hxᵀ *ᵥ a = x := by
  rcases cssRotated3_low_weight_cases x hw with rfl | ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩
  · exact ⟨0, by simp⟩
  · exact (by decide : ∀ i : Fin 9,
      rotated3Hz *ᵥ (Pi.single i (1 : ZMod 2)) = 0 →
      ∃ a : Fin 4 → ZMod 2, rotated3Hxᵀ *ᵥ a = Pi.single i (1 : ZMod 2)) i hx
  · exact (by decide : ∀ i j : Fin 9, i ≠ j →
      rotated3Hz *ᵥ (Pi.single i (1 : ZMod 2) + Pi.single j (1 : ZMod 2)) = 0 →
      ∃ a : Fin 4 → ZMod 2, rotated3Hxᵀ *ᵥ a =
        Pi.single i (1 : ZMod 2) + Pi.single j (1 : ZMod 2)) i j hij hx

open scoped ENNReal

/-- Source contract for `QecReproduction.cssRotated3_not_mem_range_of_separator` with the stated hypotheses. -/
lemma cssRotated3_not_mem_range_of_separator {κ ι : Type*} [Fintype κ] [Fintype ι]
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

/-- Source contract for `QecReproduction.cssRotated3_cssDistance_ge_three_of_low_weight` with the stated hypotheses. -/
lemma cssRotated3_cssDistance_ge_three_of_low_weight {ι κX κZ : Type*} [Fintype ι] [Fintype κX]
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

def rotXLogical : Fin 9 → ZMod 2 := row ({0, 1, 2} : Finset (Fin 9))
def rotZLogical : Fin 9 → ZMod 2 := row ({0, 3, 6} : Finset (Fin 9))

/-- Source contract for `QecReproduction.rotXLogical_Hz` with the stated hypotheses. -/
lemma rotXLogical_Hz : rotated3Hz *ᵥ rotXLogical = 0 := by decide
/-- Source contract for `QecReproduction.rotZLogical_Hx` with the stated hypotheses. -/
lemma rotZLogical_Hx : rotated3Hx *ᵥ rotZLogical = 0 := by decide
/-- Source contract for `QecReproduction.rotXLogical_not_mem` with the stated hypotheses. -/
lemma rotXLogical_not_mem : rotXLogical ∉ LinearMap.range (Matrix.mulVecLin rotated3Hxᵀ) :=
  cssRotated3_not_mem_range_of_separator rotated3Hx rotXLogical rotZLogical rotZLogical_Hx (by decide)

/-- Source contract for `QecReproduction.rotated3_cssDistance_eq_three` with the stated hypotheses. -/
lemma rotated3_cssDistance_eq_three : cssDistance rotated3 = 3 := by
  apply le_antisymm
  · rw [cssDistance_eq_logical]
    apply sInf_le
    refine ⟨rotXLogical, 0, by simp, rotXLogical_Hz, ?_, ?_⟩
    · intro h
      exact rotXLogical_not_mem h.1
    · decide
  · exact cssRotated3_cssDistance_ge_three_of_low_weight rotated3
      (fun z hz hw => by
        rcases rotated3_Hz_stab_of_low_weight z hw hz with ⟨a, ha⟩
        refine ⟨a, ?_⟩
        have hvec : a ᵥ* rotated3Hz = rotated3Hzᵀ *ᵥ a := by
          simpa using Matrix.vecMul_transpose rotated3Hzᵀ a
        simpa [Matrix.mulVecLin_apply, rotated3] using hvec.trans ha)
      (fun x hx hw => by
        rcases rotated3_Hx_stab_of_low_weight x hw hx with ⟨a, ha⟩
        refine ⟨a, ?_⟩
        have hvec : a ᵥ* rotated3Hx = rotated3Hxᵀ *ᵥ a := by
          simpa using Matrix.vecMul_transpose rotated3Hxᵀ a
        simpa [Matrix.mulVecLin_apply, rotated3] using hvec.trans ha)


def rxCols : Fin 4 → Fin 9
  | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 4

def rzCols : Fin 4 → Fin 9
  | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 7

def rotatedHxSub : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  rotated3Hx.submatrix id rxCols

def rotatedHzSub : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  rotated3Hz.submatrix id rzCols

/-- Source contract for `QecReproduction.rotatedHxSub_det` with the stated hypotheses. -/
lemma rotatedHxSub_det : rotatedHxSub.det ≠ 0 := by decide
/-- Source contract for `QecReproduction.rotatedHzSub_det` with the stated hypotheses. -/
lemma rotatedHzSub_det : rotatedHzSub.det ≠ 0 := by decide

/-- Source contract for `QecReproduction.rotatedHxSub_rank` with the stated hypotheses. -/
lemma rotatedHxSub_rank : rotatedHxSub.rank = 4 := by
  have hunit : IsUnit rotatedHxSub := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr rotatedHxSub_det
  calc
    rotatedHxSub.rank = Fintype.card (Fin 4) := Matrix.rank_of_isUnit _ hunit
    _ = 4 := by norm_num

/-- Source contract for `QecReproduction.rotatedHzSub_rank` with the stated hypotheses. -/
lemma rotatedHzSub_rank : rotatedHzSub.rank = 4 := by
  have hunit : IsUnit rotatedHzSub := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr rotatedHzSub_det
  calc
    rotatedHzSub.rank = Fintype.card (Fin 4) := Matrix.rank_of_isUnit _ hunit
    _ = 4 := by norm_num

/-- Source contract for `QecReproduction.rotated3Hx_rank` with the stated hypotheses. -/
lemma rotated3Hx_rank : rotated3Hx.rank = 4 := by
  apply le_antisymm
  · exact Matrix.rank_le_height rotated3Hx
  · have hle : rotatedHxSub.rank ≤ rotated3Hx.rank := by
      simpa [rotatedHxSub] using Matrix.rank_submatrix_le rotated3Hx id rxCols
    rwa [rotatedHxSub_rank] at hle

/-- Source contract for `QecReproduction.rotated3Hz_rank` with the stated hypotheses. -/
lemma rotated3Hz_rank : rotated3Hz.rank = 4 := by
  apply le_antisymm
  · exact Matrix.rank_le_height rotated3Hz
  · have hle : rotatedHzSub.rank ≤ rotated3Hz.rank := by
      simpa [rotatedHzSub] using Matrix.rank_submatrix_le rotated3Hz id rzCols
    rwa [rotatedHzSub_rank] at hle

/-- Source contract for `QecReproduction.rotated3_encodedQubits` with the stated hypotheses. -/
lemma rotated3_encodedQubits : rotated3.encodedQubits = 1 := by
  unfold CssData.encodedQubits
  change 9 - rotated3Hx.rank - rotated3Hz.rank = 1
  rw [rotated3Hx_rank, rotated3Hz_rank]


/-- Source contract for `QecReproduction.rotated3_correctsUpTo_one` with the stated hypotheses. -/
theorem rotated3_correctsUpTo_one : CorrectsUpTo (clause1Prog rotated3) 1 := by
  apply clause1Prog_correctsUpTo
  rw [rotated3_cssDistance_eq_three]
  norm_num

/-- Source contract for `QecReproduction.rotated3_minimumWeightSound` with the stated hypotheses. -/
theorem rotated3_minimumWeightSound : MinimumWeightSound (clause1Prog rotated3) :=
  clause1Prog_minimumWeightSound rotated3


/-! ## ZXXZ in a CSS frame

The native ZXXZ table is mixed-Pauli, so it cannot be a `CssData` instance
without a basis change.  The checkerboard local Clifford (H on the odd
checkerboard sites) maps every ZXXZ generator and both logical
representatives to the rotated-surface CSS table.  The theorems below record
that equivalence; the CSS statements are inherited from `rotated3`.
-/

def zxxzChecker : Finset (Fin 9) := {1, 3, 5, 7}

def zxxzConj (p : PauliLabel (Fin 9)) : PauliLabel (Fin 9) :=
  (fun i => if i ∈ zxxzChecker then p.2 i else p.1 i,
   fun i => if i ∈ zxxzChecker then p.1 i else p.2 i)

/-- Source contract for `QecReproduction.zxxzConj_involutive` with the stated hypotheses. -/
theorem zxxzConj_involutive (p : PauliLabel (Fin 9)) :
    zxxzConj (zxxzConj p) = p := by
  apply Prod.ext <;> funext i <;>
    by_cases hi : i ∈ zxxzChecker <;> simp [zxxzConj, hi]

def zxxzG0 : PauliLabel (Fin 9) := (row ({0, 4} : Finset (Fin 9)), row ({1, 3} : Finset (Fin 9)))
def zxxzG1 : PauliLabel (Fin 9) := (row ({4, 8} : Finset (Fin 9)), row ({5, 7} : Finset (Fin 9)))
def zxxzG2 : PauliLabel (Fin 9) := (row ({2} : Finset (Fin 9)), row ({5} : Finset (Fin 9)))
def zxxzG3 : PauliLabel (Fin 9) := (row ({6} : Finset (Fin 9)), row ({3} : Finset (Fin 9)))
def zxxzG4 : PauliLabel (Fin 9) := (row ({1, 5} : Finset (Fin 9)), row ({2, 4} : Finset (Fin 9)))
def zxxzG5 : PauliLabel (Fin 9) := (row ({3, 7} : Finset (Fin 9)), row ({4, 6} : Finset (Fin 9)))
def zxxzG6 : PauliLabel (Fin 9) := (row ({1} : Finset (Fin 9)), row ({0} : Finset (Fin 9)))
def zxxzG7 : PauliLabel (Fin 9) := (row ({7} : Finset (Fin 9)), row ({8} : Finset (Fin 9)))

def zxxzLX : PauliLabel (Fin 9) := (row ({0, 2} : Finset (Fin 9)), row ({1} : Finset (Fin 9)))
def zxxzLZ : PauliLabel (Fin 9) := (row ({3} : Finset (Fin 9)), row ({0, 6} : Finset (Fin 9)))

/-- Source contract for `QecReproduction.zxxzConj_g0` with the stated hypotheses. -/
theorem zxxzConj_g0 : zxxzConj zxxzG0 = (rotated3Hx.row 0, 0) := by
  apply Prod.ext <;> funext i <;> fin_cases i <;> decide
/-- Source contract for `QecReproduction.zxxzConj_g1` with the stated hypotheses. -/
theorem zxxzConj_g1 : zxxzConj zxxzG1 = (rotated3Hx.row 1, 0) := by
  apply Prod.ext <;> funext i <;> fin_cases i <;> decide
/-- Source contract for `QecReproduction.zxxzConj_g2` with the stated hypotheses. -/
theorem zxxzConj_g2 : zxxzConj zxxzG2 = (rotated3Hx.row 2, 0) := by
  apply Prod.ext <;> funext i <;> fin_cases i <;> decide
/-- Source contract for `QecReproduction.zxxzConj_g3` with the stated hypotheses. -/
theorem zxxzConj_g3 : zxxzConj zxxzG3 = (rotated3Hx.row 3, 0) := by
  apply Prod.ext <;> funext i <;> fin_cases i <;> decide
/-- Source contract for `QecReproduction.zxxzConj_g4` with the stated hypotheses. -/
theorem zxxzConj_g4 : zxxzConj zxxzG4 = (0, rotated3Hz.row 0) := by
  apply Prod.ext <;> funext i <;> fin_cases i <;> decide
/-- Source contract for `QecReproduction.zxxzConj_g5` with the stated hypotheses. -/
theorem zxxzConj_g5 : zxxzConj zxxzG5 = (0, rotated3Hz.row 1) := by
  apply Prod.ext <;> funext i <;> fin_cases i <;> decide
/-- Source contract for `QecReproduction.zxxzConj_g6` with the stated hypotheses. -/
theorem zxxzConj_g6 : zxxzConj zxxzG6 = (0, rotated3Hz.row 2) := by
  apply Prod.ext <;> funext i <;> fin_cases i <;> decide
/-- Source contract for `QecReproduction.zxxzConj_g7` with the stated hypotheses. -/
theorem zxxzConj_g7 : zxxzConj zxxzG7 = (0, rotated3Hz.row 3) := by
  apply Prod.ext <;> funext i <;> fin_cases i <;> decide

/-- Source contract for `QecReproduction.zxxzConj_lx` with the stated hypotheses. -/
theorem zxxzConj_lx : zxxzConj zxxzLX = (rotXLogical, 0) := by
  apply Prod.ext <;> funext i <;> fin_cases i <;> decide
/-- Source contract for `QecReproduction.zxxzConj_lz` with the stated hypotheses. -/
theorem zxxzConj_lz : zxxzConj zxxzLZ = (0, rotZLogical) := by
  apply Prod.ext <;> funext i <;> fin_cases i <;> decide

/-- The CSS representative of the ZXXZ table under the checkerboard H. -/
abbrev zxxzCssRepresentative : CssData (Fin 9) (Fin 4) (Fin 4) := rotated3

/-- Source contract for `QecReproduction.zxxz_encodedQubits` with the stated hypotheses. -/
theorem zxxz_encodedQubits : zxxzCssRepresentative.encodedQubits = 1 :=
  rotated3_encodedQubits

/-- Source contract for `QecReproduction.zxxz_cssDistance_eq_three` with the stated hypotheses. -/
theorem zxxz_cssDistance_eq_three : cssDistance zxxzCssRepresentative = 3 :=
  rotated3_cssDistance_eq_three

/-- Source contract for `QecReproduction.zxxz_correctsUpTo_one` with the stated hypotheses. -/
theorem zxxz_correctsUpTo_one : CorrectsUpTo (clause1Prog zxxzCssRepresentative) 1 :=
  rotated3_correctsUpTo_one

/-- Source contract for `QecReproduction.zxxz_minimumWeightSound` with the stated hypotheses. -/
theorem zxxz_minimumWeightSound :
    MinimumWeightSound (clause1Prog zxxzCssRepresentative) :=
  rotated3_minimumWeightSound


def pauliSymplectic (p q : PauliLabel (Fin 9)) : ZMod 2 :=
  bitDot p.1 q.2 + bitDot p.2 q.1

/-- Source contract for `QecReproduction.zxxzConj_add` with the stated hypotheses. -/
theorem zxxzConj_add (p q : PauliLabel (Fin 9)) :
    zxxzConj (p + q) = zxxzConj p + zxxzConj q := by
  apply Prod.ext <;> funext i <;>
    by_cases hi : i ∈ zxxzChecker <;> simp [zxxzConj, hi, Pi.add_apply]

/-- Source contract for `QecReproduction.zxxzConj_weight` with the stated hypotheses. -/
theorem zxxzConj_weight (p : PauliLabel (Fin 9)) :
    pauliWeight (zxxzConj p).1 (zxxzConj p).2 = pauliWeight p.1 p.2 := by
  unfold pauliWeight
  congr 1
  ext i
  by_cases hi : i ∈ zxxzChecker <;> simp [zxxzConj, hi, or_comm]

/-- Source contract for `QecReproduction.zxxzConj_symplectic` with the stated hypotheses. -/
theorem zxxzConj_symplectic (p q : PauliLabel (Fin 9)) :
    pauliSymplectic (zxxzConj p) (zxxzConj q) = pauliSymplectic p q := by
  unfold pauliSymplectic bitDot dotProduct
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ zxxzChecker <;>
    simp [zxxzConj, hi, mul_comm, add_comm]


/-! ## Transported ZXXZ distance and decoder

`zxxzStabilizer` is the transported CSS stabilizer condition; `zxxzLogicalLabel`
is the corresponding transported CSS logical condition.  The local Clifford is
an involution and preserves weight and the symplectic product, so the image of
the CSS logical set is exactly the ZXXZ logical set.  The decoder below is the
image of a CSS recovery program under the same Clifford.
-/

def cssLogicalLabel (c : CssData (Fin 9) (Fin 4) (Fin 4)) (e : PauliLabel (Fin 9)) : Prop :=
  c.hX *ᵥ e.2 = 0 ∧ c.hZ *ᵥ e.1 = 0 ∧
    ¬(e.1 ∈ LinearMap.range (Matrix.mulVecLin c.hXᵀ) ∧
      e.2 ∈ LinearMap.range (Matrix.mulVecLin c.hZᵀ))

/-- Source contract for `QecReproduction.cssDistance_eq_logicalWeight` with the stated hypotheses. -/
theorem cssDistance_eq_logicalWeight (c : CssData (Fin 9) (Fin 4) (Fin 4)) :
    cssDistance c = sInf {w : ℕ∞ | ∃ e : PauliLabel (Fin 9),
      cssLogicalLabel c e ∧ (pauliWeight e.1 e.2 : ℕ∞) = w} := by
  rw [cssDistance_eq_logical]
  apply congrArg sInf
  ext w
  constructor
  · rintro ⟨x, z, hz, hx, hout, hw⟩
    exact ⟨(x, z), ⟨⟨hz, hx, hout⟩, hw⟩⟩
  · rintro ⟨⟨x, z⟩, hlog, hw⟩
    exact ⟨x, z, hlog.1, hlog.2.1, hlog.2.2, hw⟩

def zxxzStabilizer (e : PauliLabel (Fin 9)) : Prop :=
  IsStabilizerLabel rotated3 (zxxzConj e)

noncomputable def zxxzMixedDistance : ℕ∞ :=
  sInf {w : ℕ∞ | ∃ e : PauliLabel (Fin 9),
    cssLogicalLabel rotated3 (zxxzConj e) ∧ (pauliWeight e.1 e.2 : ℕ∞) = w}

/-- Source contract for `QecReproduction.zxxzMixedDistance_eq_cssDistance` with the stated hypotheses. -/
theorem zxxzMixedDistance_eq_cssDistance :
    zxxzMixedDistance = cssDistance rotated3 := by
  rw [cssDistance_eq_logicalWeight]
  unfold zxxzMixedDistance
  apply congrArg sInf
  ext w
  constructor
  · rintro ⟨e, he, hw⟩
    exact ⟨zxxzConj e, he, by rw [← hw, zxxzConj_weight]⟩
  · rintro ⟨e, he, hw⟩
    refine ⟨zxxzConj e, ?_, ?_⟩
    · simpa [zxxzConj_involutive] using he
    · rw [zxxzConj_weight]
      exact hw

/-- Source contract for `QecReproduction.zxxzMixedDistance_eq_three` with the stated hypotheses. -/
theorem zxxzMixedDistance_eq_three : zxxzMixedDistance = 3 := by
  rw [zxxzMixedDistance_eq_cssDistance, rotated3_cssDistance_eq_three]

structure ZxxzRecoveryProgram where
  corr : (Fin 4 → ZMod 2) × (Fin 4 → ZMod 2) → PauliLabel (Fin 9)

def zxxzResidual (prog : ZxxzRecoveryProgram) (e : PauliLabel (Fin 9)) : PauliLabel (Fin 9) :=
  e + prog.corr (pauliSyndrome rotated3 (zxxzConj e))

def ZxxzCorrectsUpTo (prog : ZxxzRecoveryProgram) (t : ℕ) : Prop :=
  ∀ e : PauliLabel (Fin 9), pauliWeight e.1 e.2 ≤ t →
    zxxzStabilizer (zxxzResidual prog e)

def zxxzConjProgram (prog : RecoveryProgram rotated3) : ZxxzRecoveryProgram where
  corr := fun η => zxxzConj (prog.corr η)

/-- Source contract for `QecReproduction.zxxzConjProgram_corrects` with the stated hypotheses. -/
theorem zxxzConjProgram_corrects (prog : RecoveryProgram rotated3) (t : ℕ)
    (h : CorrectsUpTo prog t) :
    ZxxzCorrectsUpTo (zxxzConjProgram prog) t := by
  intro e hw
  unfold zxxzStabilizer zxxzResidual zxxzConjProgram
  have hw' : pauliWeight (zxxzConj e).1 (zxxzConj e).2 ≤ t := by
    simpa [zxxzConj_weight] using hw
  have hcss := h (zxxzConj e) hw'
  simp only [zxxzConj_add, zxxzConj_involutive]
  simpa [residualLabel, residualFromObserved, Prod.add_def] using hcss

/-- Source contract for `QecReproduction.zxxz_g1CorrectsUpTo_one` with the stated hypotheses. -/
theorem zxxz_g1CorrectsUpTo_one :
    ZxxzCorrectsUpTo (zxxzConjProgram (clause1Prog rotated3)) 1 :=
  zxxzConjProgram_corrects (clause1Prog rotated3) 1 rotated3_correctsUpTo_one


def zxxzConjLinear : PauliLabel (Fin 9) →ₗ[ZMod 2] PauliLabel (Fin 9) where
  toFun := zxxzConj
  map_add' := zxxzConj_add
  map_smul' := by
    intro c x
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) c with rfl | rfl
    · apply Prod.ext <;> funext i <;> simp [zxxzConj]
    · simp


def zxxzGen : Fin 8 → PauliLabel (Fin 9)
  | 0 => zxxzG0 | 1 => zxxzG1 | 2 => zxxzG2 | 3 => zxxzG3
  | 4 => zxxzG4 | 5 => zxxzG5 | 6 => zxxzG6 | 7 => zxxzG7

def rotatedCssGen : Fin 8 → PauliLabel (Fin 9)
  | 0 => (rotated3Hx.row 0, 0)
  | 1 => (rotated3Hx.row 1, 0)
  | 2 => (rotated3Hx.row 2, 0)
  | 3 => (rotated3Hx.row 3, 0)
  | 4 => (0, rotated3Hz.row 0)
  | 5 => (0, rotated3Hz.row 1)
  | 6 => (0, rotated3Hz.row 2)
  | 7 => (0, rotated3Hz.row 3)

def zxxzGensSet : Set (PauliLabel (Fin 9)) := Set.range zxxzGen
def rotatedCssGensSet : Set (PauliLabel (Fin 9)) := Set.range rotatedCssGen

/-- Source contract for `QecReproduction.zxxz_conj_gens_image` with the stated hypotheses. -/
theorem zxxz_conj_gens_image :
    zxxzConj '' zxxzGensSet = rotatedCssGensSet := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    rcases hq with ⟨i, rfl⟩
    fin_cases i
    · exact ⟨0, by simpa [zxxzGen, rotatedCssGen] using zxxzConj_g0.symm⟩
    · exact ⟨1, by simpa [zxxzGen, rotatedCssGen] using zxxzConj_g1.symm⟩
    · exact ⟨2, by simpa [zxxzGen, rotatedCssGen] using zxxzConj_g2.symm⟩
    · exact ⟨3, by simpa [zxxzGen, rotatedCssGen] using zxxzConj_g3.symm⟩
    · exact ⟨4, by simpa [zxxzGen, rotatedCssGen] using zxxzConj_g4.symm⟩
    · exact ⟨5, by simpa [zxxzGen, rotatedCssGen] using zxxzConj_g5.symm⟩
    · exact ⟨6, by simpa [zxxzGen, rotatedCssGen] using zxxzConj_g6.symm⟩
    · exact ⟨7, by simpa [zxxzGen, rotatedCssGen] using zxxzConj_g7.symm⟩
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact ⟨zxxzG0, ⟨0, rfl⟩, zxxzConj_g0⟩
    · exact ⟨zxxzG1, ⟨1, rfl⟩, zxxzConj_g1⟩
    · exact ⟨zxxzG2, ⟨2, rfl⟩, zxxzConj_g2⟩
    · exact ⟨zxxzG3, ⟨3, rfl⟩, zxxzConj_g3⟩
    · exact ⟨zxxzG4, ⟨4, rfl⟩, zxxzConj_g4⟩
    · exact ⟨zxxzG5, ⟨5, rfl⟩, zxxzConj_g5⟩
    · exact ⟨zxxzG6, ⟨6, rfl⟩, zxxzConj_g6⟩
    · exact ⟨zxxzG7, ⟨7, rfl⟩, zxxzConj_g7⟩

/-- Source contract for `QecReproduction.zxxz_mixedSpan_eq_transportedCss` with the stated hypotheses. -/
theorem zxxz_mixedSpan_eq_transportedCss :
    Submodule.map zxxzConjLinear (Submodule.span (ZMod 2) zxxzGensSet) =
    Submodule.span (ZMod 2) rotatedCssGensSet := by
  rw [Submodule.map_span]
  have h : (⇑zxxzConjLinear '' zxxzGensSet) = zxxzConj '' zxxzGensSet := by
    ext p
    simp [zxxzConjLinear]
  rw [h, zxxz_conj_gens_image]


/-- Source contract for `QecReproduction.zxxz_conj_rotated_image` with the stated hypotheses. -/
theorem zxxz_conj_rotated_image :
    zxxzConj '' rotatedCssGensSet = zxxzGensSet := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    rcases hq with ⟨i, rfl⟩
    fin_cases i
    · exact ⟨0, by simpa [zxxzGen, rotatedCssGen, zxxzConj_involutive] using
        (congrArg zxxzConj zxxzConj_g0)⟩
    · exact ⟨1, by simpa [zxxzGen, rotatedCssGen, zxxzConj_involutive] using
        (congrArg zxxzConj zxxzConj_g1)⟩
    · exact ⟨2, by simpa [zxxzGen, rotatedCssGen, zxxzConj_involutive] using
        (congrArg zxxzConj zxxzConj_g2)⟩
    · exact ⟨3, by simpa [zxxzGen, rotatedCssGen, zxxzConj_involutive] using
        (congrArg zxxzConj zxxzConj_g3)⟩
    · exact ⟨4, by simpa [zxxzGen, rotatedCssGen, zxxzConj_involutive] using
        (congrArg zxxzConj zxxzConj_g4)⟩
    · exact ⟨5, by simpa [zxxzGen, rotatedCssGen, zxxzConj_involutive] using
        (congrArg zxxzConj zxxzConj_g5)⟩
    · exact ⟨6, by simpa [zxxzGen, rotatedCssGen, zxxzConj_involutive] using
        (congrArg zxxzConj zxxzConj_g6)⟩
    · exact ⟨7, by simpa [zxxzGen, rotatedCssGen, zxxzConj_involutive] using
        (congrArg zxxzConj zxxzConj_g7)⟩
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact ⟨rotatedCssGen 0, ⟨0, rfl⟩, by
        simpa [zxxzGen, rotatedCssGen, zxxzConj_involutive] using
          (congrArg zxxzConj zxxzConj_g0).symm⟩
    · exact ⟨rotatedCssGen 1, ⟨1, rfl⟩, by
        simpa [zxxzGen, rotatedCssGen, zxxzConj_involutive] using
          (congrArg zxxzConj zxxzConj_g1).symm⟩
    · exact ⟨rotatedCssGen 2, ⟨2, rfl⟩, by
        simpa [zxxzGen, rotatedCssGen, zxxzConj_involutive] using
          (congrArg zxxzConj zxxzConj_g2).symm⟩
    · exact ⟨rotatedCssGen 3, ⟨3, rfl⟩, by
        simpa [zxxzGen, rotatedCssGen, zxxzConj_involutive] using
          (congrArg zxxzConj zxxzConj_g3).symm⟩
    · exact ⟨rotatedCssGen 4, ⟨4, rfl⟩, by
        simpa [zxxzGen, rotatedCssGen, zxxzConj_involutive] using
          (congrArg zxxzConj zxxzConj_g4).symm⟩
    · exact ⟨rotatedCssGen 5, ⟨5, rfl⟩, by
        simpa [zxxzGen, rotatedCssGen, zxxzConj_involutive] using
          (congrArg zxxzConj zxxzConj_g5).symm⟩
    · exact ⟨rotatedCssGen 6, ⟨6, rfl⟩, by
        simpa [zxxzGen, rotatedCssGen, zxxzConj_involutive] using
          (congrArg zxxzConj zxxzConj_g6).symm⟩
    · exact ⟨rotatedCssGen 7, ⟨7, rfl⟩, by
        simpa [zxxzGen, rotatedCssGen, zxxzConj_involutive] using
          (congrArg zxxzConj zxxzConj_g7).symm⟩

/-- Source contract for `QecReproduction.zxxz_rotatedSpan_eq_map` with the stated hypotheses. -/
theorem zxxz_rotatedSpan_eq_map :
    Submodule.map zxxzConjLinear (Submodule.span (ZMod 2) rotatedCssGensSet) =
    Submodule.span (ZMod 2) zxxzGensSet := by
  rw [Submodule.map_span]
  have h : (⇑zxxzConjLinear '' rotatedCssGensSet) = zxxzConj '' rotatedCssGensSet := by
    ext p
    simp [zxxzConjLinear]
  rw [h, zxxz_conj_rotated_image]

/-- Source contract for `QecReproduction.zxxz_mixedSpan_eq_preimage` with the stated hypotheses. -/
theorem zxxz_mixedSpan_eq_preimage :
    Submodule.span (ZMod 2) zxxzGensSet =
    Submodule.map zxxzConjLinear (Submodule.span (ZMod 2) rotatedCssGensSet) :=
  zxxz_rotatedSpan_eq_map.symm
/-! ## Explicit finite lookup decoder for `[[9,1,3]]` -/

/-- A weight-one Pauli with an `X` component only. -/
def rotated3X (i : Fin 9) : PauliLabel (Fin 9) :=
  (Pi.single i (1 : ZMod 2), 0)

/-- A weight-one Pauli with a `Z` component only. -/
def rotated3Z (i : Fin 9) : PauliLabel (Fin 9) :=
  (0, Pi.single i (1 : ZMod 2))

/-- A weight-one Pauli with both `X` and `Z` components on one qubit. -/
def rotated3Y (i : Fin 9) : PauliLabel (Fin 9) :=
  (Pi.single i (1 : ZMod 2), Pi.single i (1 : ZMod 2))

/-- The four single-qubit Pauli classes at a fixed position. -/
def rotated3SingleQubitPauli (i : Fin 9) : Fin 4 → PauliLabel (Fin 9)
  | 0 => (0, 0)
  | 1 => rotated3X i
  | 2 => rotated3Z i
  | 3 => rotated3Y i

/-- Explicit lookup table for the 23 distinct nonidentity weight-one
syndromes.  The zero syndrome falls through to the identity correction.  Four
pairs of single-qubit errors share a syndrome; each shared syndrome is listed
once and maps to one minimum-weight representative. -/
def rotated3TableCorr
    (η : (Fin 4 → ZMod 2) × (Fin 4 → ZMod 2)) : PauliLabel (Fin 9) :=
  if η = pauliSyndrome rotated3 (rotated3X 0) then rotated3X 0
  else if η = pauliSyndrome rotated3 (rotated3Z 0) then rotated3Z 0
  else if η = pauliSyndrome rotated3 (rotated3Y 0) then rotated3Y 0
  else if η = pauliSyndrome rotated3 (rotated3X 1) then rotated3X 1
  else if η = pauliSyndrome rotated3 (rotated3Y 1) then rotated3Y 1
  else if η = pauliSyndrome rotated3 (rotated3X 2) then rotated3X 2
  else if η = pauliSyndrome rotated3 (rotated3Z 2) then rotated3Z 2
  else if η = pauliSyndrome rotated3 (rotated3Y 2) then rotated3Y 2
  else if η = pauliSyndrome rotated3 (rotated3X 3) then rotated3X 3
  else if η = pauliSyndrome rotated3 (rotated3Z 3) then rotated3Z 3
  else if η = pauliSyndrome rotated3 (rotated3Y 3) then rotated3Y 3
  else if η = pauliSyndrome rotated3 (rotated3X 4) then rotated3X 4
  else if η = pauliSyndrome rotated3 (rotated3Z 4) then rotated3Z 4
  else if η = pauliSyndrome rotated3 (rotated3Y 4) then rotated3Y 4
  else if η = pauliSyndrome rotated3 (rotated3Z 5) then rotated3Z 5
  else if η = pauliSyndrome rotated3 (rotated3Y 5) then rotated3Y 5
  else if η = pauliSyndrome rotated3 (rotated3Z 6) then rotated3Z 6
  else if η = pauliSyndrome rotated3 (rotated3Y 6) then rotated3Y 6
  else if η = pauliSyndrome rotated3 (rotated3X 7) then rotated3X 7
  else if η = pauliSyndrome rotated3 (rotated3Z 7) then rotated3Z 7
  else if η = pauliSyndrome rotated3 (rotated3Y 7) then rotated3Y 7
  else if η = pauliSyndrome rotated3 (rotated3X 8) then rotated3X 8
  else if η = pauliSyndrome rotated3 (rotated3Y 8) then rotated3Y 8
  else 0

/-- The finite table as a Frozen recovery program. -/
def rotated3TableDecoder : RecoveryProgram rotated3 where
  corr := rotated3TableCorr
  decodeTime := fun _ => 0

/-- Every table correction has the same syndrome as the single-qubit error
that produced it. -/
theorem rotated3_tableDecoder_sameSyndrome (i : Fin 9) (k : Fin 4) :
    pauliSyndrome rotated3
      (rotated3TableCorr (pauliSyndrome rotated3 (rotated3SingleQubitPauli i k))) =
      pauliSyndrome rotated3 (rotated3SingleQubitPauli i k) := by
  fin_cases i <;> fin_cases k <;> decide

/-- The explicit table corrects every single-qubit Pauli error, including
the identity.  A correction is not required to equal the original error: it
only needs the same syndrome and weight at most one.  The residual then has
zero syndrome and weight at most two, hence is a stabilizer because the
distance is three.  This is a finite `d = 3` lookup-table statement, not an
efficient or general decoder. -/
theorem rotated3_tableDecoder_corrects_singleQubitErrors :
    ∀ (i : Fin 9) (k : Fin 4),
      IsStabilizerLabel rotated3
        (residualLabel rotated3TableDecoder (rotated3SingleQubitPauli i k)) := by
  intro i k
  have hsyn : pauliSyndrome rotated3
      (residualLabel rotated3TableDecoder (rotated3SingleQubitPauli i k)) =
      (0, 0) := by
    fin_cases i <;> fin_cases k <;> decide
  have hw : pauliWeight
      (residualLabel rotated3TableDecoder (rotated3SingleQubitPauli i k)).1
      (residualLabel rotated3TableDecoder (rotated3SingleQubitPauli i k)).2 ≤ 2 := by
    fin_cases i <;> fin_cases k <;> decide
  have hd : ((2 * 1 + 1 : Nat) : ℕ∞) ≤ cssDistance rotated3 := by
    rw [rotated3_cssDistance_eq_three]
    norm_num
  exact isStabilizerLabel_of_syndrome_zero rotated3 1
    (residualLabel rotated3TableDecoder (rotated3SingleQubitPauli i k)) hsyn hw hd


end QecReproduction
