module

public import QuantumInformationStructures.AbsolutePptSpectrum.TwoOneOneKernel
public import QuantumInformationStructures.AbsolutePptSpectrum.CriticalKernel
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!

# One state saturating the kernel `(2,1,1)`

The singular-value vector `(2,1,1)` is placed at `2|00⟩ + |11⟩ + |22⟩`.
Pairing `(4,4,2⁶,1)/21` with the eigenvalues of the partial transpose of that
rank-one matrix gives one computational-basis state. Its partial-transpose
quadratic form is

`(1/21)((v₀₀ - v₁₁ - v₂₂)² + (v₁₁ - v₂₂)²) + (1/7)(v₁₀² + v₂₀² + v₀₁² + v₀₂²) + (2/21)(v₂₁² + v₁₂²)`.

The kernel is `span{2|00⟩ + |11⟩ + |22⟩}`. That vector is not a product
vector. `|12⟩` is a product eigenvector of eigenvalue `2/21`. The state
meets all three local levels. Its separability is left open here.
-/

@[expose] public section

namespace QuantumInformationStructures.AbsolutePptSpectrum

open Matrix

theorem twoOneOne_state_spectrum :
    twoOneOneSpectrum 0 = 4 / 21 ∧ twoOneOneSpectrum 8 = 1 / 21 ∧
      twoOneOneSpectrum 4 = 2 / 21 := by
  simp [twoOneOneSpectrum]

/-- Computational-basis state saturating `(2,1,1)` on `(4,4,2⁶,1)/21`. -/
def twoOneOneRho : Matrix (Fin 9) (Fin 9) ℚ :=
  fun i j =>
    if i = 0 ∧ j = 0 then 1 / 21
    else if (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 2) ∨ (i = 3 ∧ j = 3) ∨ (i = 6 ∧ j = 6) then
      3 / 21
    else if (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) ∨ (i = 2 ∧ j = 6) ∨ (i = 6 ∧ j = 2) then
      -1 / 21
    else if i = j ∧ (i = 4 ∨ i = 5 ∨ i = 7 ∨ i = 8) then 2 / 21
    else 0

/-- Partial transpose of `twoOneOneRho` in the basis `i + 3j`. -/
def twoOneOnePt : Matrix (Fin 9) (Fin 9) ℚ :=
  fun i j =>
    if i = 0 ∧ j = 0 then 1 / 21
    else if (i = 0 ∧ j = 4) ∨ (i = 4 ∧ j = 0) ∨ (i = 0 ∧ j = 8) ∨ (i = 8 ∧ j = 0) then
      -1 / 21
    else if (i = 4 ∧ j = 4) ∨ (i = 8 ∧ j = 8) ∨ (i = 5 ∧ j = 5) ∨ (i = 7 ∧ j = 7) then
      2 / 21
    else if i = j ∧ (i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 6) then 3 / 21
    else 0

/-- The explicit matrix agrees with the shared partial transpose on every entry. -/
theorem twoOneOnePt_eq_partialTranspose : twoOneOnePt = partialTranspose9 twoOneOneRho := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem twoOneOneRho_trace : ∑ i : Fin 9, twoOneOneRho i i = 1 := by
  rw [sum_fin9]
  simp [twoOneOneRho]
  norm_num

theorem twoOneOneRho_mulVec (v : Fin 9 → ℚ) :
    twoOneOneRho *ᵥ v = fun i =>
      match i with
      | 0 => (1 / 21) * v 0
      | 1 => (3 / 21) * v 1 + (-1) / 21 * v 3
      | 2 => (3 / 21) * v 2 + (-1) / 21 * v 6
      | 3 => (-1) / 21 * v 1 + (3 / 21) * v 3
      | 4 => (2 / 21) * v 4
      | 5 => (2 / 21) * v 5
      | 6 => (-1) / 21 * v 2 + (3 / 21) * v 6
      | 7 => (2 / 21) * v 7
      | 8 => (2 / 21) * v 8 := by
  ext i
  fin_cases i
  all_goals
    simp only [Matrix.mulVec, dotProduct]
    rw [sum_fin9]
    simp [twoOneOneRho]

theorem twoOneOnePt_mulVec (v : Fin 9 → ℚ) :
    twoOneOnePt *ᵥ v = fun i =>
      match i with
      | 0 => (1 / 21) * v 0 + (-1) / 21 * v 4 + (-1) / 21 * v 8
      | 1 => (3 / 21) * v 1
      | 2 => (3 / 21) * v 2
      | 3 => (3 / 21) * v 3
      | 4 => (-1) / 21 * v 0 + (2 / 21) * v 4
      | 5 => (2 / 21) * v 5
      | 6 => (3 / 21) * v 6
      | 7 => (2 / 21) * v 7
      | 8 => (-1) / 21 * v 0 + (2 / 21) * v 8 := by
  ext i
  fin_cases i
  all_goals
    simp only [Matrix.mulVec, dotProduct]
    rw [sum_fin9]
    simp [twoOneOnePt]

theorem twoOneOnePt_quad (v : Fin 9 → ℚ) :
    v ⬝ᵥ twoOneOnePt *ᵥ v =
      (1 / 21) * (v 0 - v 4 - v 8) ^ 2 + (1 / 21) * (v 4 - v 8) ^ 2 +
        (3 / 21) * v 1 ^ 2 + (3 / 21) * v 2 ^ 2 + (3 / 21) * v 3 ^ 2 +
        (3 / 21) * v 6 ^ 2 + (2 / 21) * v 5 ^ 2 + (2 / 21) * v 7 ^ 2 := by
  simp only [dotProduct, twoOneOnePt_mulVec]
  rw [sum_fin9]
  ring

theorem twoOneOnePt_nonneg (v : Fin 9 → ℚ) : 0 ≤ v ⬝ᵥ twoOneOnePt *ᵥ v := by
  rw [twoOneOnePt_quad]
  repeat apply add_nonneg
  all_goals exact mul_nonneg (by norm_num) (sq_nonneg _)

theorem twoOneOnePt_quad_zero (v : Fin 9 → ℚ) :
    v ⬝ᵥ twoOneOnePt *ᵥ v = 0 ↔
      v 0 = 2 * v 4 ∧ v 8 = v 4 ∧ v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 0 ∧ v 5 = 0 ∧
        v 6 = 0 ∧ v 7 = 0 := by
  rw [twoOneOnePt_quad]
  constructor
  · intro h
    have h04 : 0 ≤ (1 / 21) * (v 0 - v 4 - v 8) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
    have h48 : 0 ≤ (1 / 21) * (v 4 - v 8) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
    have h1 : 0 ≤ (3 / 21) * v 1 ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
    have h2 : 0 ≤ (3 / 21) * v 2 ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
    have h3 : 0 ≤ (3 / 21) * v 3 ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
    have h6 : 0 ≤ (3 / 21) * v 6 ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
    have h5 : 0 ≤ (2 / 21) * v 5 ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
    have h7 : 0 ≤ (2 / 21) * v 7 ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
    have hz04 : (1 / 21) * (v 0 - v 4 - v 8) ^ 2 = 0 := by linarith
    have hz48 : (1 / 21) * (v 4 - v 8) ^ 2 = 0 := by linarith
    have hz1 : (3 / 21) * v 1 ^ 2 = 0 := by linarith
    have hz2 : (3 / 21) * v 2 ^ 2 = 0 := by linarith
    have hz3 : (3 / 21) * v 3 ^ 2 = 0 := by linarith
    have hz6 : (3 / 21) * v 6 ^ 2 = 0 := by linarith
    have hz5 : (2 / 21) * v 5 ^ 2 = 0 := by linarith
    have hz7 : (2 / 21) * v 7 ^ 2 = 0 := by linarith
    have hd04 : (v 0 - v 4 - v 8) ^ 2 = 0 :=
      (mul_eq_zero.mp hz04).resolve_left (by norm_num)
    have hd48 : (v 4 - v 8) ^ 2 = 0 :=
      (mul_eq_zero.mp hz48).resolve_left (by norm_num)
    have hv1 : v 1 ^ 2 = 0 := (mul_eq_zero.mp hz1).resolve_left (by norm_num)
    have hv2 : v 2 ^ 2 = 0 := (mul_eq_zero.mp hz2).resolve_left (by norm_num)
    have hv3 : v 3 ^ 2 = 0 := (mul_eq_zero.mp hz3).resolve_left (by norm_num)
    have hv6 : v 6 ^ 2 = 0 := (mul_eq_zero.mp hz6).resolve_left (by norm_num)
    have hv5 : v 5 ^ 2 = 0 := (mul_eq_zero.mp hz5).resolve_left (by norm_num)
    have hv7 : v 7 ^ 2 = 0 := (mul_eq_zero.mp hz7).resolve_left (by norm_num)
    refine ⟨?_, ?_, sq_eq_zero_iff.mp hv1, sq_eq_zero_iff.mp hv2, sq_eq_zero_iff.mp hv3,
      sq_eq_zero_iff.mp hv5, sq_eq_zero_iff.mp hv6, sq_eq_zero_iff.mp hv7⟩
    · linarith [sq_eq_zero_iff.mp hd04, sq_eq_zero_iff.mp hd48]
    · linarith [sq_eq_zero_iff.mp hd48]
  · intro h
    rcases h with ⟨h0, h8, h1, h2, h3, h5, h6, h7⟩
    simp [h0, h8, h1, h2, h3, h5, h6, h7]
    ring

/-- `2|00⟩ + |11⟩ + |22⟩` is a kernel vector of the partial transpose. -/
theorem twoOneOnePt_kernel_vector :
    twoOneOnePt *ᵥ ![2, 0, 0, 0, 1, 0, 0, 0, 1] = 0 := by
  rw [twoOneOnePt_mulVec]
  ext i
  fin_cases i <;> simp <;> norm_num

/-- The same vector is not a product vector: one coefficient minor equals `2`. -/
theorem twoOneOne_kernel_not_product :
    let v : Fin 9 → ℚ := ![2, 0, 0, 0, 1, 0, 0, 0, 1]
    v 0 * v 4 - v 3 * v 1 = 2 := by
  simp

def twoOneOneE00 : Fin 9 → ℚ := ![1, 0, 0, 0, 0, 0, 0, 0, 0]

def twoOneOneE11 : Fin 9 → ℚ := ![0, 0, 0, 0, 1, 0, 0, 0, 0]

def twoOneOneE22 : Fin 9 → ℚ := ![0, 0, 0, 0, 0, 0, 0, 0, 1]

def twoOneOneE21 : Fin 9 → ℚ := ![0, 0, 0, 0, 0, 1, 0, 0, 0]

def twoOneOneE12 : Fin 9 → ℚ := ![0, 0, 0, 0, 0, 0, 0, 1, 0]

def twoOneOneESym01 : Fin 9 → ℚ := ![0, 1, 0, 1, 0, 0, 0, 0, 0]

def twoOneOneEAnti01 : Fin 9 → ℚ := ![0, -1, 0, 1, 0, 0, 0, 0, 0]

def twoOneOneESym02 : Fin 9 → ℚ := ![0, 0, 1, 0, 0, 0, 1, 0, 0]

def twoOneOneEAnti02 : Fin 9 → ℚ := ![0, 0, -1, 0, 0, 0, 1, 0, 0]

theorem twoOneOne_eigenvectors :
    twoOneOneRho *ᵥ twoOneOneE00 = (fun i => (1 / 21) * twoOneOneE00 i) ∧
      twoOneOneRho *ᵥ twoOneOneEAnti01 = (fun i => (4 / 21) * twoOneOneEAnti01 i) ∧
      twoOneOneRho *ᵥ twoOneOneEAnti02 = (fun i => (4 / 21) * twoOneOneEAnti02 i) ∧
      twoOneOneRho *ᵥ twoOneOneESym01 = (fun i => (2 / 21) * twoOneOneESym01 i) ∧
      twoOneOneRho *ᵥ twoOneOneESym02 = (fun i => (2 / 21) * twoOneOneESym02 i) ∧
      twoOneOneRho *ᵥ twoOneOneE11 = (fun i => (2 / 21) * twoOneOneE11 i) ∧
      twoOneOneRho *ᵥ twoOneOneE21 = (fun i => (2 / 21) * twoOneOneE21 i) ∧
      twoOneOneRho *ᵥ twoOneOneE12 = (fun i => (2 / 21) * twoOneOneE12 i) ∧
      twoOneOneRho *ᵥ twoOneOneE22 = (fun i => (2 / 21) * twoOneOneE22 i) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [twoOneOneRho_mulVec]
    ext i
    fin_cases i <;>
      simp [twoOneOneE00, twoOneOneEAnti01, twoOneOneEAnti02, twoOneOneESym01,
        twoOneOneESym02, twoOneOneE11, twoOneOneE21, twoOneOneE12, twoOneOneE22] <;>
      norm_num

/-- `|12⟩` is a product eigenvector, so it lies in the range. -/
theorem twoOneOne_on_e12 :
    twoOneOneRho *ᵥ twoOneOneE12 = fun i => (2 / 21) * twoOneOneE12 i := by
  rw [twoOneOneRho_mulVec]
  ext i
  fin_cases i <;> simp [twoOneOneE12]

end QuantumInformationStructures.AbsolutePptSpectrum
