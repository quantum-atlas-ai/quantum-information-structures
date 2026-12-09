module

public import QuantumInformationStructures.AbsolutePptSpectrum.TwoOneKernel
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!

# One state saturating the kernel `(2,1,0)`

The singular-value vector `(2,1,0)` is placed at `2|00⟩ + |11⟩`. Pairing
`(8,4⁷,1)/37` with the eigenvalues of the partial transpose of that rank-one
matrix gives one computational-basis state. Its partial-transpose quadratic
form is `(1/37)(v₀₀ - 2 v₁₁)² + (6/37)(v₁₀² + v₀₁²) + (4/37)` times the five
basis vectors that meet `|2⟩`. The kernel is `span{2|00⟩ + |11⟩}`, while
`|22⟩` has eigenvalue `4/37`.

The two-qubit compression is PPT, so the settled `2⊗2` theorem makes this one
state separable. That theorem is not re-proved here. The state is not an
entanglement witness and does not decide absolute separability.
-/

@[expose] public section

namespace QuantumInformationStructures.AbsolutePptSpectrum

open Matrix

/-- Computational-basis state saturating `(2,1,0)` on `(8,4⁷,1)/37`. -/
def twoOneRho : Matrix (Fin 9) (Fin 9) ℚ :=
  fun i j =>
    if i = 0 ∧ j = 0 then 1 / 37
    else if i = 4 ∧ j = 4 then 4 / 37
    else if i = 1 ∧ j = 1 then 6 / 37
    else if i = 3 ∧ j = 3 then 6 / 37
    else if (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then -2 / 37
    else if i = j ∧ (i = 2 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8) then 4 / 37
    else 0

/-- Partial transpose of `twoOneRho` in the basis `i + 3j`. -/
def twoOnePt : Matrix (Fin 9) (Fin 9) ℚ :=
  fun i j =>
    if i = 0 ∧ j = 0 then 1 / 37
    else if i = 4 ∧ j = 4 then 4 / 37
    else if (i = 0 ∧ j = 4) ∨ (i = 4 ∧ j = 0) then -2 / 37
    else if i = 1 ∧ j = 1 then 6 / 37
    else if i = 3 ∧ j = 3 then 6 / 37
    else if i = j ∧ (i = 2 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8) then 4 / 37
    else 0

theorem twoOneRho_mulVec (v : Fin 9 → ℚ) :
    twoOneRho *ᵥ v = fun i =>
      match i with
      | 0 => (1 / 37) * v 0
      | 1 => (6 / 37) * v 1 + (-2) / 37 * v 3
      | 2 => (4 / 37) * v 2
      | 3 => (-2) / 37 * v 1 + (6 / 37) * v 3
      | 4 => (4 / 37) * v 4
      | 5 => (4 / 37) * v 5
      | 6 => (4 / 37) * v 6
      | 7 => (4 / 37) * v 7
      | 8 => (4 / 37) * v 8 := by
  ext i
  fin_cases i
  all_goals
    simp only [Matrix.mulVec, dotProduct]
    rw [sum_fin9]
    simp [twoOneRho]

theorem twoOnePt_mulVec (v : Fin 9 → ℚ) :
    twoOnePt *ᵥ v = fun i =>
      match i with
      | 0 => (1 / 37) * v 0 + (-2) / 37 * v 4
      | 1 => (6 / 37) * v 1
      | 2 => (4 / 37) * v 2
      | 3 => (6 / 37) * v 3
      | 4 => (-2) / 37 * v 0 + (4 / 37) * v 4
      | 5 => (4 / 37) * v 5
      | 6 => (4 / 37) * v 6
      | 7 => (4 / 37) * v 7
      | 8 => (4 / 37) * v 8 := by
  ext i
  fin_cases i
  all_goals
    simp only [Matrix.mulVec, dotProduct]
    rw [sum_fin9]
    simp [twoOnePt]

theorem twoOnePt_quad (v : Fin 9 → ℚ) :
    v ⬝ᵥ twoOnePt *ᵥ v =
      (1 / 37) * (v 0 - 2 * v 4) ^ 2 + (6 / 37) * (v 1 ^ 2 + v 3 ^ 2) +
        (4 / 37) * (v 2 ^ 2 + v 5 ^ 2 + v 6 ^ 2 + v 7 ^ 2 + v 8 ^ 2) := by
  simp only [dotProduct, twoOnePt_mulVec]
  rw [sum_fin9]
  ring

theorem twoOnePt_nonneg (v : Fin 9 → ℚ) : 0 ≤ v ⬝ᵥ twoOnePt *ᵥ v := by
  rw [twoOnePt_quad]
  exact add_nonneg
    (add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
      (mul_nonneg (by norm_num) (add_nonneg (sq_nonneg _) (sq_nonneg _))))
    (mul_nonneg (by norm_num)
      (add_nonneg (add_nonneg (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
        (sq_nonneg _)) (sq_nonneg _)))

theorem twoOnePt_quad_zero (v : Fin 9 → ℚ) :
    v ⬝ᵥ twoOnePt *ᵥ v = 0 ↔
      v 0 = 2 * v 4 ∧ v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 0 ∧ v 5 = 0 ∧ v 6 = 0 ∧ v 7 = 0 ∧
        v 8 = 0 := by
  rw [twoOnePt_quad]
  constructor
  · intro h
    have ha : 0 ≤ (1 / 37) * (v 0 - 2 * v 4) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
    have hb : 0 ≤ (6 / 37) * v 1 ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
    have hc : 0 ≤ (6 / 37) * v 3 ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
    have hd : 0 ≤ (4 / 37) * v 2 ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
    have he : 0 ≤ (4 / 37) * v 5 ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
    have hf : 0 ≤ (4 / 37) * v 6 ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
    have hg : 0 ≤ (4 / 37) * v 7 ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
    have hh : 0 ≤ (4 / 37) * v 8 ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
    have hdiff : (1 / 37) * (v 0 - 2 * v 4) ^ 2 = 0 := by linarith
    have h1 : (6 / 37) * v 1 ^ 2 = 0 := by linarith
    have h3 : (6 / 37) * v 3 ^ 2 = 0 := by linarith
    have h2 : (4 / 37) * v 2 ^ 2 = 0 := by linarith
    have h5 : (4 / 37) * v 5 ^ 2 = 0 := by linarith
    have h6 : (4 / 37) * v 6 ^ 2 = 0 := by linarith
    have h7 : (4 / 37) * v 7 ^ 2 = 0 := by linarith
    have h8 : (4 / 37) * v 8 ^ 2 = 0 := by linarith
    have hdiff0 : (v 0 - 2 * v 4) ^ 2 = 0 :=
      (mul_eq_zero.mp hdiff).resolve_left (by norm_num)
    have hv1 : v 1 ^ 2 = 0 := (mul_eq_zero.mp h1).resolve_left (by norm_num)
    have hv3 : v 3 ^ 2 = 0 := (mul_eq_zero.mp h3).resolve_left (by norm_num)
    have hv2 : v 2 ^ 2 = 0 := (mul_eq_zero.mp h2).resolve_left (by norm_num)
    have hv5 : v 5 ^ 2 = 0 := (mul_eq_zero.mp h5).resolve_left (by norm_num)
    have hv6 : v 6 ^ 2 = 0 := (mul_eq_zero.mp h6).resolve_left (by norm_num)
    have hv7 : v 7 ^ 2 = 0 := (mul_eq_zero.mp h7).resolve_left (by norm_num)
    have hv8 : v 8 ^ 2 = 0 := (mul_eq_zero.mp h8).resolve_left (by norm_num)
    refine ⟨?_, sq_eq_zero_iff.mp hv1, sq_eq_zero_iff.mp hv2, sq_eq_zero_iff.mp hv3,
      sq_eq_zero_iff.mp hv5, sq_eq_zero_iff.mp hv6, sq_eq_zero_iff.mp hv7,
      sq_eq_zero_iff.mp hv8⟩
    linarith [sq_eq_zero_iff.mp hdiff0]
  · intro h
    rcases h with ⟨h04, h1, h2, h3, h5, h6, h7, h8⟩
    simp [h04, h1, h2, h3, h5, h6, h7, h8]

/-- `2|00⟩ + |11⟩` is a kernel vector of the partial transpose. -/
theorem twoOnePt_kernel_vector :
    twoOnePt *ᵥ ![2, 0, 0, 0, 1, 0, 0, 0, 0] = 0 := by
  rw [twoOnePt_mulVec]
  ext i
  fin_cases i <;> simp <;> norm_num

def twoOneE00 : Fin 9 → ℚ := ![1, 0, 0, 0, 0, 0, 0, 0, 0]

def twoOneE11 : Fin 9 → ℚ := ![0, 0, 0, 0, 1, 0, 0, 0, 0]

def twoOneE22 : Fin 9 → ℚ := ![0, 0, 0, 0, 0, 0, 0, 0, 1]

def twoOneE20 : Fin 9 → ℚ := ![0, 0, 1, 0, 0, 0, 0, 0, 0]

def twoOneE21 : Fin 9 → ℚ := ![0, 0, 0, 0, 0, 1, 0, 0, 0]

def twoOneE02 : Fin 9 → ℚ := ![0, 0, 0, 0, 0, 0, 1, 0, 0]

def twoOneE12 : Fin 9 → ℚ := ![0, 0, 0, 0, 0, 0, 0, 1, 0]

def twoOneESym : Fin 9 → ℚ := ![0, 1, 0, 1, 0, 0, 0, 0, 0]

def twoOneEAnti : Fin 9 → ℚ := ![0, -1, 0, 1, 0, 0, 0, 0, 0]

theorem twoOne_eigenvectors :
    twoOneRho *ᵥ twoOneE00 = (fun i => (1 / 37) * twoOneE00 i) ∧
      twoOneRho *ᵥ twoOneE11 = (fun i => (4 / 37) * twoOneE11 i) ∧
      twoOneRho *ᵥ twoOneESym = (fun i => (4 / 37) * twoOneESym i) ∧
      twoOneRho *ᵥ twoOneEAnti = (fun i => (8 / 37) * twoOneEAnti i) ∧
      twoOneRho *ᵥ twoOneE20 = (fun i => (4 / 37) * twoOneE20 i) ∧
      twoOneRho *ᵥ twoOneE21 = (fun i => (4 / 37) * twoOneE21 i) ∧
      twoOneRho *ᵥ twoOneE02 = (fun i => (4 / 37) * twoOneE02 i) ∧
      twoOneRho *ᵥ twoOneE12 = (fun i => (4 / 37) * twoOneE12 i) ∧
      twoOneRho *ᵥ twoOneE22 = (fun i => (4 / 37) * twoOneE22 i) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [twoOneRho_mulVec]
    ext i
    fin_cases i <;>
      simp [twoOneE00, twoOneE11, twoOneESym, twoOneEAnti, twoOneE20, twoOneE21,
        twoOneE02, twoOneE12, twoOneE22] <;>
      norm_num

/-- `|22⟩` lies in the range of the partial transpose, with eigenvalue `4/37`. -/
theorem twoOnePt_on_e22 :
    twoOnePt *ᵥ twoOneE22 = fun i => (4 / 37) * twoOneE22 i := by
  rw [twoOnePt_mulVec]
  ext i
  fin_cases i <;> simp [twoOneE22]

/-- The corner of the two-qubit compression has partial-transpose determinant
`0` and trace `5/37`. -/
theorem twoOne_compression_corner :
    (1 / 37) * (4 / 37) - (2 / 37) * (2 / 37) = 0 ∧ (1 / 37) + (4 / 37) = 5 / 37 := by
  constructor <;> norm_num

end QuantumInformationStructures.AbsolutePptSpectrum
