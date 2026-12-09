module

public import QuantumInformationStructures.AbsolutePptSpectrum.BoundarySegment
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!

# Separable state saturating the H₁ kernel

On the segment `t ∈ [1/21, 1/11]`, Hildebrand's first block has kernel `(1,1,0)`.
The singular-value vector `(1,1,0)` pairs with `|00⟩ + |11⟩`. The state below is
the corresponding computational-basis matrix: diagonal entries `t` on `|00⟩` and
`|11⟩`, the block `[[2t, -t], [-t, 2t]]` on `|10⟩, |01⟩`, and `segmentTail t` on
the five basis vectors that meet `|2⟩`. Its partial transpose is singular exactly
on `span{|00⟩ + |11⟩}`, while `|22⟩` remains a positive product eigenvector.

The two-qubit compression is PPT, so the settled `2⊗2` theorem makes this one
state separable. That theorem is not re-proved here, and neither is absolute
separability.
-/

@[expose] public section

namespace QuantumInformationStructures.AbsolutePptSpectrum

open Matrix

/-- `n / 3 < 3` for every `n : Fin 9`. -/
theorem fin9_div3_lt (n : Fin 9) : n.1 / 3 < 3 := by
  fin_cases n <;> decide

/-- `n % 3 < 3` for every `n : Fin 9`. -/
theorem fin9_mod3_lt (n : Fin 9) : n.1 % 3 < 3 := by
  fin_cases n <;> decide

/-- Pack a local pair `(r,c)` as the basis index `r + 3c`. -/
def pack9 (r c : Nat) (hr : r < 3) (hc : c < 3) : Fin 9 :=
  ⟨r + 3 * c, by omega⟩

/-- Critical representative for the singular-value vector `(1,1,0)`. -/
def criticalRho (t : ℚ) : Matrix (Fin 9) (Fin 9) ℚ :=
  fun i j =>
    if i = 0 ∧ j = 0 then t
    else if i = 4 ∧ j = 4 then t
    else if i = 1 ∧ j = 1 then 2 * t
    else if i = 3 ∧ j = 3 then 2 * t
    else if (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then -t
    else if i = j ∧ (i = 2 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8) then segmentTail t
    else 0

/-- Partial transpose on `ℂ³ ⊗ ℂ³`, with basis index `i + 3j`. -/
def partialTranspose9 (A : Matrix (Fin 9) (Fin 9) ℚ) : Matrix (Fin 9) (Fin 9) ℚ :=
  fun p q =>
    A (pack9 (p.1 % 3) (q.1 / 3) (fin9_mod3_lt p) (fin9_div3_lt q))
      (pack9 (q.1 % 3) (p.1 / 3) (fin9_mod3_lt q) (fin9_div3_lt p))

/-- Image of `criticalRho` on a rational vector. -/
theorem criticalRho_mulVec (t : ℚ) (v : Fin 9 → ℚ) :
    criticalRho t *ᵥ v = fun i =>
      match i with
      | 0 => t * v 0
      | 1 => 2 * t * v 1 - t * v 3
      | 2 => segmentTail t * v 2
      | 3 => -t * v 1 + 2 * t * v 3
      | 4 => t * v 4
      | 5 => segmentTail t * v 5
      | 6 => segmentTail t * v 6
      | 7 => segmentTail t * v 7
      | 8 => segmentTail t * v 8 := by
  ext i
  fin_cases i
  all_goals
    simp only [Matrix.mulVec, dotProduct]
    rw [sum_fin9]
    simp [criticalRho, sub_eq_add_neg]

/-- Quadratic form of `criticalRho`, written as a sum of squares. -/
theorem criticalRho_quad (t : ℚ) (v : Fin 9 → ℚ) :
    v ⬝ᵥ criticalRho t *ᵥ v =
      t * (v 0 ^ 2 + v 4 ^ 2) + t * (v 1 - v 3) ^ 2 + t * (v 1 ^ 2 + v 3 ^ 2) +
        segmentTail t * (v 2 ^ 2 + v 5 ^ 2 + v 6 ^ 2 + v 7 ^ 2 + v 8 ^ 2) := by
  simp only [dotProduct, criticalRho_mulVec]
  rw [sum_fin9]
  ring

/-- `|00⟩`, eigenvalue `t`. -/
def e00 : Fin 9 → ℚ := ![1, 0, 0, 0, 0, 0, 0, 0, 0]

/-- `|11⟩`, eigenvalue `t`. -/
def e11 : Fin 9 → ℚ := ![0, 0, 0, 0, 1, 0, 0, 0, 0]

/-- `|22⟩`, eigenvalue `segmentTail t` for both `criticalRho` and its transpose. -/
def e22 : Fin 9 → ℚ := ![0, 0, 0, 0, 0, 0, 0, 0, 1]

/-- `|20⟩`. -/
def e20 : Fin 9 → ℚ := ![0, 0, 1, 0, 0, 0, 0, 0, 0]

/-- `|21⟩`. -/
def e21 : Fin 9 → ℚ := ![0, 0, 0, 0, 0, 1, 0, 0, 0]

/-- `|02⟩`. -/
def e02 : Fin 9 → ℚ := ![0, 0, 0, 0, 0, 0, 1, 0, 0]

/-- `|12⟩`. -/
def e12 : Fin 9 → ℚ := ![0, 0, 0, 0, 0, 0, 0, 1, 0]

/-- `|10⟩ + |01⟩`, eigenvalue `t`. -/
def eSym10 : Fin 9 → ℚ := ![0, 1, 0, 1, 0, 0, 0, 0, 0]

/-- `|01⟩ - |10⟩`, eigenvalue `3t`. -/
def eAnti10 : Fin 9 → ℚ := ![0, -1, 0, 1, 0, 0, 0, 0, 0]

theorem critical_eigenvectors (t : ℚ) :
    criticalRho t *ᵥ e00 = t • e00 ∧ criticalRho t *ᵥ e11 = t • e11 ∧
      criticalRho t *ᵥ eSym10 = t • eSym10 ∧
      criticalRho t *ᵥ eAnti10 = (3 * t) • eAnti10 ∧
      criticalRho t *ᵥ e20 = segmentTail t • e20 ∧
      criticalRho t *ᵥ e21 = segmentTail t • e21 ∧
      criticalRho t *ᵥ e02 = segmentTail t • e02 ∧
      criticalRho t *ᵥ e12 = segmentTail t • e12 ∧
      criticalRho t *ᵥ e22 = segmentTail t • e22 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [criticalRho_mulVec]
    ext i
    fin_cases i <;> simp [e00, e11, eSym10, eAnti10, e20, e21, e02, e12, e22, Pi.smul_apply] <;>
      ring

/-- These nine eigenvectors are a basis, so the spectrum is `3t`, five copies of
`segmentTail t`, and three copies of `t`. -/
theorem critical_eigenvectors_independent
    (c0 c11 cs ca c20 c21 c02 c12 c22 : ℚ)
    (h : c0 • e00 + c11 • e11 + cs • eSym10 + ca • eAnti10 + c20 • e20 +
        c21 • e21 + c02 • e02 + c12 • e12 + c22 • e22 = 0) :
    c0 = 0 ∧ c11 = 0 ∧ cs = 0 ∧ ca = 0 ∧ c20 = 0 ∧ c21 = 0 ∧ c02 = 0 ∧
      c12 = 0 ∧ c22 = 0 := by
  have h0 := congr_fun h 0
  have h1 := congr_fun h 1
  have h2 := congr_fun h 2
  have h3 := congr_fun h 3
  have h4 := congr_fun h 4
  have h5 := congr_fun h 5
  have h6 := congr_fun h 6
  have h7 := congr_fun h 7
  have h8 := congr_fun h 8
  simp [e00, e11, eSym10, eAnti10, e20, e21, e02, e12, e22, Pi.add_apply]
    at h0 h1 h2 h3 h4 h5 h6 h7 h8
  constructor
  · exact h0
  constructor
  · exact h4
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · exact h2
  constructor
  · exact h5
  constructor
  · exact h6
  constructor
  · exact h7
  · exact h8

/-- The eigenvalues are the kernel-segment spectrum. -/
theorem critical_matches_segment (t : ℚ) :
    segmentSpectrum t 0 = 3 * t ∧ segmentSpectrum t 8 = t ∧
      segmentSpectrum t 1 = segmentTail t := by
  simp [segmentSpectrum]

/-- At the outer endpoint the `|00⟩` entry is `1/21`, not the flip state's `1/7`. -/
theorem critical_outer_not_flip :
    criticalRho (1 / 21) 0 0 = 1 / 21 ∧ criticalRho (1 / 21) 0 0 ≠ 1 / 7 := by
  constructor
  · simp [criticalRho]
  · norm_num [criticalRho]

/-- Entries of the partial transpose in the basis `i + 3j`. The script checks
this matrix against `partialTranspose9`. -/
def criticalPt (t : ℚ) : Matrix (Fin 9) (Fin 9) ℚ :=
  fun i j =>
    if i = 0 ∧ j = 0 then t
    else if i = 4 ∧ j = 4 then t
    else if (i = 0 ∧ j = 4) ∨ (i = 4 ∧ j = 0) then -t
    else if i = 1 ∧ j = 1 then 2 * t
    else if i = 3 ∧ j = 3 then 2 * t
    else if i = j ∧ (i = 2 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8) then segmentTail t
    else 0

theorem criticalPt_mulVec (t : ℚ) (v : Fin 9 → ℚ) :
    criticalPt t *ᵥ v = fun i =>
      match i with
      | 0 => t * v 0 - t * v 4
      | 1 => 2 * t * v 1
      | 2 => segmentTail t * v 2
      | 3 => 2 * t * v 3
      | 4 => -t * v 0 + t * v 4
      | 5 => segmentTail t * v 5
      | 6 => segmentTail t * v 6
      | 7 => segmentTail t * v 7
      | 8 => segmentTail t * v 8 := by
  ext i
  fin_cases i
  all_goals
    simp only [Matrix.mulVec, dotProduct]
    rw [sum_fin9]
    simp [criticalPt, sub_eq_add_neg]

/-- Partial-transpose quadratic form. -/
theorem criticalPt_quad (t : ℚ) (v : Fin 9 → ℚ) :
    v ⬝ᵥ criticalPt t *ᵥ v =
      t * (v 0 - v 4) ^ 2 + (2 * t) * (v 1 ^ 2 + v 3 ^ 2) +
        segmentTail t * (v 2 ^ 2 + v 5 ^ 2 + v 6 ^ 2 + v 7 ^ 2 + v 8 ^ 2) := by
  simp only [dotProduct, criticalPt_mulVec]
  rw [sum_fin9]
  ring

/-- For `t > 0` and `u > 0`, the partial-transpose form vanishes exactly on
`span{|00⟩ + |11⟩}`. -/
theorem criticalPt_quad_zero {t : ℚ} (ht : 0 < t) (hu : 0 < segmentTail t)
    (v : Fin 9 → ℚ) :
    v ⬝ᵥ criticalPt t *ᵥ v = 0 ↔
      v 0 = v 4 ∧ v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 0 ∧ v 5 = 0 ∧ v 6 = 0 ∧ v 7 = 0 ∧
        v 8 = 0 := by
  rw [criticalPt_quad]
  constructor
  · intro h
    have ht0 : 0 ≤ t := le_of_lt ht
    have hu0 : 0 ≤ segmentTail t := le_of_lt hu
    have ha : 0 ≤ t * (v 0 - v 4) ^ 2 := mul_nonneg ht0 (sq_nonneg _)
    have hb : 0 ≤ (2 * t) * v 1 ^ 2 := mul_nonneg (mul_nonneg (by norm_num) ht0) (sq_nonneg _)
    have hc : 0 ≤ (2 * t) * v 3 ^ 2 := mul_nonneg (mul_nonneg (by norm_num) ht0) (sq_nonneg _)
    have hd : 0 ≤ segmentTail t * v 2 ^ 2 := mul_nonneg hu0 (sq_nonneg _)
    have he : 0 ≤ segmentTail t * v 5 ^ 2 := mul_nonneg hu0 (sq_nonneg _)
    have hf : 0 ≤ segmentTail t * v 6 ^ 2 := mul_nonneg hu0 (sq_nonneg _)
    have hg : 0 ≤ segmentTail t * v 7 ^ 2 := mul_nonneg hu0 (sq_nonneg _)
    have hh : 0 ≤ segmentTail t * v 8 ^ 2 := mul_nonneg hu0 (sq_nonneg _)
    have htail : segmentTail t * v 2 ^ 2 + segmentTail t * v 5 ^ 2 +
        segmentTail t * v 6 ^ 2 + segmentTail t * v 7 ^ 2 + segmentTail t * v 8 ^ 2 = 0 := by
      linarith
    have h2 : segmentTail t * v 2 ^ 2 = 0 := by linarith
    have h5 : segmentTail t * v 5 ^ 2 = 0 := by linarith
    have h6 : segmentTail t * v 6 ^ 2 = 0 := by linarith
    have h7 : segmentTail t * v 7 ^ 2 = 0 := by linarith
    have h8 : segmentTail t * v 8 ^ 2 = 0 := by linarith
    have hdiff : t * (v 0 - v 4) ^ 2 = 0 := by linarith
    have h1 : (2 * t) * v 1 ^ 2 = 0 := by linarith
    have h3 : (2 * t) * v 3 ^ 2 = 0 := by linarith
    have hdiff0 : (v 0 - v 4) ^ 2 = 0 := (mul_eq_zero.mp hdiff).resolve_left (ne_of_gt ht)
    have hv1 : v 1 ^ 2 = 0 := by
      have h2t : (2 : ℚ) * t ≠ 0 := mul_ne_zero (by norm_num) (ne_of_gt ht)
      exact (mul_eq_zero.mp h1).resolve_left h2t
    have hv3 : v 3 ^ 2 = 0 := by
      have h2t : (2 : ℚ) * t ≠ 0 := mul_ne_zero (by norm_num) (ne_of_gt ht)
      exact (mul_eq_zero.mp h3).resolve_left h2t
    have hv2 : v 2 ^ 2 = 0 := (mul_eq_zero.mp h2).resolve_left (ne_of_gt hu)
    have hv5 : v 5 ^ 2 = 0 := (mul_eq_zero.mp h5).resolve_left (ne_of_gt hu)
    have hv6 : v 6 ^ 2 = 0 := (mul_eq_zero.mp h6).resolve_left (ne_of_gt hu)
    have hv7 : v 7 ^ 2 = 0 := (mul_eq_zero.mp h7).resolve_left (ne_of_gt hu)
    have hv8 : v 8 ^ 2 = 0 := (mul_eq_zero.mp h8).resolve_left (ne_of_gt hu)
    refine ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp hdiff0), sq_eq_zero_iff.mp hv1,
      sq_eq_zero_iff.mp hv2, sq_eq_zero_iff.mp hv3, sq_eq_zero_iff.mp hv5,
      sq_eq_zero_iff.mp hv6, sq_eq_zero_iff.mp hv7, sq_eq_zero_iff.mp hv8⟩
  · intro h
    rcases h with ⟨h04, h1, h2, h3, h5, h6, h7, h8⟩
    simp [h04, h1, h2, h3, h5, h6, h7, h8]

/-- `|00⟩ + |11⟩` is a kernel vector of the partial transpose. -/
theorem criticalPt_kernel_vector (t : ℚ) :
    criticalPt t *ᵥ ![1, 0, 0, 0, 1, 0, 0, 0, 0] = 0 := by
  rw [criticalPt_mulVec]
  ext i
  fin_cases i <;> simp

/-- `|22⟩` is a product eigenvector of eigenvalue `segmentTail t`. -/
theorem criticalPt_on_e22 (t : ℚ) :
    criticalPt t *ᵥ e22 = segmentTail t • e22 := by
  rw [criticalPt_mulVec]
  ext i
  fin_cases i <;> simp [e22, Pi.smul_apply]

theorem criticalPt_nonneg {t : ℚ} (ht : 0 ≤ t) (hu : 0 ≤ segmentTail t) (v : Fin 9 → ℚ) :
    0 ≤ v ⬝ᵥ criticalPt t *ᵥ v := by
  rw [criticalPt_quad]
  exact add_nonneg (add_nonneg (mul_nonneg ht (sq_nonneg _))
    (mul_nonneg (mul_nonneg (by norm_num) ht) (add_nonneg (sq_nonneg _) (sq_nonneg _))))
    (mul_nonneg hu (add_nonneg (add_nonneg (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
      (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _)))

end QuantumInformationStructures.AbsolutePptSpectrum
