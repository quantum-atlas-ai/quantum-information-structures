module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic

/-!
# Threshold-recursion mathematical kernel

This file isolates the real-analysis recurrence

`failSeq C p 0 = p`,
`failSeq C p (n+1) = C * (failSeq C p n)^2`.

For `C ≠ 0` it has the closed form
`failSeq C p n = (C*p)^(2^n) / C`.  Consequently, if `0 < C` and
`C*p < 1`, then `failSeq C p n → 0` as `n → ∞`.

The constant `C` is the formal "constant factor per level" and `1/C` is the
threshold of this recurrence.  This is a mathematical kernel only: it does not
model a quantum noise channel, fault-tolerant gadgets, a decoder, or a map
from physical to logical error rates, and it is not a quantum threshold
theorem.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace QecReproduction

namespace ThresholdRecursion

/-- The level-to-level failure probability recurrence
`x_{n+1} = C * x_n^2` with initial value `p`. -/
noncomputable def failSeq (C p : ℝ) : ℕ → ℝ
  | 0 => p
  | n + 1 => C * (failSeq C p n) ^ 2

/-- Closed form of the threshold recurrence for nonzero `C`. -/
theorem failSeq_closed_form (C p : ℝ) (hC : C ≠ 0) (n : ℕ) :
    failSeq C p n = (C * p) ^ (2 ^ n) / C := by
  induction n with
  | zero =>
      simp [failSeq]
      field_simp [hC]
  | succ n ih =>
      rw [failSeq, ih]
      have hpow : (C * p) ^ (2 ^ (n + 1)) = ((C * p) ^ (2 ^ n)) ^ 2 := by
        rw [pow_succ, pow_mul]
      rw [hpow]
      field_simp [hC]

/-- Nonnegativity of every level when the initial value and `C` are
nonnegative. -/
theorem failSeq_nonneg (C p : ℝ) (hp : 0 ≤ p) (hC : 0 < C) :
    ∀ n : ℕ, 0 ≤ failSeq C p n := by
  intro n
  induction n with
  | zero => simpa [failSeq] using hp
  | succ n ih =>
      rw [failSeq]
      exact mul_nonneg (le_of_lt hC) (sq_nonneg (failSeq C p n))

/-- Main threshold-recursion convergence theorem: below `p < 1/C`, increasing
the number of levels drives the recurrence to zero. -/
theorem failSeq_tends_to_zero (C p : ℝ) (hp : 0 < p) (hC : 0 < C)
    (hCp : C * p < 1) :
    Filter.Tendsto (failSeq C p) Filter.atTop (nhds 0) := by
  have hCne : C ≠ 0 := ne_of_gt hC
  have hnonneg : 0 ≤ C * p := mul_nonneg (le_of_lt hC) (le_of_lt hp)
  have hpow : Filter.Tendsto (fun m : ℕ => (C * p) ^ m)
      Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hnonneg hCp
  have hdouble : Filter.Tendsto (fun n : ℕ => (2 : ℕ) ^ n)
      Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℕ) < 2)
  have hcomp : Filter.Tendsto (fun n : ℕ => (C * p) ^ (2 ^ n))
      Filter.atTop (nhds 0) :=
    hpow.comp hdouble
  have hdiv : Filter.Tendsto (fun n : ℕ => (C * p) ^ (2 ^ n) / C)
      Filter.atTop (nhds (0 / C)) :=
    hcomp.div_const C
  have hlim : Filter.Tendsto (fun n : ℕ => (C * p) ^ (2 ^ n) / C)
      Filter.atTop (nhds 0) := by
    simpa [zero_div] using hdiv
  have hfun : (fun n : ℕ => failSeq C p n) =
      fun n : ℕ => (C * p) ^ (2 ^ n) / C := by
    funext n
    exact failSeq_closed_form C p hCne n
  simpa [hfun] using hlim


/-- Explicit `p < 1/C` form of the threshold-recursion convergence theorem. -/
theorem failSeq_tends_to_zero_of_lt_inv (C p : ℝ) (hp : 0 < p) (hC : 0 < C)
    (hpC : p < 1 / C) :
    Filter.Tendsto (failSeq C p) Filter.atTop (nhds 0) := by
  apply failSeq_tends_to_zero C p hp hC
  have h : C * p < C * (1 / C) := mul_lt_mul_of_pos_left hpC hC
  have h1 : C * C⁻¹ = 1 := by
    field_simp [ne_of_gt hC]
  simpa [h1] using h

end ThresholdRecursion

end QecReproduction
