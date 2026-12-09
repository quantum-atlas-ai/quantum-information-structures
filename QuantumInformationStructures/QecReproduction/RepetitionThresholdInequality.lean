module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic

/-!
# Finite majority-vote threshold inequalities for the repetition code

For a classical bit-flip channel with error probability `p`, the probability
that a length-3 majority vote is wrong is

`P3 p = 3 p^2 (1-p) + p^3`.

This file proves the finite inequalities `P3 p < p`, `P5 p < p`, and
`P7 p < p` for `0 < p < 1/2`, and records the threshold equalities at
`p = 1/2`.  It also defines the general odd-length tail `Podd t p`; the
general binomial-tail recurrence is documented as the remaining gap.  These
are classical finite calculations only; they are not a quantum threshold
theorem, a surface-code threshold, or a decoder correctness theorem.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace QecReproduction

namespace RepetitionThreshold

/-- Majority-vote error probability for the length-3 repetition code. -/
def P3 (p : ℝ) : ℝ := 3 * p ^ 2 * (1 - p) + p ^ 3

/-- Majority-vote error probability for the length-5 repetition code. -/
def P5 (p : ℝ) : ℝ :=
  10 * p ^ 3 * (1 - p) ^ 2 + 5 * p ^ 4 * (1 - p) + p ^ 5

/-- At `p = 1/2` the length-3 majority vote has the same error probability as
the physical bit. -/
theorem repetition3_threshold_at_half : P3 (1 / 2) = 1 / 2 := by
  norm_num [P3]

/-- Below `p = 1/2`, the length-3 majority vote strictly improves the
classical bit-flip error probability. -/
theorem repetition3_improves_below_half {p : ℝ} (h0 : 0 < p) (h1 : p < 1 / 2) :
    P3 p < p := by
  have hfac : p - P3 p = p * (1 - p) * (1 - 2 * p) := by
    unfold P3
    ring
  have h1p : 0 < 1 - p := by linarith
  have h2p : 0 < 1 - 2 * p := by linarith
  have hprod : 0 < p * (1 - p) * (1 - 2 * p) := by
    exact mul_pos (mul_pos h0 h1p) h2p
  have : 0 < p - P3 p := by
    rw [hfac]
    exact hprod
  linarith

/-- At `p = 1/2` the length-5 majority vote also has the same error
probability as the physical bit. -/
theorem repetition5_threshold_at_half : P5 (1 / 2) = 1 / 2 := by
  norm_num [P5]

/-- Below `p = 1/2`, the length-5 majority vote strictly improves the
classical bit-flip error probability. -/
theorem repetition5_improves_below_half {p : ℝ} (h0 : 0 < p) (h1 : p < 1 / 2) :
    P5 p < p := by
  have hfac : p - P5 p = p * (1 - p) * (1 - 2 * p) *
      (1 + 3 * p - 3 * p ^ 2) := by
    unfold P5
    ring
  have hlast : 0 < 1 + 3 * p - 3 * p ^ 2 := by
    nlinarith [sq_nonneg (p - 1 / 2), h0, h1]
  have h1p : 0 < 1 - p := by linarith
  have h2p : 0 < 1 - 2 * p := by linarith
  have hprod : 0 < p * (1 - p) * (1 - 2 * p) *
      (1 + 3 * p - 3 * p ^ 2) := by
    exact mul_pos (mul_pos (mul_pos h0 h1p) h2p) hlast
  have : 0 < p - P5 p := by
    rw [hfac]
    exact hprod
  linarith

/-- Majority-vote error probability for the length-7 repetition code. -/
def P7 (p : ℝ) : ℝ :=
  35 * p ^ 4 * (1 - p) ^ 3 + 21 * p ^ 5 * (1 - p) ^ 2 +
    7 * p ^ 6 * (1 - p) + p ^ 7

/-- At `p = 1/2` the length-7 majority vote has the same error probability as
the physical bit. -/
theorem repetition7_threshold_at_half : P7 (1 / 2) = 1 / 2 := by
  norm_num [P7]

/-- Below `p = 1/2`, the length-7 majority vote strictly improves the
classical bit-flip error probability. -/
theorem repetition7_improves_below_half {p : ℝ} (h0 : 0 < p) (h1 : p < 1 / 2) :
    P7 p < p := by
  have hfac : p - P7 p =
      p * (1 - p) * (1 - 2 * p) *
        (10 * p ^ 4 - 20 * p ^ 3 + 7 * p ^ 2 + 3 * p + 1) := by
    unfold P7
    ring
  have hlast : 0 < 10 * p ^ 4 - 20 * p ^ 3 + 7 * p ^ 2 + 3 * p + 1 := by
    nlinarith [sq_nonneg (p - 1 / 2), sq_nonneg (p ^ 2 - p), h0, h1]
  have h1p : 0 < 1 - p := by linarith
  have h2p : 0 < 1 - 2 * p := by linarith
  have hprod : 0 < p * (1 - p) * (1 - 2 * p) *
      (10 * p ^ 4 - 20 * p ^ 3 + 7 * p ^ 2 + 3 * p + 1) := by
    exact mul_pos (mul_pos (mul_pos h0 h1p) h2p) hlast
  have : 0 < p - P7 p := by
    rw [hfac]
    exact hprod
  linarith

/-- General odd-length majority-vote error probability (the `t`-th odd case,
length `2*t+1`). -/
noncomputable def Podd (t : Nat) (p : ℝ) : ℝ :=
  (Finset.Icc (t + 1) (2 * t + 1)).sum
    (fun k => (Nat.choose (2 * t + 1) k : ℝ) * p ^ k *
      (1 - p) ^ (2 * t + 1 - k))

/-- Range-indexed form of `Podd`, used for the Binomial-tail recurrence. -/
noncomputable def PoddAlt (t : Nat) (p : ℝ) : ℝ :=
  (Finset.range (t + 1)).sum
    (fun j => (Nat.choose (2 * t + 1) (t + 1 + j) : ℝ) *
      p ^ (t + 1 + j) * (1 - p) ^ (t - j))

/-- Source contract for `QecReproduction.RepetitionThreshold.PoddAlt_first_sum` with the stated hypotheses. -/
lemma PoddAlt_first_sum (t : Nat) (p : ℝ) :
    (Finset.range (t + 2)).sum (fun j =>
      (Nat.choose (2 * t + 1) (t + j) : ℝ) *
        p ^ (t + 2 + j) * (1 - p) ^ (t + 1 - j)) =
      p ^ 2 * (PoddAlt t p + (Nat.choose (2 * t + 1) t : ℝ) *
        p ^ t * (1 - p) ^ (t + 1)) := by
  classical
  let f : Nat → ℝ := fun j =>
    (Nat.choose (2 * t + 1) (t + j) : ℝ) *
      p ^ (t + 2 + j) * (1 - p) ^ (t + 1 - j)
  change (Finset.range (t + 2)).sum f = _
  rw [Finset.sum_range_succ']
  change (Finset.range (t + 1)).sum (fun j => f (j + 1)) + f 0 = _
  have h0 : f 0 = p ^ 2 *
      ((Nat.choose (2 * t + 1) t : ℝ) * p ^ t * (1 - p) ^ (t + 1)) := by
    simp [f]
    ring
  have hB : (Finset.range (t + 1)).sum (fun j => f (j + 1)) =
      p ^ 2 * PoddAlt t p := by
    rw [PoddAlt, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    dsimp [f]
    rw [show t + 2 + (j + 1) = (t + 1 + j) + 2 by omega, pow_add]
    rw [show t + 1 - (j + 1) = t - j by omega]
    ring
  rw [hB, h0]
  ring

/-- Source contract for `QecReproduction.RepetitionThreshold.PoddAlt_third_sum` with the stated hypotheses. -/
lemma PoddAlt_third_sum (t : Nat) (p : ℝ) :
    (Finset.range (t + 2)).sum (fun j =>
      (Nat.choose (2 * t + 1) (t + 2 + j) : ℝ) *
        p ^ (t + 2 + j) * (1 - p) ^ (t + 1 - j)) =
      (1 - p) ^ 2 *
        (PoddAlt t p - (Nat.choose (2 * t + 1) (t + 1) : ℝ) *
          p ^ (t + 1) * (1 - p) ^ t) := by
  classical
  let f : Nat → ℝ := fun j =>
    (Nat.choose (2 * t + 1) (t + 2 + j) : ℝ) *
      p ^ (t + 2 + j) * (1 - p) ^ (t + 1 - j)
  change (Finset.range (t + 2)).sum f = _
  have hlast : f (t + 1) = 0 := by
    dsimp [f]
    have hc : Nat.choose (2 * t + 1) (t + 2 + (t + 1)) = 0 := by
      apply Nat.choose_eq_zero_of_lt
      omega
    rw [hc]
    ring
  have hprev : f t = 0 := by
    dsimp [f]
    have hc : Nat.choose (2 * t + 1) (t + 2 + t) = 0 := by
      apply Nat.choose_eq_zero_of_lt
      omega
    rw [hc]
    ring
  rw [Finset.sum_range_succ]
  change (Finset.range (t + 1)).sum f + f (t + 1) = _
  rw [hlast, add_zero]
  rw [Finset.sum_range_succ]
  change (Finset.range t).sum f + f t = _
  rw [hprev, add_zero]
  let g : Nat → ℝ := fun j =>
    (Nat.choose (2 * t + 1) (t + 1 + (j + 1)) : ℝ) *
      p ^ (t + 1 + (j + 1)) * (1 - p) ^ (t - (j + 1))
  have hfg : (Finset.range t).sum f =
      (1 - p) ^ 2 * (Finset.range t).sum g := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    dsimp [f, g]
    rw [show t + 2 + j = t + 1 + (j + 1) by omega]
    rw [show t + 1 - j = (t - (j + 1)) + 2 by
      rw [Finset.mem_range] at hj
      omega]
    rw [pow_add]
    ring
  have hg : (Finset.range t).sum g =
      PoddAlt t p - (Nat.choose (2 * t + 1) (t + 1) : ℝ) *
        p ^ (t + 1) * (1 - p) ^ t := by
    rw [PoddAlt]
    rw [Finset.sum_range_succ']
    dsimp [g]
    ring
  rw [hfg, hg]

/-- Source contract for `QecReproduction.RepetitionThreshold.PoddAlt_second_sum` with the stated hypotheses. -/
lemma PoddAlt_second_sum (t : Nat) (p : ℝ) :
    (Finset.range (t + 2)).sum (fun j =>
      2 * (Nat.choose (2 * t + 1) (t + 1 + j) : ℝ) *
        p ^ (t + 2 + j) * (1 - p) ^ (t + 1 - j)) =
      2 * p * (1 - p) * PoddAlt t p := by
  classical
  let f : Nat → ℝ := fun j =>
    2 * (Nat.choose (2 * t + 1) (t + 1 + j) : ℝ) *
      p ^ (t + 2 + j) * (1 - p) ^ (t + 1 - j)
  change (Finset.range (t + 2)).sum f = _
  have hlast : f (t + 1) = 0 := by
    dsimp [f]
    have hc : Nat.choose (2 * t + 1) (t + 1 + (t + 1)) = 0 := by
      apply Nat.choose_eq_zero_of_lt
      omega
    rw [hc]
    ring
  rw [Finset.sum_range_succ]
  change (Finset.range (t + 1)).sum f + f (t + 1) = _
  rw [hlast, add_zero]
  rw [PoddAlt, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  dsimp [f]
  rw [show t + 2 + j = (t + 1 + j) + 1 by omega, pow_add]
  rw [show t + 1 - j = (t - j) + 1 by omega, pow_add]
  ring

/-- Source contract for `QecReproduction.RepetitionThreshold.choose_mid` with the stated hypotheses. -/
lemma choose_mid (t : Nat) :
    Nat.choose (2 * t + 1) (t + 1) = Nat.choose (2 * t + 1) t := by
  have h : 2 * t + 1 = t + (t + 1) := by omega
  rw [h]
  exact (Nat.choose_symm_add (a := t) (b := t + 1)).symm

/-- Source contract for `QecReproduction.RepetitionThreshold.choose_add_two` with the stated hypotheses. -/
lemma choose_add_two (n k : Nat) :
    Nat.choose (n + 2) (k + 2) =
      Nat.choose n k + 2 * Nat.choose n (k + 1) + Nat.choose n (k + 2) := by
  rw [Nat.choose_succ_succ (n + 1) (k + 1),
    Nat.choose_succ_succ n k, Nat.choose_succ_succ n (k + 1)]
  ring


/-- Source contract for `QecReproduction.RepetitionThreshold.PoddAlt_succ_decomp` with the stated hypotheses. -/
theorem PoddAlt_succ_decomp (t : Nat) (p : ℝ) :
    PoddAlt (t + 1) p =
      (1 - p) ^ 2 *
        (PoddAlt t p - (Nat.choose (2 * t + 1) (t + 1) : ℝ) *
          p ^ (t + 1) * (1 - p) ^ t) +
      2 * p * (1 - p) * PoddAlt t p +
      p ^ 2 *
        (PoddAlt t p + (Nat.choose (2 * t + 1) t : ℝ) *
          p ^ t * (1 - p) ^ (t + 1)) := by
  change (Finset.range (t + 2)).sum (fun j =>
      (Nat.choose (2 * t + 3) (t + 2 + j) : ℝ) *
        p ^ (t + 2 + j) * (1 - p) ^ (t + 1 - j)) = _
  have hterm : ∀ j ∈ Finset.range (t + 2),
      (Nat.choose (2 * t + 3) (t + 2 + j) : ℝ) *
        p ^ (t + 2 + j) * (1 - p) ^ (t + 1 - j) =
      (Nat.choose (2 * t + 1) (t + j) : ℝ) *
          p ^ (t + 2 + j) * (1 - p) ^ (t + 1 - j) +
        2 * (Nat.choose (2 * t + 1) (t + 1 + j) : ℝ) *
          p ^ (t + 2 + j) * (1 - p) ^ (t + 1 - j) +
        (Nat.choose (2 * t + 1) (t + 2 + j) : ℝ) *
          p ^ (t + 2 + j) * (1 - p) ^ (t + 1 - j) := by
    intro j hj
    rw [show 2 * t + 3 = (2 * t + 1) + 2 by omega]
    rw [show t + 2 + j = (t + j) + 2 by omega]
    rw [choose_add_two]
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [PoddAlt_first_sum, PoddAlt_second_sum, PoddAlt_third_sum]
  ring

/-- Source contract for `QecReproduction.RepetitionThreshold.PoddAlt_step_le` with the stated hypotheses. -/
lemma PoddAlt_step_le (t : Nat) (p : ℝ) (h0 : 0 < p) (h1 : p < 1 / 2) :
    PoddAlt (t + 1) p ≤ PoddAlt t p := by
  let q : ℝ := 1 - p
  let B : ℝ := PoddAlt t p
  let D : ℝ := (Nat.choose (2 * t + 1) (t + 1) : ℝ) * p ^ (t + 1) * q ^ t
  let E : ℝ := (Nat.choose (2 * t + 1) t : ℝ) * p ^ t * q ^ (t + 1)
  have hdecomp : PoddAlt (t + 1) p = q ^ 2 * (B - D) + 2 * p * q * B + p ^ 2 * (B + E) := by
    simpa [q, B, D, E] using PoddAlt_succ_decomp t p
  have hqpos : 0 < q := by dsimp [q]; linarith
  have hle : p ≤ q := by dsimp [q]; linarith
  have hC : Nat.choose (2 * t + 1) (t + 1) = Nat.choose (2 * t + 1) t := choose_mid t
  have hnonneg : 0 ≤ q ^ 2 * D - p ^ 2 * E := by
    dsimp [q, D, E]
    rw [hC]
    have hCnonneg : 0 ≤ (Nat.choose (2 * t + 1) t : ℝ) := by positivity
    have hp1 : 0 ≤ p ^ (t + 1) := pow_nonneg h0.le _
    have hq1 : 0 ≤ (1 - p) ^ (t + 1) := pow_nonneg (by linarith : 0 ≤ 1 - p) _
    have hpq : 0 ≤ p ^ (t + 1) * (1 - p) ^ (t + 1) := mul_nonneg hp1 hq1
    have hdiff : 0 ≤ 1 - 2 * p := by linarith
    have hmain : 0 ≤ (Nat.choose (2 * t + 1) t : ℝ) *
        (p ^ (t + 1) * (1 - p) ^ (t + 1)) * (1 - 2 * p) := by
      exact mul_nonneg (mul_nonneg hCnonneg hpq) hdiff
    have hpow : (1 - p) ^ 2 *
          ((Nat.choose (2 * t + 1) t : ℝ) * p ^ (t + 1) * (1 - p) ^ t) -
        p ^ 2 * ((Nat.choose (2 * t + 1) t : ℝ) * p ^ t * (1 - p) ^ (t + 1)) =
        (Nat.choose (2 * t + 1) t : ℝ) *
          (p ^ (t + 1) * (1 - p) ^ (t + 1)) * (1 - 2 * p) := by
      rw [show t + 1 = t + 1 by rfl]
      ring_nf
    rw [hpow]
    exact hmain
  have hrewrite : q ^ 2 * (B - D) + 2 * p * q * B + p ^ 2 * (B + E) =
      B + (p ^ 2 * E - q ^ 2 * D) := by ring
  rw [hdecomp, hrewrite]
  linarith


/-- Source contract for `QecReproduction.RepetitionThreshold.PoddAlt_eq_Podd` with the stated hypotheses. -/
lemma PoddAlt_eq_Podd (t : Nat) (p : ℝ) : PoddAlt t p = Podd t p := by
  classical
  unfold PoddAlt Podd
  refine Finset.sum_bij (fun j _ => t + 1 + j) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_Icc]
    constructor
    · omega
    · omega
  · intro a ha b hb hab
    omega
  · intro k hk
    rw [Finset.mem_Icc] at hk
    refine ⟨k - (t + 1), ?_, ?_⟩
    · rw [Finset.mem_range]
      omega
    · have hkge : t + 1 ≤ k := hk.1
      change t + 1 + (k - (t + 1)) = k
      omega
  · intro j hj
    rw [Finset.mem_range] at hj
    have hk : 2 * t + 1 - (t + 1 + j) = t - j := by omega
    simp [hk]

/-- Source contract for `QecReproduction.RepetitionThreshold.Podd_zero` with the stated hypotheses. -/
lemma Podd_zero (p : ℝ) : Podd 0 p = p := by
  simp [Podd]


/-- Majority-vote error probability for the length-9 repetition code. -/
def P9 (p : ℝ) : ℝ :=
  126 * p ^ 5 - 420 * p ^ 6 + 540 * p ^ 7 - 315 * p ^ 8 + 70 * p ^ 9

/-- Majority-vote error probability for the length-11 repetition code. -/
def P11 (p : ℝ) : ℝ :=
  462 * p ^ 6 - 1980 * p ^ 7 + 3465 * p ^ 8 - 3080 * p ^ 9 +
    1386 * p ^ 10 - 252 * p ^ 11

/-- Source contract for `QecReproduction.RepetitionThreshold.repetition9_threshold_at_half` with the stated hypotheses. -/
theorem repetition9_threshold_at_half : P9 (1 / 2) = 1 / 2 := by
  norm_num [P9]

/-- Source contract for `QecReproduction.RepetitionThreshold.repetition11_threshold_at_half` with the stated hypotheses. -/
theorem repetition11_threshold_at_half : P11 (1 / 2) = 1 / 2 := by
  norm_num [P11]

/-- Source contract for `QecReproduction.RepetitionThreshold.repetition9_improves_below_half` with the stated hypotheses. -/
theorem repetition9_improves_below_half {p : ℝ} (h0 : 0 < p) (h1 : p < 1 / 2) :
    P9 p < p := by
  have hfac : p - P9 p =
      p * (1 - p) * (1 - 2 * p) *
        (-35 * p ^ 6 + 105 * p ^ 5 - 95 * p ^ 4 + 15 * p ^ 3 +
          7 * p ^ 2 + 3 * p + 1) := by
    unfold P9
    ring
  have hlast : 0 < -35 * p ^ 6 + 105 * p ^ 5 - 95 * p ^ 4 + 15 * p ^ 3 +
      7 * p ^ 2 + 3 * p + 1 := by
    nlinarith [sq_nonneg (p - 1 / 2), sq_nonneg (p ^ 2 - p),
      sq_nonneg (p ^ 3 - p ^ 2), sq_nonneg (p ^ 4 - p ^ 3), h0, h1]
  have h1p : 0 < 1 - p := by linarith
  have h2p : 0 < 1 - 2 * p := by linarith
  have hprod : 0 < p * (1 - p) * (1 - 2 * p) *
      (-35 * p ^ 6 + 105 * p ^ 5 - 95 * p ^ 4 + 15 * p ^ 3 +
        7 * p ^ 2 + 3 * p + 1) := by
    exact mul_pos (mul_pos (mul_pos h0 h1p) h2p) hlast
  have : 0 < p - P9 p := by
    rw [hfac]
    exact hprod
  linarith

/-- Source contract for `QecReproduction.RepetitionThreshold.repetition11_improves_below_half` with the stated hypotheses. -/
theorem repetition11_improves_below_half {p : ℝ} (h0 : 0 < p) (h1 : p < 1 / 2) :
    P11 p < p := by
  have hfac : p - P11 p =
      p * (1 - p) * (1 - 2 * p) *
        (126 * p ^ 8 - 504 * p ^ 7 + 721 * p ^ 6 - 399 * p ^ 5 +
          31 * p ^ 4 + 15 * p ^ 3 + 7 * p ^ 2 + 3 * p + 1) := by
    unfold P11
    ring
  have hlast : 0 < 126 * p ^ 8 - 504 * p ^ 7 + 721 * p ^ 6 - 399 * p ^ 5 +
      31 * p ^ 4 + 15 * p ^ 3 + 7 * p ^ 2 + 3 * p + 1 := by
    nlinarith [sq_nonneg (p - 1 / 2), sq_nonneg (p ^ 2 - p),
      sq_nonneg (p ^ 3 - p ^ 2), sq_nonneg (p ^ 4 - p ^ 3),
      sq_nonneg (p ^ 5 - p ^ 4), h0, h1]
  have h1p : 0 < 1 - p := by linarith
  have h2p : 0 < 1 - 2 * p := by linarith
  have hprod : 0 < p * (1 - p) * (1 - 2 * p) *
      (126 * p ^ 8 - 504 * p ^ 7 + 721 * p ^ 6 - 399 * p ^ 5 +
        31 * p ^ 4 + 15 * p ^ 3 + 7 * p ^ 2 + 3 * p + 1) := by
    exact mul_pos (mul_pos (mul_pos h0 h1p) h2p) hlast
  have : 0 < p - P11 p := by
    rw [hfac]
    exact hprod
  linarith

/-- Source contract for `QecReproduction.RepetitionThreshold.Podd_one` with the stated hypotheses. -/
lemma Podd_one (p : ℝ) : Podd 1 p = P3 p := by
  unfold Podd P3
  rw [show Finset.Icc 2 3 = ({2, 3} : Finset Nat) by decide]
  norm_num


/-- Source contract for `QecReproduction.RepetitionThreshold.Podd_two` with the stated hypotheses. -/
lemma Podd_two (p : ℝ) : Podd 2 p = P5 p := by
  unfold Podd P5
  rw [show Finset.Icc 3 5 = ({3, 4, 5} : Finset Nat) by decide]
  norm_num [Nat.choose]
  ring

/-- Source contract for `QecReproduction.RepetitionThreshold.Podd_three` with the stated hypotheses. -/
lemma Podd_three (p : ℝ) : Podd 3 p = P7 p := by
  unfold Podd P7
  rw [show Finset.Icc 4 7 = ({4, 5, 6, 7} : Finset Nat) by decide]
  norm_num [Nat.choose]
  ring


/-- Source contract for `QecReproduction.RepetitionThreshold.repetition_odd_improves_below_half` with the stated hypotheses. -/
theorem repetition_odd_improves_below_half (t : Nat) (ht : 1 ≤ t) (p : ℝ)
    (h0 : 0 < p) (h1 : p < 1 / 2) : Podd t p < p := by
  have hAlt : PoddAlt t p < p := by
    refine Nat.le_induction ?base ?step t ht
    · rw [PoddAlt_eq_Podd, Podd_one]
      exact repetition3_improves_below_half h0 h1
    · intro n hn ih
      exact lt_of_le_of_lt (PoddAlt_step_le n p h0 h1) ih
  simpa [PoddAlt_eq_Podd] using hAlt


end RepetitionThreshold

end QecReproduction
