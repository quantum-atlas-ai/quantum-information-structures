module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic
public import QuantumInformationStructures.QecReproduction.SingleLevelQuantumThreshold
public import QuantumInformationStructures.QecReproduction.RepetitionThresholdInequality

/-!
# Two-level concatenation for the 3-qubit bit-flip code

The inner 3-qubit code has logical X-error probability `P3(p)` under
independent physical X noise and ideal single-error correction.  Treating that
logical error as the physical error of an independent outer 3-qubit code gives
the two-level failure probability `P3 (P3 p)`.

We prove that `P3` is monotone on `[0,1/2]` and that for `0 < p < 1/2`,

`P3 (P3 p) < P3 p < p`.

This is a two-level, idealised, independent-X noise instance only.  It does not
provide arbitrary-level concatenation, a fault-tolerant circuit, measurement or
multi-qubit noise, a general decoder correctness proof, or a quantum threshold
theorem.  It is one concrete instance of the recurrence kernel in
`ThresholdRecursion.lean`; the quadratic coefficient suggests `C = 3` near
zero, but no asymptotic threshold claim is made here.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace QecReproduction

namespace TwoLevelQuantumThreshold

open RepetitionThreshold
open SingleLevelQuantumThreshold

/-- The two-level logical failure probability. -/
def twoLevelFail (p : ℝ) : ℝ :=
  P3 (P3 p)

/-- `P3` is monotone on `[0, 1/2]`. -/
theorem P3_mono_half {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1 / 2) :
    P3 p ≤ P3 q := by
  have hfac : P3 q - P3 p =
      (q - p) * (3 * (p + q) - 2 * (p ^ 2 + p * q + q ^ 2)) := by
    unfold P3
    ring
  have hbracket : 0 ≤ 3 * (p + q) - 2 * (p ^ 2 + p * q + q ^ 2) := by
    nlinarith [hp, hpq, hq, sq_nonneg (p - q), sq_nonneg p, sq_nonneg q]
  have hdiff : 0 ≤ P3 q - P3 p := by
    rw [hfac]
    exact mul_nonneg (sub_nonneg.mpr hpq) hbracket
  linarith

/-- The two-level failure probability is the nested finite-code failure
probability from `SingleLevelQuantumThreshold`. -/
theorem twoLevelFail_eq_nested_failProb3 (p : ℝ) :
    twoLevelFail p = failProb3 (failProb3 p) := by
  unfold twoLevelFail
  rw [failProb3_eq_P3, failProb3_eq_P3]

/-- Two levels strictly improve on one level for `0 < p < 1/2`. -/
theorem twoLevelFail_lt_single {p : ℝ} (hp : 0 < p) (h1 : p < 1 / 2) :
    twoLevelFail p < P3 p := by
  have hq0 : 0 < P3 p := by
    unfold P3
    nlinarith [sq_pos_of_ne_zero (ne_of_gt hp), hp, h1]
  have hqhalf : P3 p < 1 / 2 := by
    have := repetition3_improves_below_half hp h1
    linarith
  exact repetition3_improves_below_half hq0 hqhalf

/-- The full two-level chain: `P3(P3 p) < P3 p < p`. -/
theorem twoLevelFail_lt_physical {p : ℝ} (hp : 0 < p) (h1 : p < 1 / 2) :
    twoLevelFail p < P3 p ∧ P3 p < p := by
  exact ⟨twoLevelFail_lt_single hp h1,
    repetition3_improves_below_half hp h1⟩

/-- Iterate the 3-qubit code `k` times. -/
noncomputable def iterFail : ℕ → ℝ → ℝ
  | 0, p => p
  | k + 1, p => P3 (iterFail k p)

/-- Source contract for `QecReproduction.TwoLevelQuantumThreshold.P3_pos_of_mem` with the stated hypotheses. -/
lemma P3_pos_of_mem {x : ℝ} (hx0 : 0 < x) (hxhalf : x < 1 / 2) : 0 < P3 x := by
  unfold P3
  nlinarith [sq_pos_of_ne_zero (ne_of_gt hx0), hx0, hxhalf]

/-- Source contract for `QecReproduction.TwoLevelQuantumThreshold.P3_lt_half_of_mem` with the stated hypotheses. -/
lemma P3_lt_half_of_mem {x : ℝ} (hx0 : 0 < x) (hxhalf : x < 1 / 2) :
    P3 x < 1 / 2 := by
  have h := repetition3_improves_below_half hx0 hxhalf
  linarith

/-- Source contract for `QecReproduction.TwoLevelQuantumThreshold.iterFail_mem` with the stated hypotheses. -/
lemma iterFail_mem {p : ℝ} (hp : 0 < p) (h1 : p < 1 / 2) :
    ∀ k : ℕ, 0 < iterFail k p ∧ iterFail k p < 1 / 2 := by
  intro k
  induction k with
  | zero =>
      exact ⟨by simpa [iterFail] using hp, by simpa [iterFail] using h1⟩
  | succ k ih =>
      change 0 < P3 (iterFail k p) ∧ P3 (iterFail k p) < 1 / 2
      exact ⟨P3_pos_of_mem ih.1 ih.2, P3_lt_half_of_mem ih.1 ih.2⟩

/-- Source contract for `QecReproduction.TwoLevelQuantumThreshold.iterFail_lt_succ` with the stated hypotheses. -/
lemma iterFail_lt_succ {p : ℝ} (hp : 0 < p) (h1 : p < 1 / 2) :
    ∀ k : ℕ, iterFail (k + 1) p < iterFail k p := by
  intro k
  induction k with
  | zero =>
      simpa [iterFail] using repetition3_improves_below_half hp h1
  | succ k _ =>
      change P3 (iterFail (k + 1) p) < iterFail (k + 1) p
      exact repetition3_improves_below_half
        (iterFail_mem hp h1 (k + 1)).1 (iterFail_mem hp h1 (k + 1)).2

/-- Source contract for `QecReproduction.TwoLevelQuantumThreshold.iterFail_le_initial` with the stated hypotheses. -/
lemma iterFail_le_initial {p : ℝ} (hp : 0 < p) (h1 : p < 1 / 2) :
    ∀ k : ℕ, iterFail k p ≤ p := by
  intro k
  induction k with
  | zero => simp [iterFail]
  | succ k ih =>
      exact le_trans (le_of_lt (iterFail_lt_succ hp h1 k)) ih

/-- Every finite number of idealised concatenation levels is strictly better
than the physical error probability. -/
theorem iterFail_lt_physical {p : ℝ} (hp : 0 < p) (h1 : p < 1 / 2) :
    ∀ k : ℕ, iterFail (k + 1) p < p := by
  intro k
  exact lt_of_lt_of_le (iterFail_lt_succ hp h1 k) (iterFail_le_initial hp h1 k)

/-- Attempt at the infinite-level limit: under the idealised two-level model,
the iterated logical error tends to zero. -/
theorem iterFail_tendsto_zero {p : ℝ} (hp : 0 < p) (h1 : p < 1 / 2) :
    Filter.Tendsto (fun k : ℕ => iterFail k p) Filter.atTop (nhds 0) := by
  have hanti : Antitone (fun k : ℕ => iterFail k p) :=
    antitone_nat_of_succ_le (fun k => le_of_lt (iterFail_lt_succ hp h1 k))
  rcases tendsto_atTop_of_antitone hanti with hbot | ⟨L, hL⟩
  · exfalso
    have hlt : ∀ᶠ k : ℕ in Filter.atTop, iterFail k p < 0 :=
      hbot.eventually_lt_atBot 0
    obtain ⟨k, hk⟩ := hlt.exists
    exact (not_lt_of_ge (le_of_lt (iterFail_mem hp h1 k).1)) hk
  · have hLle : L ≤ p :=
      le_of_tendsto_of_tendsto' hL tendsto_const_nhds
        (fun k => iterFail_le_initial hp h1 k)
    have hsucc : Filter.Tendsto (fun k : ℕ => iterFail (k + 1) p)
        Filter.atTop (nhds L) :=
      hL.comp (Filter.tendsto_add_atTop_nat 1)
    have hcont : Continuous P3 := by
      unfold P3
      continuity
    have hP3 : Filter.Tendsto (fun k : ℕ => P3 (iterFail k p))
        Filter.atTop (nhds (P3 L)) :=
      (hcont.tendsto L).comp hL
    have hsuccP3 : Filter.Tendsto (fun k : ℕ => P3 (iterFail k p))
        Filter.atTop (nhds L) := by
      simpa [iterFail] using hsucc
    have hfix : P3 L = L := tendsto_nhds_unique hP3 hsuccP3
    have hfac : P3 L - L = L * (1 - 2 * L) * (L - 1) := by
      unfold P3
      ring_nf
    have hprod : L * (1 - 2 * L) * (L - 1) = 0 := by
      rw [← hfac]
      exact sub_eq_zero.mpr hfix
    have hprod' : L * ((1 - 2 * L) * (L - 1)) = 0 := by
      simpa [mul_assoc] using hprod
    rcases mul_eq_zero.mp hprod' with h0 | hrest
    · rw [h0] at hL
      exact hL
    · rcases mul_eq_zero.mp hrest with hhalf | hone
      · exfalso
        have : L = 1 / 2 := by linarith
        linarith
      · exfalso
        linarith

end TwoLevelQuantumThreshold

end QecReproduction
