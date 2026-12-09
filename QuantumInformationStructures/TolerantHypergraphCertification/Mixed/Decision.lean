module

public import QuantumInformationStructures.TolerantHypergraphCertification.Mixed.Mixed
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# Fixed-budget certification of a normalized mixture on disjoint CCZ blocks
-/

@[expose] public section

set_option autoImplicit false
open scoped BigOperators

namespace HypergraphS147

noncomputable section

/-- I.i.d. product Born mass for the records of N separately measured copies. -/
def iidMass {Ω : Type} (p : Ω → ℝ) : {N : ℕ} → Tuple Ω N → ℝ
  | 0, _ => 1
  | _ + 1, (r, rs) => p r * iidMass p rs

def statisticSum {Ω : Type} (f : Ω → ℝ) : {N : ℕ} → Tuple Ω N → ℝ
  | 0, _ => 0
  | _ + 1, (r, rs) => f r + statisticSum f rs

/-- A record sequence has nonnegative mass when each one-copy mass is nonnegative. -/
private theorem iidMass_nonneg {Ω : Type} {N : ℕ} (p : Ω → ℝ) (hp : ∀ o, 0 ≤ p o)
    (r : Tuple Ω N) : 0 ≤ iidMass p r := by
  induction N with
  | zero => simp [iidMass]
  | succ N ih =>
    obtain ⟨o, os⟩ := r
    exact mul_nonneg (hp o) (ih os)

/-- The product record law is normalized and its centered sum has additive second moment. -/
private theorem iid_moments {Ω : Type} [Fintype Ω] (p f : Ω → ℝ)
    (hp : ∑ o, p o = 1) (hf : ∑ o, p o * f o = 0) (N : ℕ) :
    (∑ r : Tuple Ω N, iidMass p r) = 1 ∧
    (∑ r : Tuple Ω N, iidMass p r * statisticSum f r) = 0 ∧
    (∑ r : Tuple Ω N, iidMass p r * statisticSum f r ^ 2) =
      (N : ℝ) * (∑ o, p o * f o ^ 2) := by
  induction N with
  | zero => simp [iidMass, statisticSum]
  | succ N ih =>
    obtain ⟨h₀, h₁, h₂⟩ := ih
    constructor
    · change (∑ r : Ω × Tuple Ω N, iidMass p (N := N + 1) r) = _
      simp [Fintype.sum_prod_type, iidMass, ← Finset.mul_sum, h₀, hp]
    constructor
    · change (∑ r : Ω × Tuple Ω N,
        iidMass p (N := N + 1) r * statisticSum f (N := N + 1) r) = _
      simp only [Fintype.sum_prod_type, iidMass, statisticSum]
      have h (o : Ω) : ∀ r : Tuple Ω N,
          p o * iidMass p r * (f o + statisticSum f r) =
          p o * f o * iidMass p r + p o * (iidMass p r * statisticSum f r) := by
        intro r
        ring
      simp [h, Finset.sum_add_distrib, ← Finset.mul_sum, h₀, h₁, hf]
    · change (∑ r : Ω × Tuple Ω N,
        iidMass p (N := N + 1) r * statisticSum f (N := N + 1) r ^ 2) = _
      simp only [Fintype.sum_prod_type, iidMass, statisticSum]
      have h (o : Ω) : ∀ r : Tuple Ω N,
          p o * iidMass p r * (f o + statisticSum f r) ^ 2 =
          p o * f o ^ 2 * iidMass p r + (2 * p o * f o) * (iidMass p r * statisticSum f r) +
            p o * (iidMass p r * statisticSum f r ^ 2) := by
        intro r
        ring
      simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, h₀, h₁, h₂, mul_zero,
        mul_one, add_zero, ← Finset.sum_mul, hp, one_mul, Nat.cast_succ]
      ring

/-- Centering each readout subtracts the per-readout center times the record length. -/
private theorem statisticSum_center {Ω : Type} (f : Ω → ℝ) (a : ℝ) {N : ℕ} (r : Tuple Ω N) :
    statisticSum (fun o => f o - a) r = statisticSum f r - (N : ℝ) * a := by
  induction N with
  | zero => simp [statisticSum]
  | succ N ih =>
    obtain ⟨o, os⟩ := r
    simp only [statisticSum, ih os, Nat.cast_succ]
    ring

def eventMass {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (N : ℕ) (bad : Tuple Ω N → Prop)
    [DecidablePred bad] : ℝ :=
  ∑ r, if bad r then iidMass p r else 0

/-- The product record law obeys the centered second-moment tail bound. -/
private theorem iid_chebyshev {Ω : Type} [Fintype Ω] (p f : Ω → ℝ)
    (hp₀ : ∀ o, 0 ≤ p o) (hp₁ : ∑ o, p o = 1) {V δ : ℝ}
    (hV : (∑ o, p o * f o ^ 2) ≤ V) (N : ℕ) (hδ : 0 < δ)
    (bad : Tuple Ω N → Prop) [DecidablePred bad]
    (hbad : ∀ r, bad r → (N : ℝ) * δ ≤
      |statisticSum f r - (N : ℝ) * (∑ o, p o * f o)|) :
    eventMass p N bad * ((N : ℝ) * δ) ^ 2 ≤ (N : ℝ) * V := by
  let μ := ∑ o, p o * f o
  let g : Ω → ℝ := fun o => f o - μ
  have hg : (∑ o, p o * g o) = 0 := by
    simp [g, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp₁, μ]
  have hcenter : (∑ o, p o * g o ^ 2) ≤ V := by
    have h (o : Ω) : p o * g o ^ 2 =
        p o * f o ^ 2 - (2 * μ) * (p o * f o) + p o * μ ^ 2 := by
      dsimp [g]
      ring
    simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hp₁, one_mul]
    change (∑ o, p o * f o ^ 2) - 2 * μ * μ + μ ^ 2 ≤ V
    nlinarith [sq_nonneg μ]
  rw [eventMass, Finset.sum_mul]
  calc
    _ ≤ ∑ r, iidMass p r * statisticSum g r ^ 2 := by
      apply Finset.sum_le_sum
      intro r _
      have hm := iidMass_nonneg p hp₀ r
      by_cases hb : bad r
      · simp only [hb, ite_true]
        apply mul_le_mul_of_nonneg_left _ hm
        have h := hbad r hb
        change _ ≤ |statisticSum f r - (N : ℝ) * μ| at h
        rw [← statisticSum_center] at h
        change _ ≤ |statisticSum g r| at h
        rw [← sq_abs (statisticSum g r)]
        gcongr
      · simp only [hb, ite_false, zero_mul]
        positivity
    _ = (N : ℝ) * ∑ o, p o * g o ^ 2 := (iid_moments p g hp₁ hg N).2.2
    _ ≤ _ := mul_le_mul_of_nonneg_left hcenter (Nat.cast_nonneg N)

def yesFloor : ℝ := 19 / 20 - 1 / (20 * 49)
def noCeiling : ℝ := 47 / 50 + 3 / (50 * 49)
def cutoff : ℝ := (yesFloor + noCeiling) / 2
def halfGap : ℝ := 19 / 4900
def copyBudget (m : ℕ) : ℕ := 2000000 * (m + 1)

/-- The exact midpoint leaves the margin 19/4900 on either side. -/
theorem threshold_gap : cutoff + halfGap = yesFloor ∧ cutoff - halfGap = noCeiling := by
  norm_num [cutoff, yesFloor, noCeiling, halfGap]

/-- The stated copy count suffices for the required Chebyshev error bound. -/
private theorem budget_sufficient (m : ℕ) :
    3 * varianceBudget m ≤ (copyBudget m : ℝ) * halfGap ^ 2 := by
  unfold varianceBudget copyBudget halfGap
  push_cast
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  linarith

/-- Any event separated from the mean by the promised gap has mass at most one third. -/
private theorem decision_error {m k d : ℕ} (ρ : MixedState m k d)
    (bad : Tuple (Record m k) (copyBudget m) → Prop) [DecidablePred bad]
    (hbad : ∀ r, bad r → (copyBudget m : ℝ) * halfGap ≤
      |statisticSum recordScore r - (copyBudget m : ℝ) * expect ρ recordScore|) :
    eventMass (recordMass ρ) (copyBudget m) bad ≤ 1 / 3 := by
  have hδ : 0 < halfGap := by norm_num [halfGap]
  have hN : 0 < (copyBudget m : ℝ) := by unfold copyBudget; positivity
  have hb := iid_chebyshev (recordMass ρ) recordScore (recordMass_nonneg ρ) (total_mass ρ)
    (mixed_moment_bounds ρ).2 (copyBudget m) hδ bad hbad
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 3)).2
  apply (mul_le_mul_iff_left₀ (show 0 < ((copyBudget m : ℝ) * halfGap) ^ 2 by positivity)).1
  calc
    _ ≤ 3 * ((copyBudget m : ℝ) * varianceBudget m) := by nlinarith only [hb]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (budget_sufficient m) hN.le
      nlinarith only [h]

/-- The explicit score and midpoint test have error at most one third for
both promises, using a fixed linear number of independent input copies. -/
theorem degree_one_certification {m k d : ℕ} (ρ : MixedState m k d) :
    ((19 / 20 : ℝ) ≤ fidelity ρ →
      eventMass (recordMass ρ) (copyBudget m) (fun r =>
        statisticSum recordScore r < (copyBudget m : ℝ) * cutoff) ≤ 1 / 3) ∧
    (fidelity ρ ≤ (47 / 50 : ℝ) →
      eventMass (recordMass ρ) (copyBudget m) (fun r =>
        (copyBudget m : ℝ) * cutoff ≤ statisticSum recordScore r) ≤ 1 / 3) := by
  have hb := abs_le.mp (mixed_moment_bounds ρ).1
  have hN : 0 ≤ (copyBudget m : ℝ) := Nat.cast_nonneg _
  constructor
  · intro h
    apply decision_error
    intro r hr
    have hc : cutoff + halfGap ≤ expect ρ recordScore := by
      rw [threshold_gap.1]
      unfold yesFloor
      linarith [hb.1]
    have hmul := mul_le_mul_of_nonneg_left hc hN
    rw [le_abs]
    right
    nlinarith only [hr, hmul]
  · intro h
    apply decision_error
    intro r hr
    have hc : expect ρ recordScore ≤ cutoff - halfGap := by
      rw [threshold_gap.2]
      unfold noCeiling
      linarith [hb.2]
    have hmul := mul_le_mul_of_nonneg_left hc hN
    rw [le_abs]
    left
    nlinarith only [hr, hmul]

end
end HypergraphS147
