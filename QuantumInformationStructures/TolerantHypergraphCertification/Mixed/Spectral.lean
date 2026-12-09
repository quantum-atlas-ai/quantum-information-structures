module

public import QuantumInformationStructures.TolerantHypergraphCertification.Mixed.Local
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace HypergraphS147

noncomputable section

/-- Moments of the product P and the first-order correction L, in that order. -/
structure Moments (K : Type) where
  mass : K
  p : K
  l : K
  pp : K
  pl : K
  ll : K

def Moments.one {K : Type} [Zero K] [One K] : Moments K := ⟨1, 1, 0, 1, 0, 0⟩

/-- Tensoring a readout updates (P,L) by (A P, A L + C P). -/
def Moments.prepend {K : Type} [CommSemiring K]
    (w a c ac aa cc : K) (m : Moments K) : Moments K :=
  ⟨w * m.mass, a * m.p, a * m.l + c * m.p, aa * m.pp,
    aa * m.pl + ac * m.pp, aa * m.ll + 2 * ac * m.pl + cc * m.pp⟩

def spectrum (s : List Word) : Moments ℝ :=
  match s with
  | [] => Moments.one
  | x :: xs => Moments.prepend 1 (firstEigen x : ℝ) (correctionEigen x : ℝ)
      (correctionEigen x : ℝ) (squareEigen x : ℝ) (729 / 224) (spectrum xs)

def errorCount (s : List Word) : ℕ := (s.filter fun x => x != 0).length

def meanEigen (s : List Word) : ℝ := (spectrum s).p + (spectrum s).l

def secondMomentEigen (s : List Word) : ℝ :=
  (spectrum s).pp + 2 * (spectrum s).pl + (spectrum s).ll

def varianceBudget (m : ℕ) : ℝ := 397 / 72 + (729 / 224) * m

/-- The clean syndrome has unit first and square moments and zero correction. -/
private theorem local_clean :
    firstEigen 0 = 1 ∧ correctionEigen 0 = 0 ∧ squareEigen 0 = 1 := by decide +kernel

/-- Every incorrect syndrome obeys the stated first, correction and square-moment bounds. -/
private theorem local_error (x : Word) (hx : x ≠ 0) :
    |firstEigen x| = 1 / 7 ∧ correctionEigen x = -firstEigen x ∧
    0 ≤ squareEigen x ∧ squareEigen x ≤ 79 / 91 := by
  fin_cases x <;> first | exact (hx (by decide +kernel)).elim | decide +kernel

/-- The incorrect-syndrome bounds persist under the cast to real numbers. -/
private theorem local_error_real (x : Word) (hx : x ≠ 0) :
    |(firstEigen x : ℝ)| = 1 / 7 ∧
    (correctionEigen x : ℝ) = -(firstEigen x : ℝ) ∧
    0 ≤ (squareEigen x : ℝ) ∧ (squareEigen x : ℝ) ≤ 79 / 91 := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := local_error x hx
  refine ⟨?_, by exact_mod_cast h₂, by exact_mod_cast h₃, ?_⟩
  · simpa only [Rat.cast_abs, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      congrArg (fun q : ℚ => (q : ℝ)) h₁
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using
      (Rat.cast_le.mpr h₄ : (squareEigen x : ℝ) ≤ ((79 / 91 : ℚ) : ℝ))

/-- The first-order correction cancels one copy of the product per bad block. -/
theorem correction_by_error_count (s : List Word) :
    (spectrum s).l = -(errorCount s : ℝ) * (spectrum s).p := by
  induction s with
  | nil => simp [spectrum, Moments.one, errorCount]
  | cons x xs ih =>
    by_cases hx : x = 0
    · subst x
      simp [spectrum, Moments.prepend, errorCount, local_clean.1, local_clean.2.1, ih]
    · rw [show errorCount (x :: xs) = errorCount xs + 1 by simp [errorCount, hx]]
      simp only [spectrum, Moments.prepend, ih, (local_error_real x hx).2.1, Nat.cast_add,
        Nat.cast_one]
      ring

/-- Its product term loses a factor of seven in magnitude at each bad block. -/
theorem abs_product_by_error_count (s : List Word) :
    |(spectrum s).p| = (1 / 7 : ℝ) ^ errorCount s := by
  induction s with
  | nil => simp [spectrum, Moments.one, errorCount]
  | cons x xs ih =>
    by_cases hx : x = 0
    · subst x
      simp [spectrum, Moments.prepend, errorCount, local_clean.1, ih]
    · rw [show errorCount (x :: xs) = errorCount xs + 1 by simp [errorCount, hx]]
      simp only [spectrum, Moments.prepend, abs_mul, (local_error_real x hx).1, ih, pow_succ']

/-- The error factor decays fast enough to give uniform bias at most one forty-ninth. -/
private theorem bias_bound_nat (k : ℕ) :
    (k : ℝ) * (1 / 7 : ℝ) ^ (k + 1) ≤ 1 / 49 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    by_cases hk : k = 0
    · subst k
      norm_num
    have hpos : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
    rw [pow_succ, Nat.cast_succ]
    calc
      _ = (((k : ℝ) + 1) / 7) * (1 / 7 : ℝ) ^ (k + 1) := by ring
      _ ≤ (k : ℝ) * (1 / 7 : ℝ) ^ (k + 1) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ _ := ih

/-- The target has mean one, a single bad block has mean zero, and the
remaining non-target eigenvalues have absolute value at most 1/49. -/
theorem meanEigen_bounds (s : List Word) :
    (errorCount s = 0 → meanEigen s = 1) ∧
    (errorCount s = 1 → meanEigen s = 0) ∧
    (0 < errorCount s → |meanEigen s| ≤ 1 / 49) := by
  have hmean : meanEigen s = (1 - (errorCount s : ℝ)) * (spectrum s).p := by
    unfold meanEigen
    rw [correction_by_error_count]
    ring
  constructor
  · clear hmean
    induction s with
    | nil => simp [meanEigen, spectrum, Moments.one]
    | cons x xs ih =>
      intro h
      have hx : x = 0 := by
        by_contra hne
        simp [errorCount, hne] at h
      subst x
      rw [show meanEigen (0 :: xs) = meanEigen xs by
        simp [meanEigen, spectrum, Moments.prepend, local_clean.1, local_clean.2.1]]
      apply ih
      simpa [errorCount] using h
  constructor
  · intro h
    simp [hmean, h]
  · intro h
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h)
    rw [hmean, abs_mul, abs_product_by_error_count, hk, Nat.cast_succ]
    have he : 1 - ((k : ℝ) + 1) = -(k : ℝ) := by ring
    rw [he, abs_neg, abs_of_nonneg (Nat.cast_nonneg k)]
    exact bias_bound_nat k

/-- The product spectral moments obey the auxiliary bounds used in the second-moment estimate. -/
private theorem second_aux (s : List Word) :
    0 ≤ (spectrum s).pp ∧ (spectrum s).pp ≤ 1 ∧
    |(spectrum s).pl| ≤ 13 / 12 ∧
    (spectrum s).ll ≤ (729 / 224 : ℝ) * s.length + 169 / 72 := by
  induction s with
  | nil => norm_num [spectrum, Moments.one]
  | cons x xs ih =>
    obtain ⟨hpp₀, hpp₁, hpl, hll⟩ := ih
    have hcc : (0 : ℝ) ≤ 729 / 224 := by norm_num
    have hlen : (0 : ℝ) ≤ xs.length := Nat.cast_nonneg _
    have hbudget : (0 : ℝ) ≤ (729 / 224 : ℝ) * xs.length + 169 / 72 := by positivity
    have hppC := mul_le_mul_of_nonneg_left hpp₁ hcc
    by_cases hx : x = 0
    · subst x
      simp only [spectrum, Moments.prepend, local_clean.2.1, local_clean.2.2,
        Rat.cast_zero, Rat.cast_one, one_mul, zero_mul, mul_zero, add_zero,
        List.length_cons, Nat.cast_succ]
      exact ⟨hpp₀, hpp₁, hpl, by linarith⟩
    · obtain ⟨ht, hb, hu₀, hu₁⟩ := local_error_real x hx
      let u : ℝ := squareEigen x
      let b : ℝ := correctionEigen x
      change 0 ≤ u at hu₀
      change u ≤ 79 / 91 at hu₁
      have hu : u ≤ 1 := hu₁.trans (by norm_num)
      have hbabs : |b| = 1 / 7 := by dsimp [b]; rw [hb, abs_neg, ht]
      have hdecay : u * ((729 / 224 : ℝ) * xs.length + 169 / 72) +
          2 * b * (spectrum xs).pl ≤ (729 / 224 : ℝ) * xs.length + 169 / 72 := by
        have hlin := mul_le_mul_of_nonneg_right hu₁ hbudget
        have hcross : 2 * b * (spectrum xs).pl ≤ 2 * (1 / 7 : ℝ) * (13 / 12) := by
          calc
            _ ≤ 2 * |b| * |(spectrum xs).pl| := by
              rw [mul_assoc, mul_assoc, ← abs_mul]
              exact mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)
            _ ≤ _ := by rw [hbabs]; gcongr
        linarith
      simp only [spectrum, Moments.prepend, List.length_cons, Nat.cast_succ]
      change 0 ≤ u * (spectrum xs).pp ∧ u * (spectrum xs).pp ≤ 1 ∧
        |u * (spectrum xs).pl + b * (spectrum xs).pp| ≤ 13 / 12 ∧
        u * (spectrum xs).ll + 2 * b * (spectrum xs).pl + 729 / 224 * (spectrum xs).pp ≤ _
      refine ⟨mul_nonneg hu₀ hpp₀, ?_, ?_, ?_⟩
      · exact (mul_le_mul_of_nonneg_left hpp₁ hu₀).trans (by simpa using hu)
      · calc
          _ ≤ u * |(spectrum xs).pl| + |b| * (spectrum xs).pp := by
            simpa [abs_mul, abs_of_nonneg hu₀, abs_of_nonneg hpp₀] using
              (abs_add_le (u * (spectrum xs).pl) (b * (spectrum xs).pp))
          _ ≤ (79 / 91 : ℝ) * (13 / 12) + (1 / 7) * 1 := by
            rw [hbabs]
            exact add_le_add (mul_le_mul hu₁ hpl (abs_nonneg _) (by norm_num))
              (mul_le_mul_of_nonneg_left hpp₁ (by norm_num))
          _ = _ := by norm_num
      · have hsq := mul_le_mul_of_nonneg_left hll hu₀
        have hadd : u * (spectrum xs).ll + 2 * b * (spectrum xs).pl ≤
            u * ((729 / 224 : ℝ) * xs.length + 169 / 72) + 2 * b * (spectrum xs).pl :=
          by linarith only [hsq]
        have hx := hadd.trans hdecay
        linarith

/-- Every syndrome, at any size, obeys the same linear second-moment bound. -/
theorem secondMomentEigen_le (s : List Word) : secondMomentEigen s ≤ varianceBudget s.length := by
  obtain ⟨_, hp, hpl, hll⟩ := second_aux s
  have hr := (le_abs_self (spectrum s).pl).trans hpl
  unfold secondMomentEigen varianceBudget
  linarith

end
end HypergraphS147
