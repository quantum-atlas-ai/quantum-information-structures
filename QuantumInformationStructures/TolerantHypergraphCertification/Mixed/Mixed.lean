module

public import QuantumInformationStructures.TolerantHypergraphCertification.Mixed.Tensor
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section

set_option autoImplicit false
open scoped BigOperators ComplexConjugate

namespace HypergraphS147

noncomputable section

def liftZ (z : Gaussian) : ℂ := ⟨(z.1 : ℝ), (z.2 : ℝ)⟩

/-- The interpretation of Gaussian integers into complex numbers preserves multiplication. -/
private theorem liftZ_mul (a b : Gaussian) : liftZ (gm a b) = liftZ a * liftZ b := by
  apply Complex.ext <;> simp [liftZ, gm, Complex.mul_re, Complex.mul_im, add_comm]

/-- The complex interpretation of Gaussian integers preserves conjugation. -/
private theorem liftZ_conj (a : Gaussian) : liftZ (gc a) = conj (liftZ a) := by
  apply Complex.ext <;> simp [liftZ, gc]

def localScale (i : Sample) : ℝ :=
  let r := sample i
  (r.weight : ℝ) / (8 * braDen r.axes.1 * braDen r.axes.2.1 * braDen r.axes.2.2 : ℕ)

def localAmp (i : Sample) (s : Word) : ℂ :=
  let r := sample i
  liftZ (amp r.axes r.raw s)

/-- The local measurement scale is nonnegative. -/
private theorem localScale_nonneg (i : Sample) : 0 ≤ localScale i := by
  have h := List.all_eq_true.mp readout_weights_nonnegative (sample i) (List.get_mem _ _)
  have hw : 0 ≤ (sample i).weight := of_decide_eq_true h
  exact div_nonneg (by exact_mod_cast hw) (Nat.cast_nonneg _)

/-- Each local kernel entry factors through the two syndrome amplitudes. -/
private theorem local_gram (i : Sample) (s t : Word) :
    localKernel i s t = (localScale i : ℂ) * conj (localAmp i s) * localAmp i t := by
  have h (z : Gaussian) (d : ℕ) :
      liftQ ((z.1 : ℚ) / d, (z.2 : ℚ) / d) = liftZ z / (d : ℂ) := by
    apply Complex.ext <;> simp [liftQ, liftZ]
  unfold localKernel localScale localAmp effect
  dsimp only
  rw [h, liftZ_mul, liftZ_conj]
  push_cast
  ring

def weightScale : {m : ℕ} → Tuple Sample m → ℝ
  | 0, _ => 1
  | _ + 1, (i, is) => localScale i * weightScale is

def productAmp : {m : ℕ} → Tuple Sample m → Tuple Word m → ℂ
  | 0, _, _ => 1
  | _ + 1, (i, is), (s, ss) => localAmp i s * productAmp is ss

/-- The product scale of a block record is nonnegative. -/
private theorem weightScale_nonneg {m : ℕ} (r : Tuple Sample m) : 0 ≤ weightScale r := by
  induction m with
  | zero => simp [weightScale]
  | succ m ih =>
    obtain ⟨i, is⟩ := r
    exact mul_nonneg (localScale_nonneg i) (ih is)

/-- The full block kernel factors through the product syndrome amplitudes. -/
private theorem kernel_gram {m : ℕ} (r : Tuple Sample m) (s t : Tuple Word m) :
    kernel r s t = (weightScale r : ℂ) * conj (productAmp r s) * productAmp r t := by
  induction m with
  | zero => simp [kernel, weightScale, productAmp]
  | succ m ih =>
    obtain ⟨i, is⟩ := r
    obtain ⟨s, ss⟩ := s
    obtain ⟨t, ts⟩ := t
    simp only [kernel, local_gram, ih is ss ts, weightScale, productAmp, map_mul,
      Complex.ofReal_mul]
    ring

/-- An arbitrary Gram representation in the product CCZ and isolated X basis.
The index d labels unnormalized ensemble vectors, whose squared norms total one. -/
structure MixedState (m k d : ℕ) where
  amplitudes : Fin (2 ^ k) → Fin d → Tuple Word m → ℂ
  normalized : ∑ z, ∑ e, ∑ s, Complex.normSq (amplitudes z e s) = 1

def diagonal {m k d : ℕ} (ρ : MixedState m k d) (z : Fin (2 ^ k)) (s : Tuple Word m) : ℝ :=
  ∑ e, Complex.normSq (ρ.amplitudes z e s)

def fidelity {m k d : ℕ} (ρ : MixedState m k d) : ℝ :=
  diagonal ρ 0 (target m)

abbrev Record (m k : ℕ) := Fin (2 ^ k) × Tuple Sample m

def recordScore {m k : ℕ} (r : Record m k) : ℝ :=
  if r.1 = 0 then (scores r.2).1 + (scores r.2).2 else 0

/-- Born probability of the entire product record, including its random settings. -/
def recordMass {m k d : ℕ} (ρ : MixedState m k d) (r : Record m k) : ℝ :=
  weightScale r.2 * ∑ e, Complex.normSq (∑ s, productAmp r.2 s * ρ.amplitudes r.1 e s)

def expect {m k d : ℕ} (ρ : MixedState m k d) (f : Record m k → ℝ) : ℝ :=
  ∑ r, recordMass ρ r * f r

/-- Rank-one measurement and nonnegative setting weights give nonnegative masses. -/
theorem recordMass_nonneg {m k d : ℕ} (ρ : MixedState m k d) (r : Record m k) :
    0 ≤ recordMass ρ r :=
  mul_nonneg (weightScale_nonneg _) (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)

/-- The real part of a complex number times its conjugate equals its squared norm. -/
private theorem real_normSq (a : ℂ) : (conj a * a).re = Complex.normSq a := by
  rw [mul_comm, Complex.mul_conj]
  simp

/-- Right multiplication by a real scalar scales the real part. -/
private theorem re_mul_real (z : ℂ) (r : ℝ) : (z * (r : ℂ)).re = z.re * r := by
  simp [Complex.mul_re]

/-- Left multiplication by a real scalar scales the real part. -/
private theorem re_real_mul (z : ℂ) (r : ℝ) : ((r : ℂ) * z).re = r * z.re := by
  rw [mul_comm, re_mul_real, mul_comm]

/-- The physical record mass equals the Gram expansion against the outcome kernel. -/
private theorem bornTrace {m k d : ℕ} (ρ : MixedState m k d) (r : Record m k) :
    recordMass ρ r =
      (∑ e, ∑ s, ∑ t, conj (ρ.amplitudes r.1 e s) *
        ρ.amplitudes r.1 e t * kernel r.2 s t).re := by
  unfold recordMass
  simp only [kernel_gram]
  have h (e : Fin d) :
      (∑ s, ∑ t, conj (ρ.amplitudes r.1 e s) * ρ.amplitudes r.1 e t *
        ((weightScale r.2 : ℂ) * conj (productAmp r.2 s) * productAmp r.2 t)).re =
        weightScale r.2 * Complex.normSq (∑ s, productAmp r.2 s * ρ.amplitudes r.1 e s) := by
    rw [← real_normSq]
    rw [← re_real_mul]
    congr 1
    simp only [map_sum, map_mul]
    rw [Finset.sum_mul_sum]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro t _
    ring
  rw [Complex.re_sum]
  simp only [Finset.mul_sum]
  exact (Finset.sum_congr rfl fun e _ => h e).symm

/-- The expectation of a score equals its outcome-weighted Gram trace. -/
private theorem expectation_trace {m k d : ℕ} (ρ : MixedState m k d) (f : Record m k → ℝ) :
    expect ρ f = ∑ z, ∑ e, ∑ s, ∑ t,
      (conj (ρ.amplitudes z e s) * ρ.amplitudes z e t *
        ∑ i, kernel i s t * (f (z, i) : ℂ)).re := by
  unfold expect
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro z _
  simp only [bornTrace, ← re_mul_real, Finset.sum_mul,
    Complex.re_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [← Complex.re_sum, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The tensor moment for the constant outcome score is one. -/
private theorem spectrum_mass (s : List Word) : (spectrum s).mass = 1 := by
  induction s with
  | nil => rfl
  | cons s ss ih => simp [spectrum, Moments.prepend, ih]

/-- The first score moment is diagonal in the product syndrome basis. -/
private theorem blockScore_mean {m : ℕ} (s t : Tuple Word m) :
    (∑ i, kernel i s t * (((scores i).1 + (scores i).2 : ℝ) : ℂ)) =
      if s = t then (meanEigen (toList s) : ℂ) else 0 := by
  simp only [Complex.ofReal_add, mul_add, Finset.sum_add_distrib]
  change (moments s t).p + (moments s t).l = _
  rw [tensor_moments]
  split_ifs <;> simp [Moments.ofReal, Moments.zero, meanEigen]

/-- The second score moment is diagonal in the product syndrome basis. -/
private theorem blockScore_square {m : ℕ} (s t : Tuple Word m) :
    (∑ i, kernel i s t * (((scores i).1 + (scores i).2 : ℝ) ^ 2 : ℝ)) =
      if s = t then (secondMomentEigen (toList s) : ℂ) else 0 := by
  simp only [Complex.ofReal_pow, Complex.ofReal_add, add_sq, mul_add, Finset.sum_add_distrib]
  push_cast
  rw [show (∑ i : Tuple Sample m,
    kernel i s t * (2 * (↑(scores i).1 : ℂ) * (↑(scores i).2 : ℂ))) =
      2 * (moments s t).pl by
        rw [moments, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring]
  change (moments s t).pp + 2 * (moments s t).pl + (moments s t).ll = _
  rw [tensor_moments]
  split_ifs <;> simp [Moments.ofReal, Moments.zero, secondMomentEigen]

/-- A diagonal outcome moment reduces the Gram trace to diagonal spectral weights. -/
private theorem trace_diagonal {m k d : ℕ} (ρ : MixedState m k d)
    (f : Record m k → ℝ) (g : Fin (2 ^ k) → Tuple Word m → ℝ)
    (h : ∀ z s t, (∑ i, kernel i s t * (f (z, i) : ℂ)) =
      if s = t then (g z s : ℂ) else 0) :
    expect ρ f = ∑ z, ∑ s, diagonal ρ z s * g z s := by
  rw [expectation_trace]
  apply Finset.sum_congr rfl
  intro z _
  have elem (e : Fin d) (s t : Tuple Word m) :
      (conj (ρ.amplitudes z e s) * ρ.amplitudes z e t *
        ∑ i, kernel i s t * (f (z, i) : ℂ)).re =
      if t = s then Complex.normSq (ρ.amplitudes z e s) * g z s else 0 := by
    rw [h z s t]
    by_cases hst : t = s
    · subst t
      simp only [eq_self, ite_true, re_mul_real, real_normSq]
    · have hne := Ne.symm hst
      simp [hst, hne]
  simp only [elem]
  simp
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  simp [diagonal, Finset.sum_mul]

/-- All adaptive local outcome masses add to one for every normalized mixed state. -/
theorem total_mass {m k d : ℕ} (ρ : MixedState m k d) :
    ∑ r, recordMass ρ r = 1 := by
  have h := trace_diagonal ρ (fun _ => 1) (fun _ _ => 1) (by
    intro z s t
    simp only [Complex.ofReal_one, mul_one]
    change (moments s t).mass = _
    rw [tensor_moments]
    split_ifs <;> simp [Moments.ofReal, Moments.zero, spectrum_mass])
  simp only [expect, mul_one, diagonal] at h
  rw [h]
  rw [← ρ.normalized]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- The mean score is the diagonal spectral sum on the zero isolated-wire record. -/
private theorem mean_formula {m k d : ℕ} (ρ : MixedState m k d) :
    expect ρ recordScore =
      ∑ z, ∑ s, diagonal ρ z s * (if z = 0 then meanEigen (toList s) else 0) := by
  apply trace_diagonal
  intro z s t
  by_cases h : z = 0
  · simpa [recordScore, h] using blockScore_mean s t
  · simp [recordScore, h]

/-- The squared score has the corresponding diagonal second-moment sum. -/
private theorem square_formula {m k d : ℕ} (ρ : MixedState m k d) :
    expect ρ (fun r => recordScore r ^ 2) =
      ∑ z, ∑ s, diagonal ρ z s * (if z = 0 then secondMomentEigen (toList s) else 0) := by
  apply trace_diagonal
  intro z s t
  by_cases h : z = 0
  · simpa [recordScore, h] using blockScore_square s t
  · simp [recordScore, h]

/-- Each diagonal entry of the mixed state is nonnegative. -/
private theorem diag_nonneg {m k d : ℕ} (ρ : MixedState m k d) (z : Fin (2 ^ k))
    (s : Tuple Word m) : 0 ≤ diagonal ρ z s :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

/-- The diagonal entries of a normalized mixed state sum to one. -/
private theorem total_diag {m k d : ℕ} (ρ : MixedState m k d) :
    ∑ z, ∑ s, diagonal ρ z s = 1 := by
  rw [← ρ.normalized]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- Fidelity bias and second moment for the same Pauli score on arbitrary mixed
inputs, including coherent and entangled ensemble vectors. -/
theorem mixed_moment_bounds {m k d : ℕ} (ρ : MixedState m k d) :
    |expect ρ recordScore - fidelity ρ| ≤ (1 - fidelity ρ) / 49 ∧
    expect ρ (fun r => recordScore r ^ 2) ≤ varianceBudget m := by
  constructor
  · have h (z : Fin (2 ^ k)) (s : Tuple Word m) :
        |(if z = 0 then meanEigen (toList s) else 0) -
          (if z = 0 ∧ s = target m then 1 else 0)| ≤
          (1 - (if z = 0 ∧ s = target m then 1 else 0)) / 49 := by
      by_cases hz : z = 0
      · by_cases hs : s = target m
        · have hc := (meanEigen_bounds (toList s)).1 ((errorCount_eq_zero s).2 hs)
          simp [hz, hs, show meanEigen (toList (target m)) = 1 by rw [← hs]; exact hc]
        · have he : 0 < errorCount (toList s) :=
            Nat.pos_of_ne_zero (fun he => hs ((errorCount_eq_zero s).mp he))
          simpa [hz, hs] using (meanEigen_bounds (toList s)).2.2 he
      · norm_num [hz]
    have hf : (∑ z, ∑ s, diagonal ρ z s * (if z = 0 ∧ s = target m then 1 else 0)) =
        fidelity ρ := by simp [fidelity, ite_and, mul_ite]
    calc
      _ = |∑ z, ∑ s, diagonal ρ z s * ((if z = 0 then meanEigen (toList s) else 0) -
          (if z = 0 ∧ s = target m then 1 else 0))| := by
        simp only [mul_sub, Finset.sum_sub_distrib, hf, mean_formula]
      _ ≤ ∑ z, ∑ s, |diagonal ρ z s * ((if z = 0 then meanEigen (toList s) else 0) -
          (if z = 0 ∧ s = target m then 1 else 0))| := by
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ z, ∑ s, diagonal ρ z s *
          ((1 - (if z = 0 ∧ s = target m then 1 else 0)) / 49) := by
        apply Finset.sum_le_sum
        intro z _
        apply Finset.sum_le_sum
        intro s _
        rw [abs_mul, abs_of_nonneg (diag_nonneg ρ z s)]
        exact mul_le_mul_of_nonneg_left (h z s) (diag_nonneg ρ z s)
      _ = _ := by simp only [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul, mul_sub, mul_one,
        Finset.sum_sub_distrib, hf, total_diag]
  · rw [square_formula]
    calc
      _ ≤ ∑ z, ∑ s, diagonal ρ z s * varianceBudget m := by
        apply Finset.sum_le_sum
        intro z _
        apply Finset.sum_le_sum
        intro s _
        apply mul_le_mul_of_nonneg_left _ (diag_nonneg ρ z s)
        split_ifs
        · simpa [toList_length] using secondMomentEigen_le (toList s)
        · unfold varianceBudget
          positivity
      _ = _ := by simp [← Finset.sum_mul, total_diag]

end
end HypergraphS147
