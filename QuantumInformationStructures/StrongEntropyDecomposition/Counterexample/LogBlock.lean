module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Inv
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Ring.Basic

/-! The two eigenvalues are labelled by their values at zero coupling. -/

@[expose] public section

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace QuantumInformationStructures.StrongEntropyDecomposition.Counterexample

noncomputable section

def gap (a b y : ℝ) : ℝ := (b - a) * Real.sqrt (1 + 4 * y / (b - a)^2)

def eigA (a b y : ℝ) : ℝ := (a + b - gap a b y) / 2

def eigB (a b y : ℝ) : ℝ := (a + b + gap a b y) / 2

def dividedLog (a b y : ℝ) : ℝ :=
  (Real.log (eigB a b y) - Real.log (eigA a b y)) / (eigB a b y - eigA a b y)

def log00 (a b y : ℝ) : ℝ := Real.log (eigA a b y) + dividedLog a b y * (a - eigA a b y)

def log11 (a b y : ℝ) : ℝ := Real.log (eigB a b y) + dividedLog a b y * (b - eigB a b y)

def blockLoss (q a b y : ℝ) : ℝ :=
  q * a * (Real.log a - log00 a b y) + (1 - q) * b * (Real.log b - log11 a b y)

def logSlope (a b : ℝ) : ℝ := (Real.log b - Real.log a) / (b - a)

def coeff (q a b : ℝ) : ℝ :=
  (2*q - 1 + ((1-q)*b - q*a) * logSlope a b) / (b - a)

/-- The signed gap at zero is the difference of the diagonal entries. -/
@[simp] theorem gap_zero (a b : ℝ) : gap a b 0 = b - a := by simp [gap]

/-- The first labelled eigenvalue is the first diagonal entry at zero. -/
@[simp] theorem eigA_zero (a b : ℝ) : eigA a b 0 = a := by simp [eigA]; ring

/-- The second labelled eigenvalue is the second diagonal entry at zero. -/
@[simp] theorem eigB_zero (a b : ℝ) : eigB a b 0 = b := by simp [eigB]; ring

/-- The divided difference at zero coupling. -/
@[simp] theorem dividedLog_zero (a b : ℝ) : dividedLog a b 0 = logSlope a b := by
  simp [dividedLog, logSlope]

/-- The loss vanishes when the block agrees with its diagonal. -/
@[simp] theorem blockLoss_zero (q a b : ℝ) : blockLoss q a b 0 = 0 := by
  simp [blockLoss, log00, log11]

/-- Differentiating the signed root with respect to the squared coupling. -/
theorem hasDerivAt_gap {a b : ℝ} (h : a ≠ b) :
    HasDerivAt (gap a b) (2 / (b - a)) 0 := by
  have hd : b - a ≠ 0 := sub_ne_zero.mpr h.symm
  have hinner : HasDerivAt (fun y : ℝ => 1 + 4 * y / (b - a)^2)
      (4 / (b - a)^2) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_mul 4).div_const ((b-a)^2)).const_add 1
  convert (hinner.sqrt (by simp)).const_mul (b - a) using 1
  · rfl
  · simp only [mul_zero, zero_div, add_zero, Real.sqrt_one, mul_one]
    field_simp [hd]
    norm_num

/-- Derivative of the eigenvalue issuing from the first diagonal entry. -/
theorem hasDerivAt_eigA {a b : ℝ} (h : a ≠ b) :
    HasDerivAt (eigA a b) (-(b - a)⁻¹) 0 := by
  convert (((hasDerivAt_gap h).const_sub (a+b)).div_const 2) using 1
  · rfl
  · ring

/-- Derivative of the eigenvalue issuing from the second diagonal entry. -/
theorem hasDerivAt_eigB {a b : ℝ} (h : a ≠ b) :
    HasDerivAt (eigB a b) ((b - a)⁻¹) 0 := by
  convert (((hasDerivAt_gap h).const_add (a+b)).div_const 2) using 1
  · rfl
  · ring

/-- The off-diagonal log multiplier is differentiable near zero coupling. -/
theorem differentiableAt_dividedLog {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a ≠ b) :
    DifferentiableAt ℝ (dividedLog a b) 0 := by
  have hA := (hasDerivAt_eigA h).differentiableAt
  have hB := (hasDerivAt_eigB h).differentiableAt
  exact ((hB.log (by simpa using hb.ne')).sub (hA.log (by simpa using ha.ne'))).div
    (hB.sub hA) (by simpa using sub_ne_zero.mpr h.symm)

/-- The derivative in squared coupling of the exact diagonal log loss. -/
theorem hasDerivAt_blockLoss (q : ℝ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (h : a ≠ b) :
    HasDerivAt (blockLoss q a b) (coeff q a b) 0 := by
  have hA := hasDerivAt_eigA h
  have hB := hasDerivAt_eigB h
  have hL := (differentiableAt_dividedLog ha hb h).hasDerivAt
  have d₀ := (hA.log (by simpa using ha.ne')).add (hL.mul (hA.const_sub a))
  have d₁ := (hB.log (by simpa using hb.ne')).add (hL.mul (hB.const_sub b))
  convert (((d₀.const_sub (Real.log a)).const_mul (q*a)).add
    ((d₁.const_sub (Real.log b)).const_mul ((1-q)*b))) using 1
  · rfl
  · have hd : b - a ≠ 0 := sub_ne_zero.mpr h.symm
    simp [coeff]
    field_simp [ha.ne', hb.ne', hd]
    ring

/-- Dividing by the nonzero squared coupling extracts the log loss coefficient. -/
theorem blockLoss_tendsto (q : ℝ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (h : a ≠ b) :
    Tendsto (fun y => blockLoss q a b y / y) (𝓝[≠] 0) (𝓝 (coeff q a b)) := by
  simpa [div_eq_mul_inv, mul_comm] using (hasDerivAt_blockLoss q ha hb h).tendsto_slope_zero

/-- With coupling `t*x`, division by `t²` gives the coefficient multiplied by `x²`. -/
theorem scaled_blockLoss_tendsto (q : ℝ) {a b x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (h : a ≠ b) (hx : x ≠ 0) :
    Tendsto (fun t : ℝ => blockLoss q a b ((t*x)^2) / t^2)
      (𝓝[>] 0) (𝓝 (coeff q a b * x^2)) := by
  have ht : Tendsto (fun t : ℝ => (t*x)^2) (𝓝[>] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun t : ℝ => (t*x)^2) 0 :=
        (continuous_id.mul continuous_const |>.pow 2).continuousAt
      have ht : Tendsto (fun t : ℝ => (t*x)^2) (𝓝 0) (𝓝 0) := by
        simpa only [zero_mul, zero_pow (by decide : (2 : ℕ) ≠ 0)] using hc.tendsto
      exact ht.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : 0 < t := ht
      simpa using pow_ne_zero 2 (mul_ne_zero ht'.ne' hx)
  refine (((blockLoss_tendsto q ha hb h).comp ht).mul_const (x^2)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  simp only [Function.comp_apply, mul_pow]
  field_simp [ht'.ne', hx]

end

end QuantumInformationStructures.StrongEntropyDecomposition.Counterexample
