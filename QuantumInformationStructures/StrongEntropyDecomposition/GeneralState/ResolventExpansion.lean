module

public import QuantumInfo.ForMathlib.MatrixNorm.TraceNorm
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Algebraic resolvent expansion and a trace bound for its fourth-order remainder. -/

set_option autoImplicit false
set_option warningAsError true

open scoped Matrix.Norms.L2Operator
open scoped MatrixOrder ComplexOrder

namespace StrongEntropyStateBridge

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

/-- A positive spectral floor on a square matrix bounds the norm of its inverse. -/
theorem inverse_norm_le_inv_floor (P : Matrix I I ℂ) {b : ℝ}
    (hb : 0 < b) (hfloor : algebraMap ℝ (Matrix I I ℂ) b ≤ P) :
    ‖P⁻¹‖ ≤ b⁻¹ := by
  let a : ℝˣ := Units.mk0 b hb.ne'
  let A := Units.map (algebraMap ℝ (Matrix I I ℂ)).toMonoidHom a
  have hA : (0 : Matrix I I ℂ) ≤ A := by
    change 0 ≤ algebraMap ℝ (Matrix I I ℂ) b
    exact algebraMap_nonneg (Matrix I I ℂ) hb.le
  have hPu : IsUnit P := CStarAlgebra.isUnit_of_le _ hfloor (A.isUnit.isStrictlyPositive hA)
  let U := hPu.unit
  have hU : (U : Matrix I I ℂ) = P := hPu.unit_spec
  have hbound : (↑U⁻¹ : Matrix I I ℂ) ≤ (↑A⁻¹ : Matrix I I ℂ) :=
    CStarAlgebra.inv_le_inv hA (hU.symm ▸ hfloor)
  have hInv : P⁻¹ = (↑U⁻¹ : Matrix I I ℂ) := by
    apply Matrix.inv_eq_right_inv
    rw [← hU]
    exact U.mul_inv
  rw [hInv]
  apply (CStarAlgebra.norm_le_iff_le_algebraMap _ (inv_nonneg.mpr hb.le)
    (CFC.inv_nonneg_of_nonneg U (hU.symm ▸ hA.trans hfloor))).mpr
  exact hbound

/-- The resolvent identity through cubic order with an exact fourth-order remainder. -/
theorem resolvent_cubic_identity (P W : Matrix I I ℂ) (t : ℂ)
    (hP : IsUnit P) (hQ : IsUnit (P + t • W)) :
    (P + t • W)⁻¹ =
      (1 - t • (P⁻¹ * W) + (t • (P⁻¹ * W))^2 - (t • (P⁻¹ * W))^3) * P⁻¹ +
        (t • (P⁻¹ * W))^4 * (P + t • W)⁻¹ := by
  set X := t • (P⁻¹ * W)
  have hshift : (1 + X) * (P + t • W)⁻¹ = P⁻¹ := by
    have hfac : 1 + X = P⁻¹ * (P + t • W) := by
      rw [Matrix.mul_add, Matrix.nonsing_inv_mul P (P.isUnit_iff_isUnit_det.mp hP),
        Matrix.mul_smul]
    rw [hfac, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hQ),
      Matrix.mul_one]
  rw [← hshift]
  noncomm_ring

/-- Cancel the constant identity terms in the finite-cutoff relative-entropy
integrand before substituting the cubic resolvent expansion. -/
theorem relative_resolvent_integrand (P W : Matrix I I ℂ) (u t : ℂ)
    (hP : IsUnit (P + u • 1)) (hQ : IsUnit (P + t • W + u • 1)) :
    let Q := P + t • W
    let R := (P + u • 1)⁻¹
    let T := (Q + u • 1)⁻¹
    Q * (R - T) = t • (W * R) + u • (T - R) := by
  dsimp only
  set Q := P + t • W
  set R := (P + u • 1)⁻¹
  set T := (Q + u • 1)⁻¹
  have hR : (P + u • 1) * R = 1 :=
    Matrix.mul_nonsing_inv _ ((P + u • 1).isUnit_iff_isUnit_det.mp hP)
  have hT : (Q + u • 1) * T = 1 :=
    Matrix.mul_nonsing_inv _ ((Q + u • 1).isUnit_iff_isUnit_det.mp hQ)
  have hQR : Q * R = 1 - u • R + t • (W * R) := by
    have hp : P * R + u • R = 1 := by
      simpa only [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul] using hR
    rw [← hp]
    dsimp only [Q]
    rw [Matrix.add_mul, Matrix.smul_mul]
    abel
  have hQT : Q * T = 1 - u • T := by
    have he : Q * T + u • T = 1 := by
      simpa only [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul] using hT
    exact eq_sub_of_add_eq he
  rw [Matrix.mul_sub, hQR, hQT, smul_sub]
  abel

/-- All constant, linear, quadratic and cubic terms of the relative entropy
integrand, with the quartic residual displayed as a separate matrix product. -/
theorem relative_resolvent_cubic (P W : Matrix I I ℂ) (u t : ℂ)
    (hP : IsUnit (P + u • 1)) (hQ : IsUnit (P + t • W + u • 1)) :
    let Q := P + t • W
    let R := (P + u • 1)⁻¹
    let T := (Q + u • 1)⁻¹
    Q * (R - T) =
      t • (W * R - u • ((R * W) * R)) +
      (u * t^2) • ((R * W)^2 * R) -
      (u * t^3) • ((R * W)^3 * R) +
      (u * t^4) • ((R * W)^4 * T) := by
  dsimp only
  set R := (P + u • 1)⁻¹
  set T := (P + t • W + u • 1)⁻¹
  have ht : T = (1 - t • (R * W) + (t • (R * W))^2 - (t • (R * W))^3) * R +
      (t • (R * W))^4 * T := by
    have hh : P + u • 1 + t • W = P + t • W + u • 1 := add_right_comm _ _ _
    have he := resolvent_cubic_identity (P + u • 1) W t hP (hh.symm ▸ hQ)
    rw [hh] at he
    exact he
  rw [relative_resolvent_integrand P W u t hP hQ]
  change t • (W * R) + u • (T - R) = _
  nth_rw 1 [ht]
  simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul,
    smul_pow, smul_add, smul_sub, smul_smul]
  module

/-- Bound a trace coefficient using one trace-norm factor and operator norms
for all the other factors. -/
theorem resolvent_trace_power_le (R W T : Matrix I I ℂ) (n : ℕ) (hn : 0 < n) {b : ℝ}
    (hR : ‖R‖ ≤ b) (hT : ‖T‖ ≤ b) (hW : ‖W‖ ≤ 1)
    (htraceW : W.traceNorm ≤ 1) :
    |(((R * W)^(n+1) * T).trace).re| ≤ b^(n+2) := by
  have hb : 0 ≤ b := (norm_nonneg R).trans hR
  have hRW : ‖R * W‖ ≤ b := calc
    ‖R * W‖ ≤ ‖R‖ * ‖W‖ := norm_mul_le _ _
    _ ≤ b * 1 := mul_le_mul hR hW (norm_nonneg _) hb
    _ = b := mul_one _
  have hpow : ‖(R * W)^n‖ ≤ b^n :=
    (norm_pow_le' _ hn).trans (pow_le_pow_left₀ (norm_nonneg _) hRW _)
  have htail : ((R * W) * T).traceNorm ≤ b^2 := calc
    ((R * W) * T).traceNorm ≤ (R * W).traceNorm * ‖T‖ :=
      Matrix.traceNorm_mul_le_traceNorm_opNorm _ _
    _ ≤ (‖R‖ * W.traceNorm) * ‖T‖ :=
      mul_le_mul_of_nonneg_right (Matrix.traceNorm_mul_le_opNorm_traceNorm _ _)
        (norm_nonneg T)
    _ ≤ b^2 := by
      have hp : ‖R‖ * W.traceNorm ≤ b * 1 :=
        mul_le_mul hR htraceW (Matrix.traceNorm_nonneg _) hb
      simpa [pow_two] using mul_le_mul (show ‖R‖ * W.traceNorm ≤ b by simpa using hp)
        hT (norm_nonneg T) hb
  have hsplit : (R * W)^(n+1) * T = (R * W)^n * ((R * W) * T) := by
    rw [← Matrix.mul_assoc, ← pow_succ]
  rw [hsplit]
  calc
    _ ≤ ‖(((R * W)^n * ((R * W) * T)).trace)‖ := Complex.abs_re_le_norm _
    _ ≤ ((R * W)^n * ((R * W) * T)).traceNorm := Matrix.abs_trace_le_traceNorm _
    _ ≤ ‖(R * W)^n‖ * ((R * W) * T).traceNorm :=
      Matrix.traceNorm_mul_le_opNorm_traceNorm _ _
    _ ≤ b^n * b^2 := mul_le_mul hpow htail (Matrix.traceNorm_nonneg _) (by positivity)
    _ = b^(n+2) := (pow_add b n 2).symm

/-- The exact quartic residual has five bounded resolvent factors. -/
theorem resolvent_trace_factor_le (R W T : Matrix I I ℂ) {b : ℝ}
    (hR : ‖R‖ ≤ b) (hT : ‖T‖ ≤ b) (hW : ‖W‖ ≤ 1) (htraceW : W.traceNorm ≤ 1) :
    |(((R * W)^4 * T).trace).re| ≤ b^5 :=
  resolvent_trace_power_le R W T 3 (by decide) hR hT hW htraceW

end
end StrongEntropyStateBridge
