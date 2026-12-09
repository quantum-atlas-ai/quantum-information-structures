module

public import QuantumInformationStructures.StrongEntropyDecomposition.GeneralState.StateBridge
public import QuantumInformationStructures.StrongEntropyDecomposition.GeneralState.BernoulliPinsker
public import QuantumInfo.Measurements.POVM

@[expose] public section

/-! Quantum Pinsker from the two-outcome spectral measurement and data processing. -/

set_option autoImplicit false
set_option warningAsError true

open scoped InnerProductSpace RealInnerProductSpace Matrix ComplexOrder
open HermitianMat

namespace StrongEntropyStateBridge

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

/-- A nonzero positive effect has positive expectation in a full-support state. -/
private theorem inner_effect_pos (P : MState I) (hP : P.M.mat.PosDef)
    (E : HermitianMat I ℂ) (hE : 0 ≤ E) (hne : E ≠ 0) : 0 < ⟪E,P.M⟫_ℝ := by
  let : P.M.NonSingular := nonSingular_of_posDef hP
  refine lt_of_le_of_ne (inner_ge_zero hE P.nonneg) (Ne.symm ?_)
  intro he
  have hsub := (inner_zero_iff hE P.nonneg).mp he
  rw [nonSingular_ker_bot, le_bot_iff] at hsub
  have hlin : E.lin.toLinearMap = 0 := LinearMap.range_eq_bot.mp hsub
  apply hne
  apply HermitianMat.ext
  apply Matrix.mulVec_injective
  funext v
  have hh := LinearMap.congr_fun hlin (WithLp.toLp 2 v)
  simpa [HermitianMat.lin, Matrix.toLpLin_apply] using congrArg (WithLp.ofLp) hh

/-- The expectation difference of the positive spectral projection is half the
trace norm of the state difference. -/
private theorem spectral_effect_gap (R P : MState I) :
    2 * ⟪{P.M ≤ₚ R.M}, R.M - P.M⟫_ℝ = (R.m - P.m).traceNorm := by
  let X := R.M - P.M
  have hzero : X.trace = 0 := by simp [X, HermitianMat.trace_sub]
  have htr : ∑ i, X.H.eigenvalues i = 0 := by rw [sum_eigenvalues_eq_trace, hzero]
  change 2 * ⟪X.cfc (fun x ↦ if 0 ≤ x then 1 else 0), X⟫_ℝ = X.mat.traceNorm
  rw [real_inner_comm, inner_eq_re_trace, trace_mul_cfc,
    Matrix.traceNorm_Hermitian_eq_sum_abs_eigenvalues X.H]
  change 2 * (∑ i, X.H.eigenvalues i * (if 0 ≤ X.H.eigenvalues i then 1 else 0)) =
    ∑ i, |X.H.eigenvalues i|
  have hf (x : ℝ) : |x| = 2 * (x * (if 0 ≤ x then 1 else 0)) - x := by
    split_ifs with hx
    · simp [abs_of_nonneg hx]
      ring
    · simp [abs_of_neg (lt_of_not_ge hx)]
  have he :
      (∑ i, |X.H.eigenvalues i|) =
      ∑ i, (2 * (X.H.eigenvalues i * (if 0 ≤ X.H.eigenvalues i then 1 else 0)) -
        X.H.eigenvalues i) := Finset.sum_congr rfl fun i _ => hf _
  rw [he, Finset.sum_sub_distrib, ← Finset.mul_sum, htr, sub_zero]

/-- The trace-log expression for two diagonal quantum states is their classical
relative entropy with the zero-mass convention. -/
private theorem diagonal_divergence (p q : ProbDistribution Bool) :
    divergence (MState.ofClassical p) (MState.ofClassical q) =
      ∑ b, (p b : ℝ) * (Real.log (p b) - Real.log (q b)) := by
  rw [divergence, MState.coe_ofClassical, MState.coe_ofClassical]
  simp only [HermitianMat.log, HermitianMat.cfc_diagonal, ← HermitianMat.diagonal_sub,
    HermitianMat.inner_eq_re_trace]
  simp [HermitianMat.diagonal, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
    Function.comp_apply, Pi.sub_apply]

/-- Quantum relative entropy in nats bounds one half of the squared trace distance
in the unhalved trace norm. This includes singular inputs. -/
theorem quantum_pinsker (R P : MState I) (hP : P.M.mat.PosDef) :
    (R.m - P.m).traceNorm ^ 2 ≤ 2 * divergence R P := by
  let E := {P.M ≤ₚ R.M}
  have hE : 0 ≤ E := projLE_nonneg _ _
  have hEc : 0 ≤ 1 - E := sub_nonneg.mpr (projLE_le_one _ _)
  let Λ : POVM Bool I :=
    ⟨fun b => if b then E else 1 - E, by intro b; cases b; exact hEc; exact hE,
      by simp⟩
  let p : ProbDistribution Bool := Λ.measure R
  let q : ProbDistribution Bool := Λ.measure P
  have hp : (p true : ℝ) = ⟪E,R.M⟫_ℝ := by rfl
  have hq : (q true : ℝ) = ⟪E,P.M⟫_ℝ := by rfl
  have hpc : (p false : ℝ) = 1 - (p true : ℝ) := by
    have hs := p.normalized
    rw [Fintype.sum_bool] at hs
    linarith
  have hqc : (q false : ℝ) = 1 - (q true : ℝ) := by
    have hs := q.normalized
    rw [Fintype.sum_bool] at hs
    linarith
  have hgap : 2 * ((p true : ℝ) - (q true : ℝ)) = (R.m - P.m).traceNorm := by
    rw [hp, hq, ← HermitianMat.inner_sub_left]
    exact spectral_effect_gap R P
  by_cases heq : (R.m - P.m).traceNorm = 0
  · rw [heq]
    have hn := divergence_nonneg R P hP
    linarith only [hn]
  have hgapPos : 0 < (R.m - P.m).traceNorm :=
    lt_of_le_of_ne (Matrix.traceNorm_nonneg _) (Ne.symm heq)
  have hpos : 0 < (q true : ℝ) := by
    rw [hq]
    apply inner_effect_pos P hP E hE
    intro h
    rw [hp, hq, h, HermitianMat.inner_zero_left, HermitianMat.inner_zero_left] at hgap
    linarith
  have hq1 : (q true : ℝ) < 1 := by
    have hpp : (p true : ℝ) ≤ 1 := (p true).2.2
    linarith
  have hqp : (MState.ofClassical q).M.mat.PosDef := by
    rw [MState.coe_ofClassical]
    apply Matrix.posDef_diagonal_iff.mpr
    intro i
    cases i
    · exact RCLike.ofReal_pos.mpr (show 0 < (q false : ℝ) by rw [hqc]; linarith)
    · exact RCLike.ofReal_pos.mpr hpos
  let : P.M.NonSingular := nonSingular_of_posDef hP
  have hd := sandwichedRenyiEntropy_DPI_eq_one R P Λ.measureDiscard
  rw [POVM.measureDiscard_apply, POVM.measureDiscard_apply] at hd
  have hmono : divergence (MState.ofClassical p) (MState.ofClassical q) ≤ divergence R P := by
    rw [divergence_eq _ _ hqp, divergence_eq R P hP]
    exact ENNReal.toReal_mono qRelativeEnt_ne_top hd
  rw [diagonal_divergence, Fintype.sum_bool, hpc, hqc] at hmono
  have hp' : (p true : ℝ) ∈ Set.Icc 0 1 := (p true).2
  have hbin := bernoulli_pinsker hp' ⟨hpos, hq1⟩
  rw [← hgap]
  nlinarith only [hbin, hmono]

end
end StrongEntropyStateBridge
