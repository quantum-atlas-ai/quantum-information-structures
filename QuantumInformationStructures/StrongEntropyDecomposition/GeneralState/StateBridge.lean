module

public import QuantumInfo.Entropy.DPI
public import QuantumInfo.Entropy.SSA
public import QuantumInfo.ForMathlib.MatrixNorm.TraceNorm
public import Mathlib.Tactic.Linarith.Frontend

@[expose] public section

/-! Partial traces, trace-log relative entropy and the CMI defect on finite-dimensional states. -/

set_option autoImplicit false
set_option warningAsError true

open scoped InnerProductSpace RealInnerProductSpace Kronecker Matrix Matrix.Norms.L2Operator ComplexOrder
open HermitianMat

namespace StrongEntropyStateBridge

noncomputable section

variable {A C D I J : Type}
variable [Fintype A] [Fintype C] [Fintype D]
variable [DecidableEq A] [DecidableEq C] [DecidableEq D]
variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Finite trace-log form, including singular input states. -/
def divergence (R P : MState I) : ℝ :=
  ⟪R.M, R.M.log - P.M.log⟫_ℝ

/-- With a positive definite reference, the trace-log form equals the library relative entropy. -/
theorem divergence_eq (R P : MState I) (hP : P.M.mat.PosDef) :
    divergence R P = (qRelativeEnt R P).toReal := by
  let : P.M.NonSingular := nonSingular_of_posDef hP
  have hk : P.M.ker ≤ R.M.ker := by
    rw [nonSingular_ker_bot]
    exact bot_le
  have he := congrArg EReal.toReal (qRelativeEnt_ker hk)
  simpa [divergence] using he.symm

/-- Trace-log divergence against a positive definite reference is nonnegative. -/
theorem divergence_nonneg (R P : MState I) (hP : P.M.mat.PosDef) :
    0 ≤ divergence R P := by
  rw [divergence_eq R P hP]
  exact ENNReal.toReal_nonneg

/-- Partial trace of the first factor contracts the trace-log divergence. -/
theorem divergence_traceLeft_le (R P : MState (I × J)) (hP : P.M.mat.PosDef) :
    divergence R.traceLeft P.traceLeft ≤ divergence R P := by
  let : Nonempty I := (nonempty_prod.mp P.nonempty).1
  let : P.M.NonSingular := nonSingular_of_posDef hP
  have hd := sandwichedRenyiEntropy_DPI_eq_one R P (CPTPMap.traceLeft (d₁ := I) (d₂ := J))
  rw [CPTPMap.traceLeft_eq_MState_traceLeft, CPTPMap.traceLeft_eq_MState_traceLeft] at hd
  rw [divergence_eq _ _ (PosDef_traceLeft P.M hP), divergence_eq R P hP]
  exact ENNReal.toReal_mono qRelativeEnt_ne_top hd

/-- Partial trace of the last factor contracts the trace-log divergence. -/
theorem divergence_traceRight_le (R P : MState (I × J)) (hP : P.M.mat.PosDef) :
    divergence R.traceRight P.traceRight ≤ divergence R P := by
  let : Nonempty J := (nonempty_prod.mp P.nonempty).2
  let : P.M.NonSingular := nonSingular_of_posDef hP
  have hd := sandwichedRenyiEntropy_DPI_eq_one R P
    (CPTPMap.traceRight (d₁ := I) (d₂ := J))
  rw [CPTPMap.traceRight_eq_MState_traceRight, CPTPMap.traceRight_eq_MState_traceRight] at hd
  rw [divergence_eq _ _ (PosDef_traceRight P.M hP), divergence_eq R P hP]
  exact ENNReal.toReal_mono qRelativeEnt_ne_top hd

omit [DecidableEq I] in
/-- Adjointness of extension by an identity on the last factor and partial trace. -/
private theorem liftRight_inner (X : HermitianMat I ℂ) (Y : HermitianMat (I × J) ℂ) :
    ⟪X ⊗ₖ (1 : HermitianMat J ℂ), Y⟫_ℝ = ⟪X,Y.traceRight⟫_ℝ := by
  rw [inner_comm]
  have h : Matrix.trace (Y.mat * (X.mat ⊗ₖ (1 : Matrix J J ℂ))) =
      Matrix.trace (X.mat * Y.traceRight.mat) := by
    simp [Matrix.trace, Matrix.mul_apply]
    simp [Matrix.traceRight, Matrix.one_apply, mul_comm]
    simp only [Finset.sum_sigma', Finset.mul_sum _ _ _]
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun x _ => ⟨x.snd.1, x.fst.1, x.fst.2⟩) ?_ ?_ ?_ ?_ <;>
      aesop (add simp [Finset.mem_filter, Sigma.ext_iff, Prod.ext_iff])
  exact congrArg Complex.re h

omit [DecidableEq J] in
/-- Adjointness of extension by an identity on the first factor and partial trace. -/
private theorem liftLeft_inner (X : HermitianMat J ℂ) (Y : HermitianMat (I × J) ℂ) :
    ⟪(1 : HermitianMat I ℂ) ⊗ₖ X, Y⟫_ℝ = ⟪X,Y.traceLeft⟫_ℝ := by
  convert liftRight_inner X (Y.reindex (Equiv.prodComm I J)) using 1
  · refine congrArg (fun x : ℂ => x.re) ?_
    refine Finset.sum_bij (fun x _ => (x.2, x.1)) ?_ ?_ ?_ ?_ <;> simp [Matrix.mul_apply]
    intro a b
    rw [← Equiv.sum_comp (Equiv.prodComm I J)]
    simp [mul_comm]
    rfl
  · rfl

/-- The reference conditional mutual information operator with each marginal log extended
by the identity on the omitted factors. The tripartite index order is A, D, C. -/
def defect (P : MState (A × D × C)) : HermitianMat (A × D × C) ℂ :=
  P.M.log + (1 : HermitianMat A ℂ) ⊗ₖ
      (P.traceLeft.traceRight.M.log ⊗ₖ (1 : HermitianMat C ℂ)) -
    (P.assoc'.traceRight.M.log ⊗ₖ (1 : HermitianMat C ℂ)).reindex
      (Equiv.prodAssoc A D C) -
    (1 : HermitianMat A ℂ) ⊗ₖ P.traceLeft.M.log

/-- A signed sum of the four relative entropies is the input CMI minus the defect pairing. -/
theorem marginal_defect_identity (R P : MState (A × D × C)) :
    divergence R P + divergence R.traceLeft.traceRight P.traceLeft.traceRight -
      divergence R.assoc'.traceRight P.assoc'.traceRight -
      divergence R.traceLeft P.traceLeft =
      (Sᵥₙ R.assoc'.traceRight + Sᵥₙ R.traceLeft - Sᵥₙ R - Sᵥₙ R.traceLeft.traceRight) -
      ⟪defect P, R.M⟫_ℝ := by
  have hAssoc :
      ⟪(P.assoc'.traceRight.M.log ⊗ₖ (1 : HermitianMat C ℂ)).reindex
            (Equiv.prodAssoc A D C), R.M⟫_ℝ =
      ⟪P.assoc'.traceRight.M.log, R.assoc'.traceRight.M⟫_ℝ := by
    rw [reindex_inner, liftRight_inner]
    rfl
  simp only [divergence, defect, HermitianMat.inner_sub_left, HermitianMat.inner_sub_right,
    HermitianMat.inner_add_left, liftLeft_inner, liftRight_inner, hAssoc, Sᵥₙ_eq_neg_trace_log]
  simp only [MState.traceLeft, MState.traceRight] at *
  simp only [real_inner_comm]
  ring

/-- The expectation of a Hermitian matrix in a state is bounded above by its operator norm. -/
theorem defect_expectation_le (R : MState I) (X : HermitianMat I ℂ) :
    ⟪X,R.M⟫_ℝ ≤ ‖X.mat‖ := by
  rw [inner_eq_re_trace]
  calc
    (X.mat * R.M.mat).trace.re ≤ ‖(X.mat * R.M.mat).trace‖ := Complex.re_le_norm _
    _ ≤ (X.mat * R.M.mat).traceNorm := Matrix.abs_trace_le_traceNorm _
    _ ≤ ‖X.mat‖ * R.M.mat.traceNorm := Matrix.traceNorm_mul_le_opNorm_traceNorm _ _
    _ = ‖X.mat‖ := by rw [MState.mat_M, R.traceNorm_eq_one, mul_one]

/-- The signed sum has the uniform lower bound minus the operator-norm defect. -/
theorem marginal_unscaled_bound (R P : MState (A × D × C)) :
    -‖(defect P).mat‖ ≤
      divergence R P + divergence R.traceLeft.traceRight P.traceLeft.traceRight -
        divergence R.assoc'.traceRight P.assoc'.traceRight -
        divergence R.traceLeft P.traceLeft := by
  rw [marginal_defect_identity]
  have hs := Sᵥₙ_strong_subadditivity R
  dsimp only at hs
  linarith only [hs, defect_expectation_le R (defect P)]

variable {B : Type} [Fintype B] [DecidableEq B]

/-- The loss under discarding the first subsystem and then retaining only the conditioning
system has the required data-processing order. -/
theorem four_party_data_processing (R P : MState (B × (A × D × C)))
    (hP : P.M.mat.PosDef) :
    let S := R.traceLeft
    let Q := P.traceLeft
    let F := divergence R P
    let F₃ := divergence S Q
    let fd := divergence S.traceLeft.traceRight Q.traceLeft.traceRight
    0 ≤ fd ∧ fd ≤ F₃ ∧ F₃ ≤ F := by
  let : Nonempty B := (nonempty_prod.mp P.nonempty).1
  let : Nonempty A := (nonempty_prod.mp P.traceLeft.nonempty).1
  let : Nonempty C := (nonempty_prod.mp P.traceLeft.traceLeft.nonempty).2
  have h₃ := PosDef_traceLeft P.M hP
  have hdc := PosDef_traceLeft P.traceLeft.M h₃
  have hd := PosDef_traceRight P.traceLeft.traceLeft.M hdc
  exact ⟨divergence_nonneg _ _ hd,
    (divergence_traceRight_le _ _ hdc).trans (divergence_traceLeft_le _ _ h₃),
    divergence_traceLeft_le R P hP⟩

/-- The four-party gap is at least the loss from discarding B minus the CMI defect. -/
theorem four_party_unscaled_bound (R P : MState (B × (A × D × C))) :
    let S := R.traceLeft
    let Q := P.traceLeft
    let F := divergence R P
    let F₃ := divergence S Q
    let fd := divergence S.traceLeft.traceRight Q.traceLeft.traceRight
    let fad := divergence S.assoc'.traceRight Q.assoc'.traceRight
    let fcd := divergence S.traceLeft Q.traceLeft
    let h := ‖(defect Q).mat‖
    (F - F₃) - h ≤ (2 * F - fad - fcd) - (F - fd) := by
  dsimp only
  linarith only [marginal_unscaled_bound R.traceLeft P.traceLeft]

/-- The full four-party gap dominates the cost of discarding B at zero defect. -/
theorem four_party_zero_defect (R P : MState (B × (A × D × C)))
    (hzero : ‖(defect P.traceLeft).mat‖ = 0) :
    let S := R.traceLeft
    let Q := P.traceLeft
    let F := divergence R P
    let F₃ := divergence S Q
    let fd := divergence S.traceLeft.traceRight Q.traceLeft.traceRight
    let fad := divergence S.assoc'.traceRight Q.assoc'.traceRight
    let fcd := divergence S.traceLeft Q.traceLeft
    F - F₃ ≤ (2 * F - fad - fcd) - (F - fd) := by
  have h := four_party_unscaled_bound R P
  dsimp only at h
  simpa only [hzero, sub_zero] using h

/-- A fixed deficit forces the unscaled entropy cost plus the CMI of the input to be at most
the defect of the reference. The input may be singular. -/
theorem four_party_deficit_cmi (R P : MState (B × (A × D × C))) (δ : ℝ)
    (hG : 0 < divergence R P -
      divergence R.traceLeft.traceLeft.traceRight P.traceLeft.traceLeft.traceRight)
    (hdeficit : (2 * divergence R P -
      divergence R.traceLeft.assoc'.traceRight P.traceLeft.assoc'.traceRight -
      divergence R.traceLeft.traceLeft P.traceLeft.traceLeft) /
      (divergence R P -
      divergence R.traceLeft.traceLeft.traceRight P.traceLeft.traceLeft.traceRight) ≤ 1 - δ) :
    let S := R.traceLeft
    let Q := P.traceLeft
    δ * (divergence R P - divergence S.traceLeft.traceRight Q.traceLeft.traceRight) +
      (divergence R P - divergence S Q) +
      (Sᵥₙ S.assoc'.traceRight + Sᵥₙ S.traceLeft - Sᵥₙ S - Sᵥₙ S.traceLeft.traceRight) ≤
      ‖(defect Q).mat‖ := by
  dsimp only
  have hN := (div_le_iff₀ hG).mp hdeficit
  rw [sub_mul, one_mul] at hN
  linarith only [hN, marginal_defect_identity R.traceLeft P.traceLeft,
    defect_expectation_le R.traceLeft (defect P.traceLeft)]

end
end StrongEntropyStateBridge
