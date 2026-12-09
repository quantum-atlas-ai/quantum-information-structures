module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic

/-!
# Single-qubit measurement backaction (real toy model)

This file records the smallest real-amplitude measurement model used to check
the algebraic backaction story: the two Pauli matrices `X` and `Z`, their
projectors, Born weights, deterministic repetition of a projective
measurement, and the randomization of the complementary observable.

It is deliberately one qubit, real amplitudes, no phases, no entanglement and
no multi-qubit dynamics.  It is not a full quantum-mechanics formalization and
does not assert any decoder, distance or threshold result.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

namespace QecReproduction

namespace QubitMeasurementBackaction

abbrev QubitVec := Fin 2 → ℝ
abbrev QubitMat := Matrix (Fin 2) (Fin 2) ℝ

/-- Pauli `X`. -/
def pauliX : QubitMat := !![0, 1; 1, 0]

/-- Pauli `Z`. -/
def pauliZ : QubitMat := !![1, 0; 0, -1]

/-- The `+1` projection `(1+P)/2`. -/
noncomputable def projPlus (P : QubitMat) : QubitMat :=
  (1 / 2 : ℝ) • (1 + P)

/-- The `-1` projection `(1-P)/2`. -/
noncomputable def projMinus (P : QubitMat) : QubitMat :=
  (1 / 2 : ℝ) • (1 - P)

/-- Real inner product on a qubit vector. -/
def qinner (ψ φ : QubitVec) : ℝ := ψ 0 * φ 0 + ψ 1 * φ 1

/-- Unnormalized Born weight `⟪ψ, Π ψ⟫`. -/
def bornWeight (ψ : QubitVec) (M : QubitMat) : ℝ :=
  qinner ψ (M.mulVec ψ)

/-- Source contract for `QecReproduction.QubitMeasurementBackaction.pauliX_sq` with the stated hypotheses. -/
lemma pauliX_sq : pauliX * pauliX = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliX, Matrix.mul_apply]

/-- Source contract for `QecReproduction.QubitMeasurementBackaction.pauliZ_sq` with the stated hypotheses. -/
lemma pauliZ_sq : pauliZ * pauliZ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.mul_apply]

/-- Source contract for `QecReproduction.QubitMeasurementBackaction.pauliX_anticommute` with the stated hypotheses. -/
lemma pauliX_anticommute : pauliX * pauliZ = - pauliZ * pauliX := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliX, pauliZ, Matrix.mul_apply]

/-- Source contract for `QecReproduction.QubitMeasurementBackaction.projPlus_add_projMinus` with the stated hypotheses. -/
lemma projPlus_add_projMinus (P : QubitMat) :
    projPlus P + projMinus P = 1 := by
  ext i j
  simp [projPlus, projMinus]
  ring

/-- Source contract for `QecReproduction.QubitMeasurementBackaction.projPlus_sq_of_sq` with the stated hypotheses. -/
lemma projPlus_sq_of_sq (P : QubitMat) (hP : P * P = 1) :
    projPlus P * projPlus P = projPlus P := by
  ext i j
  simp [projPlus, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
    Matrix.mul_smul, hP]
  ring

/-- Source contract for `QecReproduction.QubitMeasurementBackaction.projMinus_sq_of_sq` with the stated hypotheses. -/
lemma projMinus_sq_of_sq (P : QubitMat) (hP : P * P = 1) :
    projMinus P * projMinus P = projMinus P := by
  ext i j
  simp [projMinus, Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, hP]
  ring

/-- Source contract for `QecReproduction.QubitMeasurementBackaction.projPlus_mul_projMinus_of_sq` with the stated hypotheses. -/
lemma projPlus_mul_projMinus_of_sq (P : QubitMat) (hP : P * P = 1) :
    projPlus P * projMinus P = 0 := by
  ext i j
  simp [projPlus, projMinus, Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, hP]
  ring


/-- Source contract for `QecReproduction.QubitMeasurementBackaction.bornWeight_split_plus_minus_X` with the stated hypotheses. -/
lemma bornWeight_split_plus_minus_X (ψ : QubitVec) :
    bornWeight ψ (projPlus pauliX) + bornWeight ψ (projMinus pauliX) =
      qinner ψ ψ := by
  simp [bornWeight, qinner, projPlus, projMinus, pauliX, Matrix.mulVec,
    Matrix.one_apply, Matrix.vecHead, Matrix.vecTail, Fin.sum_univ_two]
  ring

/-- Source contract for `QecReproduction.QubitMeasurementBackaction.bornWeight_split_plus_minus_Z` with the stated hypotheses. -/
lemma bornWeight_split_plus_minus_Z (ψ : QubitVec) :
    bornWeight ψ (projPlus pauliZ) + bornWeight ψ (projMinus pauliZ) =
      qinner ψ ψ := by
  simp [bornWeight, qinner, projPlus, projMinus, pauliZ, Matrix.mulVec,
    Matrix.one_apply, Matrix.vecHead, Matrix.vecTail, Fin.sum_univ_two]
  ring

/-- Source contract for `QecReproduction.QubitMeasurementBackaction.repeat_x_plus` with the stated hypotheses. -/
lemma repeat_x_plus (ψ : QubitVec) :
    bornWeight ((projPlus pauliX).mulVec ψ) (projPlus pauliX) =
      bornWeight ψ (projPlus pauliX) := by
  simp [bornWeight, qinner, projPlus, pauliX, Matrix.mulVec,
    Matrix.one_apply, Matrix.vecHead, Matrix.vecTail, Fin.sum_univ_two]
  ring

/-- Source contract for `QecReproduction.QubitMeasurementBackaction.repeat_x_minus` with the stated hypotheses. -/
lemma repeat_x_minus (ψ : QubitVec) :
    bornWeight ((projMinus pauliX).mulVec ψ) (projMinus pauliX) =
      bornWeight ψ (projMinus pauliX) := by
  simp [bornWeight, qinner, projMinus, pauliX, Matrix.mulVec,
    Matrix.one_apply, Matrix.vecHead, Matrix.vecTail, Fin.sum_univ_two]
  ring

/-- Source contract for `QecReproduction.QubitMeasurementBackaction.repeat_z_plus` with the stated hypotheses. -/
lemma repeat_z_plus (ψ : QubitVec) :
    bornWeight ((projPlus pauliZ).mulVec ψ) (projPlus pauliZ) =
      bornWeight ψ (projPlus pauliZ) := by
  simp [bornWeight, qinner, projPlus, pauliZ, Matrix.mulVec,
    Matrix.one_apply, Matrix.vecHead, Matrix.vecTail, Fin.sum_univ_two]
  ring

/-- Source contract for `QecReproduction.QubitMeasurementBackaction.repeat_z_minus` with the stated hypotheses. -/
lemma repeat_z_minus (ψ : QubitVec) :
    bornWeight ((projMinus pauliZ).mulVec ψ) (projMinus pauliZ) =
      bornWeight ψ (projMinus pauliZ) := by
  simp [bornWeight, qinner, projMinus, pauliZ, Matrix.mulVec,
    Matrix.one_apply, Matrix.vecHead, Matrix.vecTail, Fin.sum_univ_two]
  ring

/-- Repetition of a projective measurement on the X or Z projectors. -/
theorem repeat_measurement_deterministic (ψ : QubitVec) :
    bornWeight ((projPlus pauliX).mulVec ψ) (projPlus pauliX) =
      bornWeight ψ (projPlus pauliX) ∧
    bornWeight ((projMinus pauliX).mulVec ψ) (projMinus pauliX) =
      bornWeight ψ (projMinus pauliX) ∧
    bornWeight ((projPlus pauliZ).mulVec ψ) (projPlus pauliZ) =
      bornWeight ψ (projPlus pauliZ) ∧
    bornWeight ((projMinus pauliZ).mulVec ψ) (projMinus pauliZ) =
      bornWeight ψ (projMinus pauliZ) := by
  exact ⟨repeat_x_plus ψ, repeat_x_minus ψ, repeat_z_plus ψ, repeat_z_minus ψ⟩

def psi0 : QubitVec := ![1, 0]

/-- The unnormalized X=+1 branch, i.e. `(1+X)|0>` = (1,1).  Note that
`pauliX.mulVec psi0` alone is (0,1), the Z=-1 state, so it is not the
superposition required for the complementary-observable test. -/
def psiX : QubitVec := (1 + pauliX).mulVec psi0

/-- Source contract for `QecReproduction.QubitMeasurementBackaction.z_measurement_plus` with the stated hypotheses. -/
lemma z_measurement_plus : bornWeight psi0 (projPlus pauliZ) = 1 := by
  simp [bornWeight, qinner, psi0, projPlus, pauliZ, Matrix.mulVec,
    Matrix.one_apply, Matrix.vecHead, Matrix.vecTail, Fin.sum_univ_two]
  norm_num

/-- Source contract for `QecReproduction.QubitMeasurementBackaction.z_measurement_minus` with the stated hypotheses. -/
lemma z_measurement_minus : bornWeight psi0 (projMinus pauliZ) = 0 := by
  simp [bornWeight, qinner, psi0, projMinus, pauliZ, Matrix.mulVec,
    Matrix.one_apply, Matrix.vecHead, Matrix.vecTail, Fin.sum_univ_two]

/-- Source contract for `QecReproduction.QubitMeasurementBackaction.x_after_z_plus` with the stated hypotheses. -/
lemma x_after_z_plus : bornWeight psiX (projPlus pauliZ) = 1 := by
  simp [bornWeight, qinner, psiX, psi0, projPlus, pauliX, pauliZ, Matrix.mulVec,
    Matrix.one_apply, Matrix.vecHead, Matrix.vecTail, Fin.sum_univ_two]
  norm_num

/-- Source contract for `QecReproduction.QubitMeasurementBackaction.x_after_z_minus` with the stated hypotheses. -/
lemma x_after_z_minus : bornWeight psiX (projMinus pauliZ) = 1 := by
  simp [bornWeight, qinner, psiX, psi0, projMinus, pauliX, pauliZ, Matrix.mulVec,
    Matrix.one_apply, Matrix.vecHead, Matrix.vecTail, Fin.sum_univ_two]
  norm_num

/-- After preparing the Z=+1 state and applying the (unnormalized) X=+1
branch, the two Z weights are equal.  Since their total is 2, normalization
makes them 1/2 each. -/
theorem measurement_backaction_randomizes_complementary :
    bornWeight psi0 (projPlus pauliZ) = 1 ∧
    bornWeight psi0 (projMinus pauliZ) = 0 ∧
    bornWeight psiX (projPlus pauliZ) = 1 ∧
    bornWeight psiX (projMinus pauliZ) = 1 := by
  exact ⟨z_measurement_plus, z_measurement_minus, x_after_z_plus, x_after_z_minus⟩

/-- Source contract for `QecReproduction.QubitMeasurementBackaction.psiX_total_weight` with the stated hypotheses. -/
lemma psiX_total_weight :
    bornWeight psiX (projPlus pauliZ) + bornWeight psiX (projMinus pauliZ) = 2 := by
  simp [bornWeight, qinner, psiX, psi0, projPlus, projMinus, pauliX, pauliZ,
    Matrix.mulVec, Matrix.one_apply, Matrix.vecHead, Matrix.vecTail,
    Fin.sum_univ_two]
  norm_num


/-- Source contract for `QecReproduction.QubitMeasurementBackaction.normalized_x_after_z_plus` with the stated hypotheses. -/
lemma normalized_x_after_z_plus :
    bornWeight psiX (projPlus pauliZ) /
      (bornWeight psiX (projPlus pauliZ) +
        bornWeight psiX (projMinus pauliZ)) = 1 / 2 := by
  rw [x_after_z_plus, x_after_z_minus]
  norm_num

/-- Source contract for `QecReproduction.QubitMeasurementBackaction.normalized_x_after_z_minus` with the stated hypotheses. -/
lemma normalized_x_after_z_minus :
    bornWeight psiX (projMinus pauliZ) /
      (bornWeight psiX (projPlus pauliZ) +
        bornWeight psiX (projMinus pauliZ)) = 1 / 2 := by
  rw [x_after_z_plus, x_after_z_minus]
  norm_num

end QubitMeasurementBackaction

end QecReproduction
