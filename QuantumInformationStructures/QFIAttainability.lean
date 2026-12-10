module

public import QuantumInformationStructures.Foundations.Matrix.OneDimKernel
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

public section

/-!

# One-dimensional-kernel commuting completion in block form

This module records the algebraic core of the two-parameter, one-dimensional
original-kernel commuting-completion criterion, together with the rational
SLD and QFI equations of the first local certificate and the rational
Hadamard POVM/estimator bridge.  The POVM layer checks the algebraic
projection, probability, score, unbiasedness, and covariance identities; it
does not formalize matrix positive-semidefiniteness.  It also does not
formalize arbitrary finite auxiliary dilation or the general structural
criterion, and therefore does not claim the full open question.
-/

set_option autoImplicit false
set_option warningAsError true

open Matrix

namespace QuantumInformationStructures.QFIAttainability

/-- The rank-three base state in the first rational local certificate. -/
def round1Rho0 : Matrix (Fin 4) (Fin 4) ℚ :=
  !![(1 / 3 : ℚ), 0, 0, 0;
     0, 1 / 3, 0, 0;
     0, 0, 1 / 3, 0;
     0, 0, 0, 0]

/-- The first rational derivative in the first local certificate. -/
def round1Rho1 : Matrix (Fin 4) (Fin 4) ℚ :=
  !![(1 / 3 : ℚ), 0, 0, 1 / 6;
     0, -1 / 3, 0, 0;
     0, 0, 0, 0;
     1 / 6, 0, 0, 0]

/-- The second rational derivative in the first local certificate. -/
def round1Rho2 : Matrix (Fin 4) (Fin 4) ℚ :=
  !![0, 0, 0, 1 / 6;
     0, 1 / 3, 0, 0;
     0, 0, -1 / 3, 0;
     1 / 6, 0, 0, 0]

/-- The first commuting SLD representative. -/
def round1L1 : Matrix (Fin 4) (Fin 4) ℚ :=
  !![1, 0, 0, 1;
     0, -1, 0, 0;
     0, 0, 0, 0;
     1, 0, 0, 0]

/-- The second commuting SLD representative. -/
def round1L2 : Matrix (Fin 4) (Fin 4) ℚ :=
  !![0, 0, 0, 1;
     0, 1, 0, 0;
     0, 0, -1, 0;
     1, 0, 0, -1]

/-- The QFI entries of the first local certificate, using the SLD formula. -/
def round1QFIEntry (i j : Fin 2) : ℚ :=
  (1 / 2 : ℚ) * Matrix.trace
    (round1Rho0 * ((![round1L1, round1L2] i) * (![round1L1, round1L2] j)
      + (![round1L1, round1L2] j) * (![round1L1, round1L2] i)))

/-- The SLD equation for the first parameter. -/
theorem round1_sld1 :
    round1L1 * round1Rho0 + round1Rho0 * round1L1 = 2 • round1Rho1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [round1L1, round1Rho0, round1Rho1]
  all_goals field_simp
  all_goals ring

/-- The SLD equation for the second parameter. -/
theorem round1_sld2 :
    round1L2 * round1Rho0 + round1Rho0 * round1L2 = 2 • round1Rho2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [round1L2, round1Rho0, round1Rho2]
  all_goals field_simp
  all_goals ring

/-- The two selected SLD representatives commute. -/
theorem round1_sld_commute : round1L1 * round1L2 = round1L2 * round1L1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [round1L1, round1L2, Matrix.mul_apply, Fin.sum_univ_four]

/-- The first rational certificate has identity QFI. -/
theorem round1_qfi_eq_one :
    (Matrix.of round1QFIEntry : Matrix (Fin 2) (Fin 2) ℚ) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [round1QFIEntry, round1Rho0, round1L1, round1L2, Matrix.trace,
      Matrix.diag_apply, Fin.sum_univ_four]
  all_goals field_simp
  all_goals ring

/-- The first SLD in the rational Hadamard local certificate. -/
def round6L1 : Matrix (Fin 4) (Fin 4) ℚ :=
  !![0, 3 / 2, 0, -1 / 2;
     3 / 2, 0, -1 / 2, 0;
     0, -1 / 2, 0, 3 / 2;
     -1 / 2, 0, 3 / 2, 0]

/-- The second SLD in the rational Hadamard local certificate. -/
def round6L2 : Matrix (Fin 4) (Fin 4) ℚ :=
  !![0, 0, 1, 0;
     0, 0, 0, 1;
     1, 0, 0, 0;
     0, 1, 0, 0]

/-- The two Hadamard SLD representatives indexed by parameter. -/
def round6L : Fin 2 → Matrix (Fin 4) (Fin 4) ℚ :=
  ![round6L1, round6L2]

/-- The first rational derivative in the Hadamard local certificate. -/
def round6Rho1 : Matrix (Fin 4) (Fin 4) ℚ :=
  !![0, 1 / 2, 0, -1 / 12;
     1 / 2, 0, -1 / 6, 0;
     0, -1 / 6, 0, 1 / 4;
     -1 / 12, 0, 1 / 4, 0]

/-- The second rational derivative in the Hadamard local certificate. -/
def round6Rho2 : Matrix (Fin 4) (Fin 4) ℚ :=
  !![0, 0, 1 / 3, 0;
     0, 0, 0, 1 / 6;
     1 / 3, 0, 0, 0;
     0, 1 / 6, 0, 0]

/-- The Hadamard derivatives indexed by parameter. -/
def round6Rho : Fin 2 → Matrix (Fin 4) (Fin 4) ℚ :=
  ![round6Rho1, round6Rho2]

/-- The four rational rank-one POVM elements from the Hadamard columns. -/
def round6P : Fin 4 → Matrix (Fin 4) (Fin 4) ℚ :=
  ![!![1 / 4, 1 / 4, 1 / 4, 1 / 4;
          1 / 4, 1 / 4, 1 / 4, 1 / 4;
          1 / 4, 1 / 4, 1 / 4, 1 / 4;
          1 / 4, 1 / 4, 1 / 4, 1 / 4],
     !![1 / 4, -1 / 4, 1 / 4, -1 / 4;
          -1 / 4, 1 / 4, -1 / 4, 1 / 4;
          1 / 4, -1 / 4, 1 / 4, -1 / 4;
          -1 / 4, 1 / 4, -1 / 4, 1 / 4],
     !![1 / 4, 1 / 4, -1 / 4, -1 / 4;
          1 / 4, 1 / 4, -1 / 4, -1 / 4;
          -1 / 4, -1 / 4, 1 / 4, 1 / 4;
          -1 / 4, -1 / 4, 1 / 4, 1 / 4],
     !![1 / 4, -1 / 4, -1 / 4, 1 / 4;
          -1 / 4, 1 / 4, 1 / 4, -1 / 4;
          -1 / 4, 1 / 4, 1 / 4, -1 / 4;
          1 / 4, -1 / 4, -1 / 4, 1 / 4]]

/-- The classical score vector of each Hadamard outcome. -/
def round6Score : Fin 4 → Fin 2 → ℚ :=
  fun m i =>
    if i = 0 then
      if m = 0 then 1
      else if m = 1 then -1
      else if m = 2 then 2
      else -2
    else
      if m = 0 then 1
      else if m = 1 then 1
      else -1

/-- The locally unbiased estimate assigned to each Hadamard outcome. -/
def round6Estimate : Fin 4 → Fin 2 → ℚ :=
  fun m i =>
    if i = 0 then
      if m = 0 then 2 / 5
      else if m = 1 then -2 / 5
      else if m = 2 then 4 / 5
      else -4 / 5
    else
      if m = 0 then 1
      else if m = 1 then 1
      else -1

/-- The classical score computed from the actual probability derivatives:
`4 * Tr(rho_i * P_m)`, where `4` is the reciprocal probability. -/
def round6ActualScore (m : Fin 4) : Fin 2 → ℚ :=
  fun i => 4 * Matrix.trace (round6Rho i * round6P m)

/-- The rank-one outer product used for classical Fisher and covariance matrices. -/
def outer (a b : Fin 2 → ℚ) : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of fun i j => a i * b j

/-- The SLD-form QFI entry of the Hadamard local certificate. -/
def round6QFIEntry (i j : Fin 2) : ℚ :=
  (1 / 2 : ℚ) * Matrix.trace
    (round1Rho0 * (round6L i * round6L j + round6L j * round6L i))

/-- The SLD equation for the first Hadamard parameter. -/
theorem round6_sld1 :
    round6L1 * round1Rho0 + round1Rho0 * round6L1 = 2 • round6Rho1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [round6L1, round1Rho0, round6Rho1]
  all_goals field_simp
  all_goals ring

/-- The SLD equation for the second Hadamard parameter. -/
theorem round6_sld2 :
    round6L2 * round1Rho0 + round1Rho0 * round6L2 = 2 • round6Rho2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [round6L2, round1Rho0, round6Rho2]
  all_goals field_simp
  all_goals ring

/-- The Hadamard SLD representatives commute. -/
theorem round6_sld_commute : round6L1 * round6L2 = round6L2 * round6L1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [round6L1, round6L2, Matrix.mul_apply, Fin.sum_univ_four]

/-- The Hadamard local certificate has the displayed diagonal QFI. -/
theorem round6_qfi :
    (Matrix.of round6QFIEntry : Matrix (Fin 2) (Fin 2) ℚ)
      = !![5 / 2, 0; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [round6QFIEntry, round6L, round1Rho0, round6L1, round6L2,
      Matrix.trace, Matrix.diag_apply, Fin.sum_univ_four]
  all_goals field_simp
  all_goals ring

/-- Every Hadamard POVM element is idempotent. -/
theorem round6_projectors_idempotent (m : Fin 4) :
    round6P m * round6P m = round6P m := by
  fin_cases m
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [round6P, Matrix.mul_apply, Fin.sum_univ_four]
    all_goals field_simp
    all_goals ring

/-- The four Hadamard projectors form a POVM. -/
theorem round6_povm_sum : ∑ m, round6P m = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [round6P, Fin.sum_univ_four]
  all_goals norm_num

/-- Every Hadamard outcome has probability one quarter. -/
theorem round6_probability (m : Fin 4) :
    Matrix.trace (round1Rho0 * round6P m) = 1 / 4 := by
  fin_cases m
  all_goals
    simp [round1Rho0, round6P, Matrix.trace, Matrix.diag_apply,
      Fin.sum_univ_four]
  all_goals norm_num

/-- The score computed from actual probability derivatives agrees with the
eigenvalue score table. -/
theorem round6_actual_score_eq (m : Fin 4) :
    round6ActualScore m = round6Score m := by
  funext i
  fin_cases m <;> fin_cases i <;>
    simp [round6ActualScore, round6Rho, round6Rho1, round6Rho2, round6P,
      round6Score, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_four]
  all_goals norm_num

/-- The measured score is exactly the probability derivative divided by the
positive outcome probability. -/
theorem round6_probability_derivative (i : Fin 2) (m : Fin 4) :
    Matrix.trace (round6Rho i * round6P m)
      = (1 / 4 : ℚ) * round6ActualScore m i := by
  rw [round6_actual_score_eq m]
  fin_cases i <;> fin_cases m <;>
    simp [round6Score, round6Rho, round6Rho1, round6Rho2, round6P,
      Matrix.trace, Matrix.diag_apply, Fin.sum_univ_four]
  all_goals norm_num

/-- The Hadamard estimator has mean zero. -/
theorem round6_estimator_mean :
    ∑ m, (1 / 4 : ℚ) • round6Estimate m = 0 := by
  funext i
  fin_cases i <;>
    simp [round6Estimate, Fin.sum_univ_four]
  all_goals norm_num

/-- The Hadamard estimator is locally unbiased. -/
theorem round6_estimator_local_unbiased :
    ∑ m, (1 / 4 : ℚ) • outer (round6Score m) (round6Estimate m) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [outer, round6Score, round6Estimate, Fin.sum_univ_four,
      Pi.smul_apply, smul_eq_mul]
  all_goals norm_num [Matrix.one_apply]

/-- Local unbiasedness is verified using the score computed from the actual
probability derivatives, not merely a hand-entered table. -/
theorem round6_estimator_local_unbiased_measured :
    ∑ m, (1 / 4 : ℚ) • outer (round6ActualScore m) (round6Estimate m) = 1 := by
  simp only [round6_actual_score_eq]
  exact round6_estimator_local_unbiased

/-- The Hadamard estimator attains the inverse QFI covariance. -/
theorem round6_estimator_covariance :
    ∑ m, (1 / 4 : ℚ) • outer (round6Estimate m) (round6Estimate m)
      = !![2 / 5, 0; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [outer, round6Estimate, Fin.sum_univ_four]
  all_goals field_simp
  all_goals ring

export QuantumInformationStructures.Foundations.Matrix.OneDimKernel
  (k1Scalar k1Block k1Vec_mul_scalar k1Scalar_mul_vec k1Block_commute_iff)

end QuantumInformationStructures.QFIAttainability
