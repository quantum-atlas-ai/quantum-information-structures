module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic

/-!
# Two-qubit Bell-state measurement backaction

Basis order is `00, 01, 10, 11`.  The unnormalized Bell state used here is
`bell = |00> + |11>`; its squared norm is 2.  This file treats a real-amplitude,
noise-free, two-qubit toy model only.

It records the stabilizer checks `ZZ` and `XX`, their deterministic Born
weights on `bell`, the single-qubit `Z1` measurement weights, and the
post-measurement correlation with `Z2`.  It is not a general multi-qubit
formalization, quantum threshold theorem, or noisy decoder.

The standard projection `(1+P)/2` applied to the unnormalized Bell state gives
the poststate `|00>` after the `Z1=+1` branch; its `Z2=+1` Born weight is 1
(not 2).  The task's `2` is the same certainty after scaling the poststate to
squared norm 2; we keep the standard projection convention and report 1/0.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

namespace QecReproduction

namespace TwoQubitBellBackaction

abbrev TwoQubitVec := Fin 4 → ℝ
abbrev TwoQubitMat := Matrix (Fin 4) (Fin 4) ℝ

/-- Unnormalized Bell state `|00> + |11>`. -/
def bell : TwoQubitVec := ![1, 0, 0, 1]

/-- `Z` on the first qubit. -/
def Z1 : TwoQubitMat := !![1,0,0,0; 0,1,0,0; 0,0,-1,0; 0,0,0,-1]

/-- `Z` on the second qubit. -/
def Z2 : TwoQubitMat := !![1,0,0,0; 0,-1,0,0; 0,0,1,0; 0,0,0,-1]

/-- `X` on the first qubit. -/
def X1 : TwoQubitMat := !![0,0,1,0; 0,0,0,1; 1,0,0,0; 0,1,0,0]

/-- `X` on the second qubit. -/
def X2 : TwoQubitMat := !![0,1,0,0; 1,0,0,0; 0,0,0,1; 0,0,1,0]

def ZZ : TwoQubitMat := Z1 * Z2
def XX : TwoQubitMat := X1 * X2

noncomputable def projPlus (A : TwoQubitMat) : TwoQubitMat :=
  (1 / 2 : ℝ) • (1 + A)
noncomputable def projMinus (A : TwoQubitMat) : TwoQubitMat :=
  (1 / 2 : ℝ) • (1 - A)

/-- Real inner product on the four basis coefficients. -/
def qinner (ψ φ : TwoQubitVec) : ℝ :=
  ψ 0 * φ 0 + ψ 1 * φ 1 + ψ 2 * φ 2 + ψ 3 * φ 3

/-- Unnormalized Born weight `⟪ψ, M ψ⟫`. -/
def bornWeight (ψ : TwoQubitVec) (M : TwoQubitMat) : ℝ :=
  qinner ψ (M.mulVec ψ)

/-- Source contract for `QecReproduction.TwoQubitBellBackaction.ZZ_mulVec_bell` with the stated hypotheses. -/
lemma ZZ_mulVec_bell : ZZ.mulVec bell = bell := by
  ext i
  fin_cases i <;> simp [ZZ, Z1, Z2, bell, Matrix.mulVec,
    Matrix.vecHead, Matrix.vecTail, Fin.sum_univ_four]

/-- Source contract for `QecReproduction.TwoQubitBellBackaction.XX_mulVec_bell` with the stated hypotheses. -/
lemma XX_mulVec_bell : XX.mulVec bell = bell := by
  ext i
  fin_cases i <;> simp [XX, X1, X2, bell, Matrix.mulVec,
    Matrix.vecHead, Matrix.vecTail, Fin.sum_univ_four]

/-- Source contract for `QecReproduction.TwoQubitBellBackaction.ZZ_plus_mulVec_bell` with the stated hypotheses. -/
lemma ZZ_plus_mulVec_bell : (projPlus ZZ).mulVec bell = bell := by
  ext i
  fin_cases i <;> simp [projPlus, ZZ, Z1, Z2, bell, Matrix.mulVec,
    Matrix.one_apply, Matrix.vecHead, Matrix.vecTail, Fin.sum_univ_four] <;> norm_num

/-- Source contract for `QecReproduction.TwoQubitBellBackaction.ZZ_minus_mulVec_bell` with the stated hypotheses. -/
lemma ZZ_minus_mulVec_bell : (projMinus ZZ).mulVec bell = 0 := by
  ext i
  fin_cases i <;> simp [projMinus, ZZ, Z1, Z2, bell, Matrix.mulVec,
    Matrix.one_apply, Matrix.vecHead, Matrix.vecTail, Fin.sum_univ_four]

/-- Source contract for `QecReproduction.TwoQubitBellBackaction.ZZ_plus_weight` with the stated hypotheses. -/
lemma ZZ_plus_weight : bornWeight bell (projPlus ZZ) = 2 := by
  rw [bornWeight, ZZ_plus_mulVec_bell]
  simp [qinner, bell]
  norm_num

/-- Source contract for `QecReproduction.TwoQubitBellBackaction.ZZ_minus_weight` with the stated hypotheses. -/
lemma ZZ_minus_weight : bornWeight bell (projMinus ZZ) = 0 := by
  rw [bornWeight, ZZ_minus_mulVec_bell]
  simp [qinner]

/-- Source contract for `QecReproduction.TwoQubitBellBackaction.Z1_plus_mulVec_bell` with the stated hypotheses. -/
lemma Z1_plus_mulVec_bell : (projPlus Z1).mulVec bell = ![1,0,0,0] := by
  ext i
  fin_cases i <;> norm_num [projPlus, Z1, bell, Matrix.mulVec,
    Matrix.one_apply, Matrix.vecHead, Matrix.vecTail, Fin.sum_univ_four]

/-- Source contract for `QecReproduction.TwoQubitBellBackaction.Z1_minus_mulVec_bell` with the stated hypotheses. -/
lemma Z1_minus_mulVec_bell : (projMinus Z1).mulVec bell = ![0,0,0,1] := by
  ext i
  fin_cases i <;> norm_num [projMinus, Z1, bell, Matrix.mulVec,
    Matrix.one_apply, Matrix.vecHead, Matrix.vecTail, Fin.sum_univ_four]

/-- Source contract for `QecReproduction.TwoQubitBellBackaction.Z1_plus_weight` with the stated hypotheses. -/
lemma Z1_plus_weight : bornWeight bell (projPlus Z1) = 1 := by
  rw [bornWeight, Z1_plus_mulVec_bell]
  simp [qinner, bell]

/-- Source contract for `QecReproduction.TwoQubitBellBackaction.Z1_minus_weight` with the stated hypotheses. -/
lemma Z1_minus_weight : bornWeight bell (projMinus Z1) = 1 := by
  rw [bornWeight, Z1_minus_mulVec_bell]
  simp [qinner, bell]

/-- The unnormalized `Z1=+1` post-measurement state. -/
noncomputable def psi1 : TwoQubitVec := (projPlus Z1).mulVec bell

/-- Source contract for `QecReproduction.TwoQubitBellBackaction.psi1_eq` with the stated hypotheses. -/
lemma psi1_eq : psi1 = ![1,0,0,0] := by
  simpa [psi1] using Z1_plus_mulVec_bell

/-- Source contract for `QecReproduction.TwoQubitBellBackaction.Z2_plus_on_psi1` with the stated hypotheses. -/
lemma Z2_plus_on_psi1 : (projPlus Z2).mulVec psi1 = psi1 := by
  rw [psi1_eq]
  ext i
  fin_cases i <;> norm_num [projPlus, Z2, Matrix.mulVec,
    Matrix.one_apply, Matrix.vecHead, Matrix.vecTail, Fin.sum_univ_four]

/-- Source contract for `QecReproduction.TwoQubitBellBackaction.Z2_minus_on_psi1` with the stated hypotheses. -/
lemma Z2_minus_on_psi1 : (projMinus Z2).mulVec psi1 = 0 := by
  rw [psi1_eq]
  ext i
  fin_cases i <;> simp [projMinus, Z2, Matrix.mulVec,
    Matrix.one_apply, Matrix.vecHead, Matrix.vecTail, Fin.sum_univ_four]

/-- Source contract for `QecReproduction.TwoQubitBellBackaction.Z1_plus_on_psi1` with the stated hypotheses. -/
lemma Z1_plus_on_psi1 : (projPlus Z1).mulVec psi1 = psi1 := by
  rw [psi1_eq]
  ext i
  fin_cases i <;> norm_num [projPlus, Z1, Matrix.mulVec,
    Matrix.one_apply, Matrix.vecHead, Matrix.vecTail, Fin.sum_univ_four]

/-- Source contract for `QecReproduction.TwoQubitBellBackaction.Z1_minus_on_psi1` with the stated hypotheses. -/
lemma Z1_minus_on_psi1 : (projMinus Z1).mulVec psi1 = 0 := by
  rw [psi1_eq]
  ext i
  fin_cases i <;> simp [projMinus, Z1, Matrix.mulVec,
    Matrix.one_apply, Matrix.vecHead, Matrix.vecTail, Fin.sum_univ_four]

/-- Source contract for `QecReproduction.TwoQubitBellBackaction.repeat_Z1_plus` with the stated hypotheses. -/
lemma repeat_Z1_plus :
    bornWeight psi1 (projPlus Z1) = bornWeight bell (projPlus Z1) := by
  rw [Z1_plus_weight, bornWeight, Z1_plus_on_psi1]
  simp [qinner, psi1_eq]

/-- Source contract for `QecReproduction.TwoQubitBellBackaction.Z1_minus_after_plus` with the stated hypotheses. -/
lemma Z1_minus_after_plus :
    bornWeight psi1 (projMinus Z1) = 0 := by
  rw [bornWeight, Z1_minus_on_psi1]
  simp [qinner]

/-- Source contract for `QecReproduction.TwoQubitBellBackaction.Z2_plus_after_Z1_plus` with the stated hypotheses. -/
lemma Z2_plus_after_Z1_plus : bornWeight psi1 (projPlus Z2) = 1 := by
  rw [bornWeight, Z2_plus_on_psi1]
  simp [qinner, psi1_eq]

/-- Source contract for `QecReproduction.TwoQubitBellBackaction.Z2_minus_after_Z1_plus` with the stated hypotheses. -/
lemma Z2_minus_after_Z1_plus : bornWeight psi1 (projMinus Z2) = 0 := by
  rw [bornWeight, Z2_minus_on_psi1]
  simp [qinner]

/-- Bell-state summary: `ZZ` is deterministic with unnormalized weight 2/0;
`Z1` is random with weights 1/1; after the `Z1=+1` branch, `Z2` is determined
with weights 1/0 (standard projection convention). -/
theorem bell_measurement_correlation :
    bornWeight bell (projPlus ZZ) = 2 ∧
    bornWeight bell (projMinus ZZ) = 0 ∧
    bornWeight bell (projPlus Z1) = 1 ∧
    bornWeight bell (projMinus Z1) = 1 ∧
    bornWeight psi1 (projPlus Z1) = bornWeight bell (projPlus Z1) ∧
    bornWeight psi1 (projMinus Z1) = 0 ∧
    bornWeight psi1 (projPlus Z2) = 1 ∧
    bornWeight psi1 (projMinus Z2) = 0 := by
  exact ⟨ZZ_plus_weight, ZZ_minus_weight, Z1_plus_weight, Z1_minus_weight,
    repeat_Z1_plus, Z1_minus_after_plus, Z2_plus_after_Z1_plus,
    Z2_minus_after_Z1_plus⟩


/-- Unnormalized single-qubit Hadamard. -/
def H2 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, -1]

/-- `H` on the first qubit (unnormalized). -/
def H1 : TwoQubitMat :=
  !![1,0,1,0; 0,1,0,1; 1,0,-1,0; 0,1,0,-1]

/-- `H` on the second qubit (unnormalized). -/
def H2q : TwoQubitMat :=
  !![1,1,0,0; 1,-1,0,0; 0,0,1,1; 0,0,1,-1]

/-- `H ⊗ H` (unnormalized). -/
def Htot : TwoQubitMat := H1 * H2q

/-- Source contract for `QecReproduction.TwoQubitBellBackaction.H2_sq` with the stated hypotheses. -/
lemma H2_sq : H2 * H2 = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [H2, Matrix.mul_apply, Matrix.one_apply] <;> norm_num

/-- Source contract for `QecReproduction.TwoQubitBellBackaction.H1_sq` with the stated hypotheses. -/
lemma H1_sq : H1 * H1 = (2 : ℝ) • (1 : TwoQubitMat) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [H1, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four, Matrix.vecHead, Matrix.vecTail] <;> norm_num

/-- Source contract for `QecReproduction.TwoQubitBellBackaction.H2q_sq` with the stated hypotheses. -/
lemma H2q_sq : H2q * H2q = (2 : ℝ) • (1 : TwoQubitMat) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [H2q, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four, Matrix.vecHead, Matrix.vecTail] <;> norm_num

/-- Source contract for `QecReproduction.TwoQubitBellBackaction.Htot_sq` with the stated hypotheses. -/
lemma Htot_sq : Htot * Htot = (4 : ℝ) • (1 : TwoQubitMat) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Htot, H1, H2q, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four, Matrix.vecHead, Matrix.vecTail] <;> norm_num

/-- Source contract for `QecReproduction.TwoQubitBellBackaction.Htot_mulVec_bell` with the stated hypotheses. -/
lemma Htot_mulVec_bell : Htot.mulVec bell = (2 : ℝ) • bell := by
  ext i
  fin_cases i <;> simp [Htot, H1, H2q, bell, Matrix.mulVec,
    Matrix.vecHead, Matrix.vecTail, Fin.sum_univ_four] <;> norm_num

/-- Source contract for `QecReproduction.TwoQubitBellBackaction.H1_Z1_H1` with the stated hypotheses. -/
lemma H1_Z1_H1 : H1 * Z1 * H1 = (2 : ℝ) • X1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [H1, Z1, X1, Matrix.mul_apply, Fin.sum_univ_four, Matrix.vecHead, Matrix.vecTail] <;> norm_num

/-- Source contract for `QecReproduction.TwoQubitBellBackaction.H1_Z2_H1` with the stated hypotheses. -/
lemma H1_Z2_H1 : H1 * Z2 * H1 = (2 : ℝ) • Z2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [H1, Z2, Matrix.mul_apply, Fin.sum_univ_four, Matrix.vecHead, Matrix.vecTail] <;> norm_num

/-- Source contract for `QecReproduction.TwoQubitBellBackaction.H2q_Z2_H2q` with the stated hypotheses. -/
lemma H2q_Z2_H2q : H2q * Z2 * H2q = (2 : ℝ) • X2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [H2q, Z2, X2, Matrix.mul_apply, Fin.sum_univ_four, Matrix.vecHead, Matrix.vecTail] <;> norm_num

/-- Source contract for `QecReproduction.TwoQubitBellBackaction.H2q_Z1_H2q` with the stated hypotheses. -/
lemma H2q_Z1_H2q : H2q * Z1 * H2q = (2 : ℝ) • Z1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [H2q, Z1, Matrix.mul_apply, Fin.sum_univ_four, Matrix.vecHead, Matrix.vecTail] <;> norm_num

/-- Source contract for `QecReproduction.TwoQubitBellBackaction.Htot_ZZ_Htot` with the stated hypotheses. -/
lemma Htot_ZZ_Htot : Htot * ZZ * Htot = (4 : ℝ) • XX := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Htot, H1, H2q, ZZ, XX, Z1, Z2, X1, X2,
    Matrix.mul_apply, Fin.sum_univ_four, Matrix.vecHead, Matrix.vecTail] <;> norm_num

/-- Source contract for `QecReproduction.TwoQubitBellBackaction.Htot_XX_Htot` with the stated hypotheses. -/
lemma Htot_XX_Htot : Htot * XX * Htot = (4 : ℝ) • ZZ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Htot, H1, H2q, ZZ, XX, Z1, Z2, X1, X2,
    Matrix.mul_apply, Fin.sum_univ_four, Matrix.vecHead, Matrix.vecTail] <;> norm_num

/-- Toy dynamic-stabilizer consistency: the Bell state is ZZ-stable, H⊗H
multiplies it by 2, and conjugating ZZ by H⊗H gives 4·XX; XX is also stable. -/
theorem bell_clifford_stabilizer_consistency :
    ZZ.mulVec bell = bell ∧
    XX.mulVec bell = bell ∧
    Htot.mulVec bell = (2 : ℝ) • bell ∧
    Htot * ZZ * Htot = (4 : ℝ) • XX := by
  exact ⟨ZZ_mulVec_bell, XX_mulVec_bell, Htot_mulVec_bell, Htot_ZZ_Htot⟩


/-- Source contract for `QecReproduction.TwoQubitBellBackaction.ZZ_XX_comm` with the stated hypotheses. -/
lemma ZZ_XX_comm : ZZ * XX = XX * ZZ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ZZ, XX, Z1, Z2, X1, X2,
    Matrix.mul_apply, Fin.sum_univ_four]


/-- Source contract for `QecReproduction.TwoQubitBellBackaction.projPlus_mul_projPlus_comm` with the stated hypotheses. -/
lemma projPlus_mul_projPlus_comm (P Q : TwoQubitMat) (h : P * Q = Q * P) :
    projPlus P * projPlus Q = projPlus Q * projPlus P := by
  ext i j
  simp [projPlus, Matrix.mul_add, Matrix.add_mul, h]
  ring

/-- Source contract for `QecReproduction.TwoQubitBellBackaction.projPlus_mul_projMinus_comm` with the stated hypotheses. -/
lemma projPlus_mul_projMinus_comm (P Q : TwoQubitMat) (h : P * Q = Q * P) :
    projPlus P * projMinus Q = projMinus Q * projPlus P := by
  ext i j
  simp [projPlus, projMinus, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub,
    Matrix.sub_mul, h]
  ring

/-- Source contract for `QecReproduction.TwoQubitBellBackaction.projMinus_mul_projPlus_comm` with the stated hypotheses. -/
lemma projMinus_mul_projPlus_comm (P Q : TwoQubitMat) (h : P * Q = Q * P) :
    projMinus P * projPlus Q = projPlus Q * projMinus P := by
  ext i j
  simp [projPlus, projMinus, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub,
    Matrix.sub_mul, h]
  ring

/-- Source contract for `QecReproduction.TwoQubitBellBackaction.projMinus_mul_projMinus_comm` with the stated hypotheses. -/
lemma projMinus_mul_projMinus_comm (P Q : TwoQubitMat) (h : P * Q = Q * P) :
    projMinus P * projMinus Q = projMinus Q * projMinus P := by
  ext i j
  simp [projMinus, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub,
    Matrix.sub_mul, h]
  ring

/-- Source contract for `QecReproduction.TwoQubitBellBackaction.XX_plus_mulVec_bell` with the stated hypotheses. -/
lemma XX_plus_mulVec_bell : (projPlus XX).mulVec bell = bell := by
  ext i
  fin_cases i <;> simp [projPlus, XX, X1, X2, bell, Matrix.mulVec,
    Matrix.one_apply, Matrix.vecHead, Matrix.vecTail, Fin.sum_univ_four] <;> norm_num

/-- Source contract for `QecReproduction.TwoQubitBellBackaction.XX_minus_mulVec_bell` with the stated hypotheses. -/
lemma XX_minus_mulVec_bell : (projMinus XX).mulVec bell = 0 := by
  ext i
  fin_cases i <;> simp [projMinus, XX, X1, X2, bell, Matrix.mulVec,
    Matrix.one_apply, Matrix.vecHead, Matrix.vecTail, Fin.sum_univ_four]


/-- Total unnormalized weight of a post-measurement state. -/
def stateWeight (ψ : TwoQubitVec) : ℝ := qinner ψ ψ

/-- Source contract for `QecReproduction.TwoQubitBellBackaction.stateWeight_bell` with the stated hypotheses. -/
lemma stateWeight_bell : stateWeight bell = 2 := by
  simp [stateWeight, qinner, bell]
  norm_num

/-- Source contract for `QecReproduction.TwoQubitBellBackaction.stateWeight_zero` with the stated hypotheses. -/
lemma stateWeight_zero : stateWeight (0 : TwoQubitVec) = 0 := by
  simp [stateWeight, qinner]

/-- Source contract for `QecReproduction.TwoQubitBellBackaction.projection_poststates_match` with the stated hypotheses. -/
lemma projection_poststates_match :
    (projPlus ZZ).mulVec bell = bell ∧
    (projPlus XX).mulVec bell = bell := by
  exact ⟨ZZ_plus_mulVec_bell, XX_plus_mulVec_bell⟩

/-- Order independence for the four `ZZ`/`XX` branch combinations. -/
theorem measurement_order_independent :
    stateWeight ((projPlus XX).mulVec ((projPlus ZZ).mulVec bell)) =
      stateWeight ((projPlus ZZ).mulVec ((projPlus XX).mulVec bell)) ∧
    stateWeight ((projPlus XX).mulVec ((projMinus ZZ).mulVec bell)) =
      stateWeight ((projMinus ZZ).mulVec ((projPlus XX).mulVec bell)) ∧
    stateWeight ((projMinus XX).mulVec ((projPlus ZZ).mulVec bell)) =
      stateWeight ((projPlus ZZ).mulVec ((projMinus XX).mulVec bell)) ∧
    stateWeight ((projMinus XX).mulVec ((projMinus ZZ).mulVec bell)) =
      stateWeight ((projMinus ZZ).mulVec ((projMinus XX).mulVec bell)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [ZZ_plus_mulVec_bell, XX_plus_mulVec_bell, stateWeight_bell]
  · simp [ZZ_minus_mulVec_bell, XX_plus_mulVec_bell, stateWeight_zero,
      Matrix.mulVec_zero]
  · simp [XX_minus_mulVec_bell, ZZ_plus_mulVec_bell, stateWeight_zero,
      Matrix.mulVec_zero]
  · simp [ZZ_minus_mulVec_bell, XX_minus_mulVec_bell, stateWeight_zero,
      Matrix.mulVec_zero]



/-- Specific commutativity of the four ZZ/XX projection pairs. -/
theorem ZZ_XX_projection_commutation :
    projPlus ZZ * projPlus XX = projPlus XX * projPlus ZZ ∧
    projPlus ZZ * projMinus XX = projMinus XX * projPlus ZZ ∧
    projMinus ZZ * projPlus XX = projPlus XX * projMinus ZZ ∧
    projMinus ZZ * projMinus XX = projMinus XX * projMinus ZZ := by
  exact ⟨projPlus_mul_projPlus_comm ZZ XX ZZ_XX_comm,
    projPlus_mul_projMinus_comm ZZ XX ZZ_XX_comm,
    projMinus_mul_projPlus_comm ZZ XX ZZ_XX_comm,
    projMinus_mul_projMinus_comm ZZ XX ZZ_XX_comm⟩


/-- The unnormalized `Z1=+1` post-measurement state (alias of `psi1`). -/
noncomputable def psiZ : TwoQubitVec := psi1

/-- Source contract for `QecReproduction.TwoQubitBellBackaction.psiZ_eq` with the stated hypotheses. -/
lemma psiZ_eq : psiZ = ![1,0,0,0] := by
  simpa [psiZ] using psi1_eq

/-- Source contract for `QecReproduction.TwoQubitBellBackaction.Z1_mulVec_psi1` with the stated hypotheses. -/
lemma Z1_mulVec_psi1 : Z1.mulVec psi1 = psi1 := by
  rw [psi1_eq]
  ext i
  fin_cases i <;> simp [Z1, Matrix.mulVec, Matrix.vecHead, Matrix.vecTail,
    Fin.sum_univ_four]

/-- Source contract for `QecReproduction.TwoQubitBellBackaction.Z2_mulVec_psi1` with the stated hypotheses. -/
lemma Z2_mulVec_psi1 : Z2.mulVec psi1 = psi1 := by
  rw [psi1_eq]
  ext i
  fin_cases i <;> simp [Z2, Matrix.mulVec, Matrix.vecHead, Matrix.vecTail,
    Fin.sum_univ_four]

/-- Source contract for `QecReproduction.TwoQubitBellBackaction.ZZ_mulVec_psi1` with the stated hypotheses. -/
lemma ZZ_mulVec_psi1 : ZZ.mulVec psi1 = psi1 := by
  rw [psi1_eq]
  ext i
  fin_cases i <;> simp [ZZ, Z1, Z2, Matrix.mulVec, Matrix.vecHead,
    Matrix.vecTail, Fin.sum_univ_four]

/-- Source contract for `QecReproduction.TwoQubitBellBackaction.XX_mulVec_psi1` with the stated hypotheses. -/
lemma XX_mulVec_psi1 : XX.mulVec psi1 = ![0,0,0,1] := by
  rw [psi1_eq]
  ext i
  fin_cases i <;> simp [XX, X1, X2, Matrix.mulVec, Matrix.vecHead,
    Matrix.vecTail, Fin.sum_univ_four]

/-- Source contract for `QecReproduction.TwoQubitBellBackaction.Z1_mulVec_psiZ` with the stated hypotheses. -/
lemma Z1_mulVec_psiZ : Z1.mulVec psiZ = psiZ := by
  simpa [psiZ] using Z1_mulVec_psi1

/-- Source contract for `QecReproduction.TwoQubitBellBackaction.Z2_mulVec_psiZ` with the stated hypotheses. -/
lemma Z2_mulVec_psiZ : Z2.mulVec psiZ = psiZ := by
  simpa [psiZ] using Z2_mulVec_psi1

/-- Source contract for `QecReproduction.TwoQubitBellBackaction.ZZ_mulVec_psiZ` with the stated hypotheses. -/
lemma ZZ_mulVec_psiZ : ZZ.mulVec psiZ = psiZ := by
  simpa [psiZ] using ZZ_mulVec_psi1

/-- Source contract for `QecReproduction.TwoQubitBellBackaction.XX_mulVec_psiZ` with the stated hypotheses. -/
lemma XX_mulVec_psiZ : XX.mulVec psiZ = ![0,0,0,1] := by
  simpa [psiZ] using XX_mulVec_psi1

/-- Source contract for `QecReproduction.TwoQubitBellBackaction.XX_mulVec_psiZ_ne` with the stated hypotheses. -/
lemma XX_mulVec_psiZ_ne : XX.mulVec psiZ ≠ psiZ := by
  rw [XX_mulVec_psiZ, psiZ_eq]
  intro h
  have h0 := congrFun h 0
  simp at h0

/-- Second dynamic-stabilizer toy instance, complementary to the GHZ `X1`
measurement.  Measuring `Z1` on the Bell state is random; in the `+1` branch
`Z1` and `Z2` enter the stabilizer, the commuting `ZZ` is retained, and the
anticommuting `XX` is removed (`XX * |00> = |11>`).  In the GHZ instance,
measuring `X1` retains the commuting `XXX`/`IZZ` and removes the
anticommuting `ZZI`.  This is a single-measurement, `+`-branch, two-qubit,
real-vector toy, not a general measurement or dynamic-stabilizer theorem. -/
theorem bell_dynamic_stabilizer_update :
    bornWeight bell (projPlus Z1) = 1 ∧
    bornWeight bell (projMinus Z1) = 1 ∧
    psiZ = ![1,0,0,0] ∧
    Z1.mulVec psiZ = psiZ ∧
    Z2.mulVec psiZ = psiZ ∧
    ZZ.mulVec psiZ = psiZ ∧
    XX.mulVec psiZ = ![0,0,0,1] ∧
    XX.mulVec psiZ ≠ psiZ := by
  exact ⟨Z1_plus_weight, Z1_minus_weight, psiZ_eq, Z1_mulVec_psiZ,
    Z2_mulVec_psiZ, ZZ_mulVec_psiZ, XX_mulVec_psiZ, XX_mulVec_psiZ_ne⟩

end TwoQubitBellBackaction

end QecReproduction
