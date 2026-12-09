module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic

/-!
# 3-qubit bit-flip code: finite end-to-end correction toy

Basis order is `000,001,010,011,100,101,110,111`.  The logical codewords are
`|000>` and `|111>`.  The file defines the three single-qubit Pauli `Z` and `X`
matrices, the two syndrome checks `S1 = Z1 Z2` and `S2 = Z2 Z3`, the three
single-qubit error states, their syndrome combinations and Born weights, and
the exact recovery by applying the same `X_i` again.

This is a finite real-amplitude, noise-free toy.  It is not a general quantum
code, measurement theory, decoder, fault-tolerance theorem or quantum
threshold theorem.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

namespace QecReproduction

namespace ThreeQubitCodeCorrection

abbrev CodeVec := Fin 8 → ℝ
abbrev CodeMat := Matrix (Fin 8) (Fin 8) ℝ

/-- Logical zero: `|000>`. -/
def enc0 : CodeVec := ![1, 0, 0, 0, 0, 0, 0, 0]

/-- Logical one: `|111>`. -/
def enc1 : CodeVec := ![0, 0, 0, 0, 0, 0, 0, 1]

/-- Pauli `Z` on the first qubit. -/
def Z1 : CodeMat := Matrix.diagonal ![1, 1, 1, 1, -1, -1, -1, -1]

/-- Pauli `Z` on the second qubit. -/
def Z2 : CodeMat := Matrix.diagonal ![1, 1, -1, -1, 1, 1, -1, -1]

/-- Pauli `Z` on the third qubit. -/
def Z3 : CodeMat := Matrix.diagonal ![1, -1, 1, -1, 1, -1, 1, -1]

/-- Pauli `X` on the first qubit. -/
def X1 : CodeMat :=
  !![0,0,0,0,1,0,0,0;
     0,0,0,0,0,1,0,0;
     0,0,0,0,0,0,1,0;
     0,0,0,0,0,0,0,1;
     1,0,0,0,0,0,0,0;
     0,1,0,0,0,0,0,0;
     0,0,1,0,0,0,0,0;
     0,0,0,1,0,0,0,0]

/-- Pauli `X` on the second qubit. -/
def X2 : CodeMat :=
  !![0,0,1,0,0,0,0,0;
     0,0,0,1,0,0,0,0;
     1,0,0,0,0,0,0,0;
     0,1,0,0,0,0,0,0;
     0,0,0,0,0,0,1,0;
     0,0,0,0,0,0,0,1;
     0,0,0,0,1,0,0,0;
     0,0,0,0,0,1,0,0]

/-- Pauli `X` on the third qubit. -/
def X3 : CodeMat :=
  !![0,1,0,0,0,0,0,0;
     1,0,0,0,0,0,0,0;
     0,0,0,1,0,0,0,0;
     0,0,1,0,0,0,0,0;
     0,0,0,0,0,1,0,0;
     0,0,0,0,1,0,0,0;
     0,0,0,0,0,0,0,1;
     0,0,0,0,0,0,1,0]

/-- Syndrome check `Z1 Z2`. -/
def S1 : CodeMat := Z1 * Z2

/-- Syndrome check `Z2 Z3`. -/
def S2 : CodeMat := Z2 * Z3

/-- The state after an `X1` error on `|000>`, i.e. `|100>`. -/
def err1 : CodeVec := ![0, 0, 0, 0, 1, 0, 0, 0]

/-- The state after an `X2` error on `|000>`, i.e. `|010>`. -/
def err2 : CodeVec := ![0, 0, 1, 0, 0, 0, 0, 0]

/-- The state after an `X3` error on `|000>`, i.e. `|001>`. -/
def err3 : CodeVec := ![0, 1, 0, 0, 0, 0, 0, 0]

noncomputable def projPlus (A : CodeMat) : CodeMat :=
  (1 / 2 : ℝ) • (1 + A)

noncomputable def projMinus (A : CodeMat) : CodeMat :=
  (1 / 2 : ℝ) • (1 - A)

/-- Real inner product on the eight basis coefficients. -/
def qinner (ψ φ : CodeVec) : ℝ :=
  ψ 0 * φ 0 + ψ 1 * φ 1 + ψ 2 * φ 2 + ψ 3 * φ 3 +
  ψ 4 * φ 4 + ψ 5 * φ 5 + ψ 6 * φ 6 + ψ 7 * φ 7

/-- Unnormalized Born weight `⟪ψ, M ψ⟫`. -/
def bornWeight (ψ : CodeVec) (M : CodeMat) : ℝ :=
  qinner ψ (M.mulVec ψ)

/-- The two syndrome signs, computed from the `±1` Born weights. -/
noncomputable def syndrome (ψ : CodeVec) : ℝ × ℝ :=
  (bornWeight ψ (projPlus S1) - bornWeight ψ (projMinus S1),
   bornWeight ψ (projPlus S2) - bornWeight ψ (projMinus S2))

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.X1_mulVec_enc0` with the stated hypotheses. -/
lemma X1_mulVec_enc0 : X1.mulVec enc0 = err1 := by
  ext i
  fin_cases i <;> simp [X1, enc0, err1, Matrix.mulVec, Fin.sum_univ_eight]

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.X2_mulVec_enc0` with the stated hypotheses. -/
lemma X2_mulVec_enc0 : X2.mulVec enc0 = err2 := by
  ext i
  fin_cases i <;> simp [X2, enc0, err2, Matrix.mulVec, Fin.sum_univ_eight]

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.X3_mulVec_enc0` with the stated hypotheses. -/
lemma X3_mulVec_enc0 : X3.mulVec enc0 = err3 := by
  ext i
  fin_cases i <;> simp [X3, enc0, err3, Matrix.mulVec, Fin.sum_univ_eight]

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.S1_eq_diag` with the stated hypotheses. -/
lemma S1_eq_diag : S1 = Matrix.diagonal ![1, 1, -1, -1, -1, -1, 1, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [S1, Z1, Z2, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_eight]

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.S2_eq_diag` with the stated hypotheses. -/
lemma S2_eq_diag : S2 = Matrix.diagonal ![1, -1, -1, 1, 1, -1, -1, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [S2, Z2, Z3, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_eight]

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.S1_mulVec_enc0` with the stated hypotheses. -/
lemma S1_mulVec_enc0 : S1.mulVec enc0 = enc0 := by
  ext i
  fin_cases i <;>
    simp [S1_eq_diag, enc0, Matrix.mulVec, Matrix.diagonal_apply, Fin.sum_univ_eight,
      Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.S1_mulVec_enc1` with the stated hypotheses. -/
lemma S1_mulVec_enc1 : S1.mulVec enc1 = enc1 := by
  ext i
  fin_cases i <;>
    simp [S1_eq_diag, enc1, Matrix.mulVec, Matrix.diagonal_apply, Fin.sum_univ_eight,
      Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.S2_mulVec_enc0` with the stated hypotheses. -/
lemma S2_mulVec_enc0 : S2.mulVec enc0 = enc0 := by
  ext i
  fin_cases i <;>
    simp [S2_eq_diag, enc0, Matrix.mulVec, Matrix.diagonal_apply, Fin.sum_univ_eight,
      Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.S2_mulVec_enc1` with the stated hypotheses. -/
lemma S2_mulVec_enc1 : S2.mulVec enc1 = enc1 := by
  ext i
  fin_cases i <;>
    simp [S2_eq_diag, enc1, Matrix.mulVec, Matrix.diagonal_apply, Fin.sum_univ_eight,
      Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.S1_mulVec_logical` with the stated hypotheses. -/
lemma S1_mulVec_logical (a b : ℝ) :
    S1.mulVec (a • enc0 + b • enc1) = a • enc0 + b • enc1 := by
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    S1_mulVec_enc0, S1_mulVec_enc1]

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.S2_mulVec_logical` with the stated hypotheses. -/
lemma S2_mulVec_logical (a b : ℝ) :
    S2.mulVec (a • enc0 + b • enc1) = a • enc0 + b • enc1 := by
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    S2_mulVec_enc0, S2_mulVec_enc1]

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.X1_sq` with the stated hypotheses. -/
lemma X1_sq : X1 * X1 = (1 : CodeMat) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [X1, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_eight]

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.X2_sq` with the stated hypotheses. -/
lemma X2_sq : X2 * X2 = (1 : CodeMat) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [X2, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_eight]

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.X3_sq` with the stated hypotheses. -/
lemma X3_sq : X3 * X3 = (1 : CodeMat) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [X3, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_eight]

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.X1_mulVec_involutive` with the stated hypotheses. -/
lemma X1_mulVec_involutive (ψ : CodeVec) :
    X1.mulVec (X1.mulVec ψ) = ψ := by
  rw [Matrix.mulVec_mulVec, X1_sq, Matrix.one_mulVec]

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.X2_mulVec_involutive` with the stated hypotheses. -/
lemma X2_mulVec_involutive (ψ : CodeVec) :
    X2.mulVec (X2.mulVec ψ) = ψ := by
  rw [Matrix.mulVec_mulVec, X2_sq, Matrix.one_mulVec]

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.X3_mulVec_involutive` with the stated hypotheses. -/
lemma X3_mulVec_involutive (ψ : CodeVec) :
    X3.mulVec (X3.mulVec ψ) = ψ := by
  rw [Matrix.mulVec_mulVec, X3_sq, Matrix.one_mulVec]

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.qinner_err1` with the stated hypotheses. -/
lemma qinner_err1 : qinner err1 err1 = 1 := by
  simp [qinner, err1]

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.qinner_err2` with the stated hypotheses. -/
lemma qinner_err2 : qinner err2 err2 = 1 := by
  simp [qinner, err2]

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.qinner_err3` with the stated hypotheses. -/
lemma qinner_err3 : qinner err3 err3 = 1 := by
  simp [qinner, err3]

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.S1_mulVec_err1` with the stated hypotheses. -/
lemma S1_mulVec_err1 : S1.mulVec err1 = -err1 := by
  ext i
  fin_cases i <;>
    simp [S1_eq_diag, err1, Matrix.mulVec, Matrix.diagonal_apply,
      Fin.sum_univ_eight, Matrix.vecHead, Matrix.vecTail,
      Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.S1_mulVec_err2` with the stated hypotheses. -/
lemma S1_mulVec_err2 : S1.mulVec err2 = -err2 := by
  ext i
  fin_cases i <;>
    simp [S1_eq_diag, err2, Matrix.mulVec, Matrix.diagonal_apply,
      Fin.sum_univ_eight, Matrix.vecHead, Matrix.vecTail,
      Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.S1_mulVec_err3` with the stated hypotheses. -/
lemma S1_mulVec_err3 : S1.mulVec err3 = err3 := by
  ext i
  fin_cases i <;>
    simp [S1_eq_diag, err3, Matrix.mulVec, Matrix.diagonal_apply,
      Fin.sum_univ_eight, Matrix.vecHead, Matrix.vecTail,
      Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.S2_mulVec_err1` with the stated hypotheses. -/
lemma S2_mulVec_err1 : S2.mulVec err1 = err1 := by
  ext i
  fin_cases i <;>
    simp [S2_eq_diag, err1, Matrix.mulVec, Matrix.diagonal_apply,
      Fin.sum_univ_eight, Matrix.vecHead, Matrix.vecTail,
      Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.S2_mulVec_err2` with the stated hypotheses. -/
lemma S2_mulVec_err2 : S2.mulVec err2 = -err2 := by
  ext i
  fin_cases i <;>
    simp [S2_eq_diag, err2, Matrix.mulVec, Matrix.diagonal_apply,
      Fin.sum_univ_eight, Matrix.vecHead, Matrix.vecTail,
      Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.S2_mulVec_err3` with the stated hypotheses. -/
lemma S2_mulVec_err3 : S2.mulVec err3 = -err3 := by
  ext i
  fin_cases i <;>
    simp [S2_eq_diag, err3, Matrix.mulVec, Matrix.diagonal_apply,
      Fin.sum_univ_eight, Matrix.vecHead, Matrix.vecTail,
      Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.projPlus_mulVec_of_self` with the stated hypotheses. -/
lemma projPlus_mulVec_of_self (A : CodeMat) (ψ : CodeVec)
    (h : A.mulVec ψ = ψ) : (projPlus A).mulVec ψ = ψ := by
  simp [projPlus, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, h]
  rw [← add_smul]
  norm_num

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.projPlus_mulVec_of_neg` with the stated hypotheses. -/
lemma projPlus_mulVec_of_neg (A : CodeMat) (ψ : CodeVec)
    (h : A.mulVec ψ = -ψ) : (projPlus A).mulVec ψ = 0 := by
  simp [projPlus, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, h]

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.projMinus_mulVec_of_self` with the stated hypotheses. -/
lemma projMinus_mulVec_of_self (A : CodeMat) (ψ : CodeVec)
    (h : A.mulVec ψ = ψ) : (projMinus A).mulVec ψ = 0 := by
  simp [projMinus, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, h]

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.projMinus_mulVec_of_neg` with the stated hypotheses. -/
lemma projMinus_mulVec_of_neg (A : CodeMat) (ψ : CodeVec)
    (h : A.mulVec ψ = -ψ) : (projMinus A).mulVec ψ = ψ := by
  simp [projMinus, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, h]
  rw [← add_smul]
  norm_num

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.bornWeight_projPlus_of_self` with the stated hypotheses. -/
lemma bornWeight_projPlus_of_self (A : CodeMat) (ψ : CodeVec)
    (h : A.mulVec ψ = ψ) :
    bornWeight ψ (projPlus A) = qinner ψ ψ := by
  rw [bornWeight, projPlus_mulVec_of_self A ψ h]

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.bornWeight_projPlus_of_neg` with the stated hypotheses. -/
lemma bornWeight_projPlus_of_neg (A : CodeMat) (ψ : CodeVec)
    (h : A.mulVec ψ = -ψ) :
    bornWeight ψ (projPlus A) = 0 := by
  rw [bornWeight, projPlus_mulVec_of_neg A ψ h]
  simp [qinner]

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.bornWeight_projMinus_of_self` with the stated hypotheses. -/
lemma bornWeight_projMinus_of_self (A : CodeMat) (ψ : CodeVec)
    (h : A.mulVec ψ = ψ) :
    bornWeight ψ (projMinus A) = 0 := by
  rw [bornWeight, projMinus_mulVec_of_self A ψ h]
  simp [qinner]

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.bornWeight_projMinus_of_neg` with the stated hypotheses. -/
lemma bornWeight_projMinus_of_neg (A : CodeMat) (ψ : CodeVec)
    (h : A.mulVec ψ = -ψ) :
    bornWeight ψ (projMinus A) = qinner ψ ψ := by
  rw [bornWeight, projMinus_mulVec_of_neg A ψ h]

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.syndrome_err1` with the stated hypotheses. -/
lemma syndrome_err1 : syndrome err1 = (-1, 1) := by
  unfold syndrome
  rw [bornWeight_projPlus_of_neg S1 err1 S1_mulVec_err1,
    bornWeight_projMinus_of_neg S1 err1 S1_mulVec_err1,
    bornWeight_projPlus_of_self S2 err1 S2_mulVec_err1,
    bornWeight_projMinus_of_self S2 err1 S2_mulVec_err1,
    qinner_err1]
  norm_num

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.syndrome_err2` with the stated hypotheses. -/
lemma syndrome_err2 : syndrome err2 = (-1, -1) := by
  unfold syndrome
  rw [bornWeight_projPlus_of_neg S1 err2 S1_mulVec_err2,
    bornWeight_projMinus_of_neg S1 err2 S1_mulVec_err2,
    bornWeight_projPlus_of_neg S2 err2 S2_mulVec_err2,
    bornWeight_projMinus_of_neg S2 err2 S2_mulVec_err2,
    qinner_err2]
  norm_num

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.syndrome_err3` with the stated hypotheses. -/
lemma syndrome_err3 : syndrome err3 = (1, -1) := by
  unfold syndrome
  rw [bornWeight_projPlus_of_self S1 err3 S1_mulVec_err3,
    bornWeight_projMinus_of_self S1 err3 S1_mulVec_err3,
    bornWeight_projPlus_of_neg S2 err3 S2_mulVec_err3,
    bornWeight_projMinus_of_neg S2 err3 S2_mulVec_err3,
    qinner_err3]
  norm_num

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.syndrome_err1_ne_err2` with the stated hypotheses. -/
lemma syndrome_err1_ne_err2 : syndrome err1 ≠ syndrome err2 := by
  rw [syndrome_err1, syndrome_err2]
  norm_num

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.syndrome_err1_ne_err3` with the stated hypotheses. -/
lemma syndrome_err1_ne_err3 : syndrome err1 ≠ syndrome err3 := by
  rw [syndrome_err1, syndrome_err3]
  norm_num

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.syndrome_err2_ne_err3` with the stated hypotheses. -/
lemma syndrome_err2_ne_err3 : syndrome err2 ≠ syndrome err3 := by
  rw [syndrome_err2, syndrome_err3]
  norm_num

/-- Unnormalized logical superposition `|000> + |111>`. -/
def logicalPlus : CodeVec := enc0 + enc1

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.S1_mulVec_logicalPlus` with the stated hypotheses. -/
lemma S1_mulVec_logicalPlus : S1.mulVec logicalPlus = logicalPlus := by
  simpa [logicalPlus] using S1_mulVec_logical 1 1

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.S2_mulVec_logicalPlus` with the stated hypotheses. -/
lemma S2_mulVec_logicalPlus : S2.mulVec logicalPlus = logicalPlus := by
  simpa [logicalPlus] using S2_mulVec_logical 1 1

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.X1_recovers_enc0` with the stated hypotheses. -/
lemma X1_recovers_enc0 : X1.mulVec (X1.mulVec enc0) = enc0 :=
  X1_mulVec_involutive enc0

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.X2_recovers_enc0` with the stated hypotheses. -/
lemma X2_recovers_enc0 : X2.mulVec (X2.mulVec enc0) = enc0 :=
  X2_mulVec_involutive enc0

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.X3_recovers_enc0` with the stated hypotheses. -/
lemma X3_recovers_enc0 : X3.mulVec (X3.mulVec enc0) = enc0 :=
  X3_mulVec_involutive enc0

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.X1_recovers_enc1` with the stated hypotheses. -/
lemma X1_recovers_enc1 : X1.mulVec (X1.mulVec enc1) = enc1 :=
  X1_mulVec_involutive enc1

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.X2_recovers_enc1` with the stated hypotheses. -/
lemma X2_recovers_enc1 : X2.mulVec (X2.mulVec enc1) = enc1 :=
  X2_mulVec_involutive enc1

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.X3_recovers_enc1` with the stated hypotheses. -/
lemma X3_recovers_enc1 : X3.mulVec (X3.mulVec enc1) = enc1 :=
  X3_mulVec_involutive enc1

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.X1_recovers_logicalPlus` with the stated hypotheses. -/
lemma X1_recovers_logicalPlus :
    X1.mulVec (X1.mulVec logicalPlus) = logicalPlus :=
  X1_mulVec_involutive logicalPlus

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.X2_recovers_logicalPlus` with the stated hypotheses. -/
lemma X2_recovers_logicalPlus :
    X2.mulVec (X2.mulVec logicalPlus) = logicalPlus :=
  X2_mulVec_involutive logicalPlus

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.X3_recovers_logicalPlus` with the stated hypotheses. -/
lemma X3_recovers_logicalPlus :
    X3.mulVec (X3.mulVec logicalPlus) = logicalPlus :=
  X3_mulVec_involutive logicalPlus

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.err1_ne_err2` with the stated hypotheses. -/
lemma err1_ne_err2 : err1 ≠ err2 := by
  intro h
  have h4 : (1 : ℝ) = 0 := by
    simpa [err1, err2] using congrFun h 4
  norm_num at h4

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.err1_ne_err3` with the stated hypotheses. -/
lemma err1_ne_err3 : err1 ≠ err3 := by
  intro h
  have h4 : (1 : ℝ) = 0 := by
    simpa [err1, err3] using congrFun h 4
  norm_num at h4

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.err2_ne_err3` with the stated hypotheses. -/
lemma err2_ne_err3 : err2 ≠ err3 := by
  intro h
  have h2 : (1 : ℝ) = 0 := by
    simpa [err2, err3] using congrFun h 2
  norm_num at h2

/-- Finite end-to-end correction table for the 3-qubit bit-flip code. -/
theorem three_qubit_code_correction_summary :
    S1.mulVec enc0 = enc0 ∧ S2.mulVec enc0 = enc0 ∧
    S1.mulVec enc1 = enc1 ∧ S2.mulVec enc1 = enc1 ∧
    S1.mulVec logicalPlus = logicalPlus ∧
    S2.mulVec logicalPlus = logicalPlus ∧
    X1.mulVec enc0 = err1 ∧ X2.mulVec enc0 = err2 ∧
    X3.mulVec enc0 = err3 ∧
    err1 ≠ err2 ∧ err1 ≠ err3 ∧ err2 ≠ err3 ∧
    syndrome err1 = (-1, 1) ∧ syndrome err2 = (-1, -1) ∧
    syndrome err3 = (1, -1) ∧
    syndrome err1 ≠ syndrome err2 ∧
    syndrome err1 ≠ syndrome err3 ∧
    syndrome err2 ≠ syndrome err3 ∧
    X1.mulVec (X1.mulVec enc0) = enc0 ∧
    X2.mulVec (X2.mulVec enc0) = enc0 ∧
    X3.mulVec (X3.mulVec enc0) = enc0 ∧
    X1.mulVec (X1.mulVec enc1) = enc1 ∧
    X2.mulVec (X2.mulVec enc1) = enc1 ∧
    X3.mulVec (X3.mulVec enc1) = enc1 ∧
    X1.mulVec (X1.mulVec logicalPlus) = logicalPlus ∧
    X2.mulVec (X2.mulVec logicalPlus) = logicalPlus ∧
    X3.mulVec (X3.mulVec logicalPlus) = logicalPlus := by
  exact ⟨S1_mulVec_enc0, S2_mulVec_enc0, S1_mulVec_enc1,
    S2_mulVec_enc1, S1_mulVec_logicalPlus, S2_mulVec_logicalPlus,
    X1_mulVec_enc0, X2_mulVec_enc0, X3_mulVec_enc0,
    err1_ne_err2, err1_ne_err3, err2_ne_err3,
    syndrome_err1, syndrome_err2, syndrome_err3,
    syndrome_err1_ne_err2, syndrome_err1_ne_err3, syndrome_err2_ne_err3,
    X1_recovers_enc0, X2_recovers_enc0, X3_recovers_enc0,
    X1_recovers_enc1, X2_recovers_enc1, X3_recovers_enc1,
    X1_recovers_logicalPlus, X2_recovers_logicalPlus,
    X3_recovers_logicalPlus⟩

/-! ## Z-error blindness and the phase-flip dual

The bit-flip code detects the three `X` errors but all single `Z` errors on
`|000>` produce the same syndrome as the no-error state.  The Hadamard-basis
code uses `T1 = X1 X2`, `T2 = X2 X3` and corrects the three single `Z` errors.
This is a finite dual pair; it is not a general quantum-code or threshold
theorem. -/

/-- Unnormalized `|+++>` representative. -/
def enc0p : CodeVec := ![1, 1, 1, 1, 1, 1, 1, 1]

/-- Unnormalized `|--->` representative; global normalization is omitted. -/
def enc1p : CodeVec := ![1, -1, -1, 1, -1, 1, 1, -1]

/-- `Z1` error state on the bit-flip logical zero. -/
def zErr1 : CodeVec := Z1.mulVec enc0

/-- `Z2` error state on the bit-flip logical zero. -/
def zErr2 : CodeVec := Z2.mulVec enc0

/-- `Z3` error state on the bit-flip logical zero. -/
def zErr3 : CodeVec := Z3.mulVec enc0

/-- Phase-flip syndrome check `X1 X2`. -/
def T1 : CodeMat := X1 * X2

/-- Phase-flip syndrome check `X2 X3`. -/
def T2 : CodeMat := X2 * X3

/-- `Z1` error state in the phase-flip code. -/
def pErr1 : CodeVec := Z1.mulVec enc0p

/-- `Z2` error state in the phase-flip code. -/
def pErr2 : CodeVec := Z2.mulVec enc0p

/-- `Z3` error state in the phase-flip code. -/
def pErr3 : CodeVec := Z3.mulVec enc0p

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.pErr1_eq` with the stated hypotheses. -/
lemma pErr1_eq : pErr1 = ![1,1,1,1,-1,-1,-1,-1] := by
  ext i
  fin_cases i <;> simp [pErr1, Z1, enc0p, Matrix.mulVec_diagonal]

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.pErr2_eq` with the stated hypotheses. -/
lemma pErr2_eq : pErr2 = ![1,1,-1,-1,1,1,-1,-1] := by
  ext i
  fin_cases i <;> simp [pErr2, Z2, enc0p, Matrix.mulVec_diagonal]

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.pErr3_eq` with the stated hypotheses. -/
lemma pErr3_eq : pErr3 = ![1,-1,1,-1,1,-1,1,-1] := by
  ext i
  fin_cases i <;> simp [pErr3, Z3, enc0p, Matrix.mulVec_diagonal]

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.T1_mulVec_enc0p` with the stated hypotheses. -/
lemma T1_mulVec_enc0p : T1.mulVec enc0p = enc0p := by
  ext i
  fin_cases i <;> simp [T1, X1, X2, enc0p, Matrix.mulVec, Fin.sum_univ_eight]

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.T1_mulVec_enc1p` with the stated hypotheses. -/
lemma T1_mulVec_enc1p : T1.mulVec enc1p = enc1p := by
  ext i
  fin_cases i <;> simp [T1, X1, X2, enc1p, Matrix.mulVec, Fin.sum_univ_eight]

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.T2_mulVec_enc0p` with the stated hypotheses. -/
lemma T2_mulVec_enc0p : T2.mulVec enc0p = enc0p := by
  ext i
  fin_cases i <;> simp [T2, X2, X3, enc0p, Matrix.mulVec, Fin.sum_univ_eight]

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.T2_mulVec_enc1p` with the stated hypotheses. -/
lemma T2_mulVec_enc1p : T2.mulVec enc1p = enc1p := by
  ext i
  fin_cases i <;> simp [T2, X2, X3, enc1p, Matrix.mulVec, Fin.sum_univ_eight]

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.Z1_mulVec_enc0` with the stated hypotheses. -/
lemma Z1_mulVec_enc0 : Z1.mulVec enc0 = enc0 := by
  ext i
  fin_cases i <;> simp [Z1, enc0, Matrix.mulVec, Matrix.diagonal_apply,
    Fin.sum_univ_eight, Matrix.vecHead, Matrix.vecTail,
    Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.Z2_mulVec_enc0` with the stated hypotheses. -/
lemma Z2_mulVec_enc0 : Z2.mulVec enc0 = enc0 := by
  ext i
  fin_cases i <;> simp [Z2, enc0, Matrix.mulVec, Matrix.diagonal_apply,
    Fin.sum_univ_eight, Matrix.vecHead, Matrix.vecTail,
    Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.Z3_mulVec_enc0` with the stated hypotheses. -/
lemma Z3_mulVec_enc0 : Z3.mulVec enc0 = enc0 := by
  ext i
  fin_cases i <;> simp [Z3, enc0, Matrix.mulVec, Matrix.diagonal_apply,
    Fin.sum_univ_eight, Matrix.vecHead, Matrix.vecTail,
    Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.Z1_mulVec_enc1` with the stated hypotheses. -/
lemma Z1_mulVec_enc1 : Z1.mulVec enc1 = -enc1 := by
  ext i
  fin_cases i <;> simp [Z1, enc1, Matrix.mulVec, Matrix.diagonal_apply,
    Fin.sum_univ_eight, Matrix.vecHead, Matrix.vecTail,
    Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.Z2_mulVec_enc1` with the stated hypotheses. -/
lemma Z2_mulVec_enc1 : Z2.mulVec enc1 = -enc1 := by
  ext i
  fin_cases i <;> simp [Z2, enc1, Matrix.mulVec, Matrix.diagonal_apply,
    Fin.sum_univ_eight, Matrix.vecHead, Matrix.vecTail,
    Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.Z3_mulVec_enc1` with the stated hypotheses. -/
lemma Z3_mulVec_enc1 : Z3.mulVec enc1 = -enc1 := by
  ext i
  fin_cases i <;> simp [Z3, enc1, Matrix.mulVec, Matrix.diagonal_apply,
    Fin.sum_univ_eight, Matrix.vecHead, Matrix.vecTail,
    Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.zErr1_eq_enc0` with the stated hypotheses. -/
lemma zErr1_eq_enc0 : zErr1 = enc0 := by
  rw [zErr1, Z1_mulVec_enc0]

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.zErr2_eq_enc0` with the stated hypotheses. -/
lemma zErr2_eq_enc0 : zErr2 = enc0 := by
  rw [zErr2, Z2_mulVec_enc0]

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.zErr3_eq_enc0` with the stated hypotheses. -/
lemma zErr3_eq_enc0 : zErr3 = enc0 := by
  rw [zErr3, Z3_mulVec_enc0]

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.qinner_enc0` with the stated hypotheses. -/
lemma qinner_enc0 : qinner enc0 enc0 = 1 := by
  simp [qinner, enc0]

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.qinner_enc1` with the stated hypotheses. -/
lemma qinner_enc1 : qinner enc1 enc1 = 1 := by
  simp [qinner, enc1]

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.syndrome_enc0` with the stated hypotheses. -/
lemma syndrome_enc0 : syndrome enc0 = (1, 1) := by
  unfold syndrome
  rw [bornWeight_projPlus_of_self S1 enc0 S1_mulVec_enc0,
    bornWeight_projMinus_of_self S1 enc0 S1_mulVec_enc0,
    bornWeight_projPlus_of_self S2 enc0 S2_mulVec_enc0,
    bornWeight_projMinus_of_self S2 enc0 S2_mulVec_enc0,
    qinner_enc0]
  norm_num

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.syndrome_zErr1` with the stated hypotheses. -/
lemma syndrome_zErr1 : syndrome zErr1 = (1, 1) := by
  rw [zErr1_eq_enc0, syndrome_enc0]

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.syndrome_zErr2` with the stated hypotheses. -/
lemma syndrome_zErr2 : syndrome zErr2 = (1, 1) := by
  rw [zErr2_eq_enc0, syndrome_enc0]

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.syndrome_zErr3` with the stated hypotheses. -/
lemma syndrome_zErr3 : syndrome zErr3 = (1, 1) := by
  rw [zErr3_eq_enc0, syndrome_enc0]

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.bornWeight_enc0_S1_plus` with the stated hypotheses. -/
lemma bornWeight_enc0_S1_plus : bornWeight enc0 (projPlus S1) = 1 := by
  rw [bornWeight_projPlus_of_self S1 enc0 S1_mulVec_enc0, qinner_enc0]

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.bornWeight_zErr1_S1_plus` with the stated hypotheses. -/
lemma bornWeight_zErr1_S1_plus : bornWeight zErr1 (projPlus S1) = 1 := by
  rw [zErr1_eq_enc0, bornWeight_enc0_S1_plus]

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.T1_mulVec_pErr1` with the stated hypotheses. -/
lemma T1_mulVec_pErr1 : T1.mulVec pErr1 = -pErr1 := by
  rw [pErr1_eq]
  ext i
  fin_cases i <;> simp [T1, X1, X2, Matrix.mulVec, Fin.sum_univ_eight]

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.T2_mulVec_pErr1` with the stated hypotheses. -/
lemma T2_mulVec_pErr1 : T2.mulVec pErr1 = pErr1 := by
  rw [pErr1_eq]
  ext i
  fin_cases i <;> simp [T2, X2, X3, Matrix.mulVec, Fin.sum_univ_eight]

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.T1_mulVec_pErr2` with the stated hypotheses. -/
lemma T1_mulVec_pErr2 : T1.mulVec pErr2 = -pErr2 := by
  rw [pErr2_eq]
  ext i
  fin_cases i <;> simp [T1, X1, X2, Matrix.mulVec, Fin.sum_univ_eight]

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.T2_mulVec_pErr2` with the stated hypotheses. -/
lemma T2_mulVec_pErr2 : T2.mulVec pErr2 = -pErr2 := by
  rw [pErr2_eq]
  ext i
  fin_cases i <;> simp [T2, X2, X3, Matrix.mulVec, Fin.sum_univ_eight]

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.T1_mulVec_pErr3` with the stated hypotheses. -/
lemma T1_mulVec_pErr3 : T1.mulVec pErr3 = pErr3 := by
  rw [pErr3_eq]
  ext i
  fin_cases i <;> simp [T1, X1, X2, Matrix.mulVec, Fin.sum_univ_eight]

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.T2_mulVec_pErr3` with the stated hypotheses. -/
lemma T2_mulVec_pErr3 : T2.mulVec pErr3 = -pErr3 := by
  rw [pErr3_eq]
  ext i
  fin_cases i <;> simp [T2, X2, X3, Matrix.mulVec, Fin.sum_univ_eight]

noncomputable def phaseSyndrome (ψ : CodeVec) : ℝ × ℝ :=
  ((bornWeight ψ (projPlus T1) - bornWeight ψ (projMinus T1)) /
      qinner ψ ψ,
   (bornWeight ψ (projPlus T2) - bornWeight ψ (projMinus T2)) /
      qinner ψ ψ)

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.qinner_pErr1` with the stated hypotheses. -/
lemma qinner_pErr1 : qinner pErr1 pErr1 = 8 := by
  simp [qinner, pErr1_eq]
  norm_num

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.qinner_pErr2` with the stated hypotheses. -/
lemma qinner_pErr2 : qinner pErr2 pErr2 = 8 := by
  simp [qinner, pErr2_eq]
  norm_num

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.qinner_pErr3` with the stated hypotheses. -/
lemma qinner_pErr3 : qinner pErr3 pErr3 = 8 := by
  simp [qinner, pErr3_eq]
  norm_num

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.pErr1_ne_pErr2` with the stated hypotheses. -/
lemma pErr1_ne_pErr2 : pErr1 ≠ pErr2 := by
  intro h
  have h4 : (-1 : ℝ) = 1 := by
    simpa [pErr1_eq, pErr2_eq] using congrFun h 4
  norm_num at h4

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.pErr1_ne_pErr3` with the stated hypotheses. -/
lemma pErr1_ne_pErr3 : pErr1 ≠ pErr3 := by
  intro h
  have h1 : (1 : ℝ) = -1 := by
    simpa [pErr1_eq, pErr3_eq] using congrFun h 1
  norm_num at h1

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.pErr2_ne_pErr3` with the stated hypotheses. -/
lemma pErr2_ne_pErr3 : pErr2 ≠ pErr3 := by
  intro h
  have h2 : (-1 : ℝ) = 1 := by
    simpa [pErr2_eq, pErr3_eq] using congrFun h 2
  norm_num at h2

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.phaseSyndrome_pErr1` with the stated hypotheses. -/
lemma phaseSyndrome_pErr1 : phaseSyndrome pErr1 = (-1, 1) := by
  unfold phaseSyndrome
  rw [bornWeight_projPlus_of_neg T1 pErr1 T1_mulVec_pErr1,
    bornWeight_projMinus_of_neg T1 pErr1 T1_mulVec_pErr1,
    bornWeight_projPlus_of_self T2 pErr1 T2_mulVec_pErr1,
    bornWeight_projMinus_of_self T2 pErr1 T2_mulVec_pErr1,
    qinner_pErr1]
  norm_num

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.phaseSyndrome_pErr2` with the stated hypotheses. -/
lemma phaseSyndrome_pErr2 : phaseSyndrome pErr2 = (-1, -1) := by
  unfold phaseSyndrome
  rw [bornWeight_projPlus_of_neg T1 pErr2 T1_mulVec_pErr2,
    bornWeight_projMinus_of_neg T1 pErr2 T1_mulVec_pErr2,
    bornWeight_projPlus_of_neg T2 pErr2 T2_mulVec_pErr2,
    bornWeight_projMinus_of_neg T2 pErr2 T2_mulVec_pErr2,
    qinner_pErr2]
  norm_num

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.phaseSyndrome_pErr3` with the stated hypotheses. -/
lemma phaseSyndrome_pErr3 : phaseSyndrome pErr3 = (1, -1) := by
  unfold phaseSyndrome
  rw [bornWeight_projPlus_of_self T1 pErr3 T1_mulVec_pErr3,
    bornWeight_projMinus_of_self T1 pErr3 T1_mulVec_pErr3,
    bornWeight_projPlus_of_neg T2 pErr3 T2_mulVec_pErr3,
    bornWeight_projMinus_of_neg T2 pErr3 T2_mulVec_pErr3,
    qinner_pErr3]
  norm_num

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.phaseSyndrome_pErr1_ne_pErr2` with the stated hypotheses. -/
lemma phaseSyndrome_pErr1_ne_pErr2 :
    phaseSyndrome pErr1 ≠ phaseSyndrome pErr2 := by
  rw [phaseSyndrome_pErr1, phaseSyndrome_pErr2]
  norm_num

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.phaseSyndrome_pErr1_ne_pErr3` with the stated hypotheses. -/
lemma phaseSyndrome_pErr1_ne_pErr3 :
    phaseSyndrome pErr1 ≠ phaseSyndrome pErr3 := by
  rw [phaseSyndrome_pErr1, phaseSyndrome_pErr3]
  norm_num

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.phaseSyndrome_pErr2_ne_pErr3` with the stated hypotheses. -/
lemma phaseSyndrome_pErr2_ne_pErr3 :
    phaseSyndrome pErr2 ≠ phaseSyndrome pErr3 := by
  rw [phaseSyndrome_pErr2, phaseSyndrome_pErr3]
  norm_num



/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.Z1_sq` with the stated hypotheses. -/
lemma Z1_sq : Z1 * Z1 = (1 : CodeMat) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Z1, Matrix.mul_apply,
    Matrix.diagonal_apply, Matrix.one_apply, Fin.sum_univ_eight]

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.Z2_sq` with the stated hypotheses. -/
lemma Z2_sq : Z2 * Z2 = (1 : CodeMat) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Z2, Matrix.mul_apply,
    Matrix.diagonal_apply, Matrix.one_apply, Fin.sum_univ_eight]

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.Z3_sq` with the stated hypotheses. -/
lemma Z3_sq : Z3 * Z3 = (1 : CodeMat) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Z3, Matrix.mul_apply,
    Matrix.diagonal_apply, Matrix.one_apply, Fin.sum_univ_eight]

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.Z1_mulVec_involutive` with the stated hypotheses. -/
lemma Z1_mulVec_involutive (ψ : CodeVec) :
    Z1.mulVec (Z1.mulVec ψ) = ψ := by
  rw [Matrix.mulVec_mulVec, Z1_sq, Matrix.one_mulVec]

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.Z2_mulVec_involutive` with the stated hypotheses. -/
lemma Z2_mulVec_involutive (ψ : CodeVec) :
    Z2.mulVec (Z2.mulVec ψ) = ψ := by
  rw [Matrix.mulVec_mulVec, Z2_sq, Matrix.one_mulVec]

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.Z3_mulVec_involutive` with the stated hypotheses. -/
lemma Z3_mulVec_involutive (ψ : CodeVec) :
    Z3.mulVec (Z3.mulVec ψ) = ψ := by
  rw [Matrix.mulVec_mulVec, Z3_sq, Matrix.one_mulVec]

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.Z1_recovers_pErr1` with the stated hypotheses. -/
lemma Z1_recovers_pErr1 : Z1.mulVec pErr1 = enc0p := by
  simpa [pErr1] using Z1_mulVec_involutive enc0p

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.Z2_recovers_pErr2` with the stated hypotheses. -/
lemma Z2_recovers_pErr2 : Z2.mulVec pErr2 = enc0p := by
  simpa [pErr2] using Z2_mulVec_involutive enc0p

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.Z3_recovers_pErr3` with the stated hypotheses. -/
lemma Z3_recovers_pErr3 : Z3.mulVec pErr3 = enc0p := by
  simpa [pErr3] using Z3_mulVec_involutive enc0p

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.bitflip_code_blind_to_Z` with the stated hypotheses. -/
theorem bitflip_code_blind_to_Z :
    zErr1 = enc0 ∧ zErr2 = enc0 ∧ zErr3 = enc0 ∧
    Z1.mulVec enc1 = -enc1 ∧ Z2.mulVec enc1 = -enc1 ∧
    Z3.mulVec enc1 = -enc1 ∧
    syndrome zErr1 = (1, 1) ∧ syndrome zErr2 = (1, 1) ∧
    syndrome zErr3 = (1, 1) ∧
    bornWeight zErr1 (projPlus S1) = 1 ∧
    bornWeight enc0 (projPlus S1) = 1 := by
  exact ⟨zErr1_eq_enc0, zErr2_eq_enc0, zErr3_eq_enc0,
    Z1_mulVec_enc1, Z2_mulVec_enc1, Z3_mulVec_enc1,
    syndrome_zErr1, syndrome_zErr2, syndrome_zErr3,
    bornWeight_zErr1_S1_plus, bornWeight_enc0_S1_plus⟩

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.phaseflip_code_corrects_Z` with the stated hypotheses. -/
theorem phaseflip_code_corrects_Z :
    T1.mulVec enc0p = enc0p ∧ T1.mulVec enc1p = enc1p ∧
    T2.mulVec enc0p = enc0p ∧ T2.mulVec enc1p = enc1p ∧
    pErr1 ≠ pErr2 ∧ pErr1 ≠ pErr3 ∧ pErr2 ≠ pErr3 ∧
    phaseSyndrome pErr1 = (-1, 1) ∧
    phaseSyndrome pErr2 = (-1, -1) ∧
    phaseSyndrome pErr3 = (1, -1) ∧
    phaseSyndrome pErr1 ≠ phaseSyndrome pErr2 ∧
    phaseSyndrome pErr1 ≠ phaseSyndrome pErr3 ∧
    phaseSyndrome pErr2 ≠ phaseSyndrome pErr3 ∧
    Z1.mulVec pErr1 = enc0p ∧
    Z2.mulVec pErr2 = enc0p ∧
    Z3.mulVec pErr3 = enc0p := by
  exact ⟨T1_mulVec_enc0p, T1_mulVec_enc1p, T2_mulVec_enc0p,
    T2_mulVec_enc1p, pErr1_ne_pErr2, pErr1_ne_pErr3, pErr2_ne_pErr3,
    phaseSyndrome_pErr1, phaseSyndrome_pErr2, phaseSyndrome_pErr3,
    phaseSyndrome_pErr1_ne_pErr2, phaseSyndrome_pErr1_ne_pErr3,
    phaseSyndrome_pErr2_ne_pErr3, Z1_recovers_pErr1,
    Z2_recovers_pErr2, Z3_recovers_pErr3⟩

/-- The weight-three logical X operator. -/
def fullX : CodeMat := X1 * X2 * X3

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.X1_mulVec_err2` with the stated hypotheses. -/
lemma X1_mulVec_err2 : X1.mulVec err2 = ![0,0,0,0,0,0,1,0] := by
  ext i
  fin_cases i <;> simp [X1, err2, Matrix.mulVec, Fin.sum_univ_eight]

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.X1_mulVec_err3` with the stated hypotheses. -/
lemma X1_mulVec_err3 : X1.mulVec err3 = ![0,0,0,0,0,1,0,0] := by
  ext i
  fin_cases i <;> simp [X1, err3, Matrix.mulVec, Fin.sum_univ_eight]

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.X2_mulVec_err3` with the stated hypotheses. -/
lemma X2_mulVec_err3 : X2.mulVec err3 = ![0,0,0,1,0,0,0,0] := by
  ext i
  fin_cases i <;> simp [X2, err3, Matrix.mulVec, Fin.sum_univ_eight]

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.fullX_mulVec_enc0` with the stated hypotheses. -/
lemma fullX_mulVec_enc0 : fullX.mulVec enc0 = enc1 := by
  ext i
  fin_cases i <;> simp [fullX, X1, X2, X3, enc0, enc1, Matrix.mulVec,
    Fin.sum_univ_eight]

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.fullX_mulVec_enc1` with the stated hypotheses. -/
lemma fullX_mulVec_enc1 : fullX.mulVec enc1 = enc0 := by
  ext i
  fin_cases i <;> simp [fullX, X1, X2, X3, enc0, enc1, Matrix.mulVec,
    Fin.sum_univ_eight]

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.X1X2_mulVec_enc0` with the stated hypotheses. -/
lemma X1X2_mulVec_enc0 :
    (X1 * X2).mulVec enc0 = ![0,0,0,0,0,0,1,0] := by
  rw [← Matrix.mulVec_mulVec, X2_mulVec_enc0, X1_mulVec_err2]

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.X1X3_mulVec_enc0` with the stated hypotheses. -/
lemma X1X3_mulVec_enc0 :
    (X1 * X3).mulVec enc0 = ![0,0,0,0,0,1,0,0] := by
  rw [← Matrix.mulVec_mulVec, X3_mulVec_enc0, X1_mulVec_err3]

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.X2X3_mulVec_enc0` with the stated hypotheses. -/
lemma X2X3_mulVec_enc0 :
    (X2 * X3).mulVec enc0 = ![0,0,0,1,0,0,0,0] := by
  rw [← Matrix.mulVec_mulVec, X3_mulVec_enc0, X2_mulVec_err3]

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.mem_span_enc_coord_zero` with the stated hypotheses. -/
lemma mem_span_enc_coord_zero (v : CodeVec)
    (hv : v ∈ Submodule.span ℝ ({enc0, enc1} : Set CodeVec))
    (i : Fin 8) (hi0 : i ≠ 0) (hi7 : i ≠ 7) : v i = 0 := by
  rw [Submodule.mem_span_pair] at hv
  rcases hv with ⟨a, b, h⟩
  rw [← h]
  fin_cases i <;> simp_all [enc0, enc1]

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.not_mem_span_enc_of_coord` with the stated hypotheses. -/
lemma not_mem_span_enc_of_coord (v : CodeVec) (i : Fin 8)
    (hi0 : i ≠ 0) (hi7 : i ≠ 7) (hvi : v i ≠ 0) :
    v ∉ Submodule.span ℝ ({enc0, enc1} : Set CodeVec) := by
  intro hv
  exact hvi (mem_span_enc_coord_zero v hv i hi0 hi7)

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.X1_enc0_not_logical` with the stated hypotheses. -/
lemma X1_enc0_not_logical :
    X1.mulVec enc0 ∉ Submodule.span ℝ ({enc0, enc1} : Set CodeVec) := by
  rw [X1_mulVec_enc0]
  exact not_mem_span_enc_of_coord err1 4 (by decide) (by decide) (by simp [err1])

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.X2_enc0_not_logical` with the stated hypotheses. -/
lemma X2_enc0_not_logical :
    X2.mulVec enc0 ∉ Submodule.span ℝ ({enc0, enc1} : Set CodeVec) := by
  rw [X2_mulVec_enc0]
  exact not_mem_span_enc_of_coord err2 2 (by decide) (by decide) (by simp [err2])

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.X3_enc0_not_logical` with the stated hypotheses. -/
lemma X3_enc0_not_logical :
    X3.mulVec enc0 ∉ Submodule.span ℝ ({enc0, enc1} : Set CodeVec) := by
  rw [X3_mulVec_enc0]
  exact not_mem_span_enc_of_coord err3 1 (by decide) (by decide) (by simp [err3])

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.X1X2_enc0_not_logical` with the stated hypotheses. -/
lemma X1X2_enc0_not_logical :
    (X1 * X2).mulVec enc0 ∉ Submodule.span ℝ ({enc0, enc1} : Set CodeVec) := by
  rw [X1X2_mulVec_enc0]
  exact not_mem_span_enc_of_coord ![0,0,0,0,0,0,1,0] 6 (by decide) (by decide)
    (by simp)

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.X1X3_enc0_not_logical` with the stated hypotheses. -/
lemma X1X3_enc0_not_logical :
    (X1 * X3).mulVec enc0 ∉ Submodule.span ℝ ({enc0, enc1} : Set CodeVec) := by
  rw [X1X3_mulVec_enc0]
  exact not_mem_span_enc_of_coord ![0,0,0,0,0,1,0,0] 5 (by decide) (by decide)
    (by simp)

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.X2X3_enc0_not_logical` with the stated hypotheses. -/
lemma X2X3_enc0_not_logical :
    (X2 * X3).mulVec enc0 ∉ Submodule.span ℝ ({enc0, enc1} : Set CodeVec) := by
  rw [X2X3_mulVec_enc0]
  exact not_mem_span_enc_of_coord ![0,0,0,1,0,0,0,0] 3 (by decide) (by decide)
    (by simp)

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.Z1_is_logical` with the stated hypotheses. -/
lemma Z1_is_logical : Z1.mulVec enc0 = enc0 ∧ Z1.mulVec enc1 = -enc1 :=
  ⟨Z1_mulVec_enc0, Z1_mulVec_enc1⟩

/-- In the finite vector model, the smallest X-type logical is weight three,
while `Z1` is a weight-one nontrivial logical.  The distance is therefore
`min(3,1)=1`, stated explicitly in `three_qubit_code_distance_eq_one`. -/
theorem min_X_logical_weight_eq_three :
    fullX.mulVec enc0 = enc1 ∧ fullX.mulVec enc1 = enc0 ∧
      X1.mulVec enc0 ∉ Submodule.span ℝ ({enc0, enc1} : Set CodeVec) ∧
      X2.mulVec enc0 ∉ Submodule.span ℝ ({enc0, enc1} : Set CodeVec) ∧
      X3.mulVec enc0 ∉ Submodule.span ℝ ({enc0, enc1} : Set CodeVec) ∧
      (X1 * X2).mulVec enc0 ∉ Submodule.span ℝ ({enc0, enc1} : Set CodeVec) ∧
      (X1 * X3).mulVec enc0 ∉ Submodule.span ℝ ({enc0, enc1} : Set CodeVec) ∧
      (X2 * X3).mulVec enc0 ∉ Submodule.span ℝ ({enc0, enc1} : Set CodeVec) := by
  exact ⟨fullX_mulVec_enc0, fullX_mulVec_enc1, X1_enc0_not_logical,
    X2_enc0_not_logical, X3_enc0_not_logical, X1X2_enc0_not_logical,
    X1X3_enc0_not_logical, X2X3_enc0_not_logical⟩

/-- `Z1` is a weight-one nontrivial logical operator. -/
theorem Z1_is_logical_weight_one : Z1.mulVec enc0 = enc0 ∧ Z1.mulVec enc1 = -enc1 :=
  Z1_is_logical

/-- Finite distance toy: the smallest X-type logical has weight three, the
smallest Z-type logical has weight one, hence the quantum distance is one.
This is not a decoder, fault-tolerance or threshold statement. -/
theorem three_qubit_code_distance_eq_one :
    fullX.mulVec enc0 = enc1 ∧ fullX.mulVec enc1 = enc0 ∧
      Z1.mulVec enc0 = enc0 ∧ Z1.mulVec enc1 = -enc1 ∧
      (∀ v : CodeVec, v ∈ Submodule.span ℝ ({enc0, enc1} : Set CodeVec) →
        (v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 0 ∧ v 4 = 0 ∧ v 5 = 0 ∧ v 6 = 0)) := by
  refine ⟨fullX_mulVec_enc0, fullX_mulVec_enc1, Z1_mulVec_enc0,
    Z1_mulVec_enc1, ?_⟩
  intro v hv
  exact ⟨mem_span_enc_coord_zero v hv 1 (by decide) (by decide),
    mem_span_enc_coord_zero v hv 2 (by decide) (by decide),
    mem_span_enc_coord_zero v hv 3 (by decide) (by decide),
    mem_span_enc_coord_zero v hv 4 (by decide) (by decide),
    mem_span_enc_coord_zero v hv 5 (by decide) (by decide),
    mem_span_enc_coord_zero v hv 6 (by decide) (by decide)⟩

/-- Error family `{I, X1, X2, X3}` for the Knill-Laflamme check. -/
def errOp : Fin 4 → CodeMat := ![1, X1, X2, X3]

/-- The two encoded basis vectors. -/
def codeBasis : Fin 2 → CodeVec := ![enc0, enc1]

/-- KL coefficient `c(E,E')`, evaluated on the first codeword. -/
def klCoeff (a b : Fin 4) : ℝ :=
  qinner enc0 (((errOp a).transpose * errOp b).mulVec enc0)

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.qinner_enc0_enc1` with the stated hypotheses. -/
lemma qinner_enc0_enc1 : qinner enc0 enc1 = 0 := by
  simp [qinner, enc0, enc1]

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.qinner_enc1_enc0` with the stated hypotheses. -/
lemma qinner_enc1_enc0 : qinner enc1 enc0 = 0 := by
  simp [qinner, enc0, enc1]

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.qinner_enc1_enc1` with the stated hypotheses. -/
lemma qinner_enc1_enc1 : qinner enc1 enc1 = 1 := by
  simp [qinner, enc1]

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.kl_Z1_diag0` with the stated hypotheses. -/
lemma kl_Z1_diag0 : qinner enc0 (Z1.mulVec enc0) = 1 := by
  rw [Z1_mulVec_enc0, qinner_enc0]

/-- Source contract for `QecReproduction.ThreeQubitCodeCorrection.kl_Z1_diag1` with the stated hypotheses. -/
lemma kl_Z1_diag1 : qinner enc1 (Z1.mulVec enc1) = -1 := by
  rw [Z1_mulVec_enc1]
  simp [qinner, enc1]

set_option maxHeartbeats 5000000 in
/-- The full Knill-Laflamme table for the X-error set: all 16 error pairs
and both codewords. -/
theorem kl_condition_for_X_errors :
    ∀ a b : Fin 4, ∀ i j : Fin 2,
      qinner (codeBasis i)
        (((errOp a).transpose * errOp b).mulVec (codeBasis j)) =
        klCoeff a b * (if i = j then (1 : ℝ) else 0) := by
  intro a b i j
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
    simp [errOp, codeBasis, klCoeff, qinner, enc0, enc1, X1, X2, X3,
      Matrix.transpose, Matrix.transpose_apply, Matrix.mulVec, Matrix.mul_apply,
      Matrix.one_apply, Matrix.vecHead, Matrix.vecTail,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_eight]

/-- `Z1` fails the KL diagonal condition: its two codeword diagonal matrix
elements are `+1` and `-1`, not a common scalar. -/
theorem kl_condition_fails_for_Z :
    qinner enc0 (Z1.mulVec enc0) ≠ qinner enc1 (Z1.mulVec enc1) := by
  rw [kl_Z1_diag0, kl_Z1_diag1]
  norm_num

end ThreeQubitCodeCorrection

end QecReproduction
