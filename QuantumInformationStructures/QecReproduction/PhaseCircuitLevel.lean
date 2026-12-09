module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic
public import QuantumInformationStructures.QecReproduction.FaultTolerantCircuit
public import QuantumInformationStructures.QecReproduction.PhaseFlipCircuit

/-!
# Gate-level Hadamard conjugation for the phase-flip code

This file lifts the phase-flip Hadamard core from states to one- and two-qubit
gates.  The two-qubit space uses the `(control, target)` basis of
`FaultTolerantCircuit`, and `H2H2` is the real tensor product `H2 ⊗ H2`.

Main results:

* `H2H2_Zc_conj`, `H2H2_Zt_conj`, `H2H2_Xc_conj`, `H2H2_Xt_conj`: the four
  single-qubit Pauli conjugations, e.g. `H H Z_c H H = X_c`;
* `H2H2_ZZ_eq_XX`: conjugating the product `Z_c * Z_t` gives `X_c * X_t`;
* `H2H2_cnot_conj_rev`: conjugating `cnot` by `H2 ⊗ H2` gives the CNOT with
  control and target interchanged.

An important correction: the tempting identity
`(H2 ⊗ H2) * cnot * (H2 ⊗ H2) = cnot` is **false** for the real Hadamard.
`H2H2_cnot_conj_original_false` records a concrete entry-level counterexample.
Thus any phase-code extraction network must account for the reversed CNOT
direction (or equivalently use an X-basis measurement); it cannot simply reuse
the bit-flip CNOT network unchanged under `H ⊗ H`.

This is a gate/check-level bridge only.  It does not construct the full
five-qubit phase-code circuit, an ancilla measurement model, a decoder, or an
end-to-end fault-tolerant protocol.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option linter.unusedSimpArgs false

open Matrix
open scoped BigOperators Kronecker

namespace QecReproduction

namespace PhaseCircuitLevel

open FaultTolerantCircuit
open PhaseFlipCircuit

/-- The real two-qubit Hadamard `H2 ⊗ H2`, in the same `(control, target)`
basis as `cnot`. -/
noncomputable def H2H2 : QMat := H2 ⊗ₖ H2

/-- The CNOT with control and target interchanged. -/
def cnotRev : QMat :=
  Matrix.of fun p q =>
    if p.2 = q.2 ∧ p.1.val = (q.1.val + q.2.val) % 2 then 1 else 0

/-- Source contract for `QecReproduction.PhaseCircuitLevel.H2H2_mul_self` with the stated hypotheses. -/
lemma H2H2_mul_self : H2H2 * H2H2 = 1 := by
  rw [H2H2, ← Matrix.mul_kronecker_mul, H2_mul_self, Matrix.one_kronecker_one]

/-- Conjugating `cnot` by `H2 ⊗ H2` reverses its control and target. -/
theorem H2H2_cnot_conj_rev : H2H2 * cnot * H2H2 = cnotRev := by
  ext p q
  rcases p with ⟨a, b⟩
  rcases q with ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [H2H2, H2, cnot, cnotRev, Matrix.mul_apply, Fintype.sum_prod_type,
      Matrix.kronecker_apply, s2_mul_self] <;> norm_num

/-- The requested same-direction invariance
`(H2 ⊗ H2) * cnot * (H2 ⊗ H2) = cnot` is false.  The entry at row and
column `(0, 1)` already differs. -/
theorem H2H2_cnot_conj_original_false : H2H2 * cnot * H2H2 ≠ cnot := by
  intro h
  have h01 := congrFun (congrFun h ((0 : Qubit), (1 : Qubit))) ((0 : Qubit), (1 : Qubit))
  simp [H2H2, H2, cnot, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kronecker_apply, s2_mul_self] at h01

/-- Source contract for `QecReproduction.PhaseCircuitLevel.H2H2_Zc_conj` with the stated hypotheses. -/
theorem H2H2_Zc_conj : H2H2 * Zc * H2H2 = Xc := by
  change (H2 ⊗ₖ H2) * (Zq ⊗ₖ (1 : Matrix Qubit Qubit ℝ)) *
      (H2 ⊗ₖ H2) = (Xq ⊗ₖ (1 : Matrix Qubit Qubit ℝ))
  calc
    (H2 ⊗ₖ H2) * (Zq ⊗ₖ (1 : Matrix Qubit Qubit ℝ)) * (H2 ⊗ₖ H2)
        = ((H2 * Zq) ⊗ₖ (H2 * (1 : Matrix Qubit Qubit ℝ))) * (H2 ⊗ₖ H2) := by
          conv_lhs => rw [← Matrix.mul_kronecker_mul]
    _ = (H2 * Zq * H2) ⊗ₖ (H2 * (1 : Matrix Qubit Qubit ℝ) * H2) := by
          conv_lhs => rw [← Matrix.mul_kronecker_mul]
    _ = Xq ⊗ₖ (1 : Matrix Qubit Qubit ℝ) := by
          simp [H2_Zq, H2_mul_self, Matrix.mul_assoc]

/-- Source contract for `QecReproduction.PhaseCircuitLevel.H2H2_Zt_conj` with the stated hypotheses. -/
theorem H2H2_Zt_conj : H2H2 * Zt * H2H2 = Xt := by
  change (H2 ⊗ₖ H2) * ((1 : Matrix Qubit Qubit ℝ) ⊗ₖ Zq) *
      (H2 ⊗ₖ H2) = ((1 : Matrix Qubit Qubit ℝ) ⊗ₖ Xq)
  calc
    (H2 ⊗ₖ H2) * ((1 : Matrix Qubit Qubit ℝ) ⊗ₖ Zq) * (H2 ⊗ₖ H2)
        = ((H2 * (1 : Matrix Qubit Qubit ℝ)) ⊗ₖ (H2 * Zq)) * (H2 ⊗ₖ H2) := by
          conv_lhs => rw [← Matrix.mul_kronecker_mul]
    _ = (H2 * (1 : Matrix Qubit Qubit ℝ) * H2) ⊗ₖ (H2 * Zq * H2) := by
          conv_lhs => rw [← Matrix.mul_kronecker_mul]
    _ = (1 : Matrix Qubit Qubit ℝ) ⊗ₖ Xq := by
          simp [H2_Zq, H2_mul_self, Matrix.mul_assoc]

/-- Source contract for `QecReproduction.PhaseCircuitLevel.H2H2_Xc_conj` with the stated hypotheses. -/
theorem H2H2_Xc_conj : H2H2 * Xc * H2H2 = Zc := by
  change (H2 ⊗ₖ H2) * (Xq ⊗ₖ (1 : Matrix Qubit Qubit ℝ)) *
      (H2 ⊗ₖ H2) = (Zq ⊗ₖ (1 : Matrix Qubit Qubit ℝ))
  calc
    (H2 ⊗ₖ H2) * (Xq ⊗ₖ (1 : Matrix Qubit Qubit ℝ)) * (H2 ⊗ₖ H2)
        = ((H2 * Xq) ⊗ₖ (H2 * (1 : Matrix Qubit Qubit ℝ))) * (H2 ⊗ₖ H2) := by
          conv_lhs => rw [← Matrix.mul_kronecker_mul]
    _ = (H2 * Xq * H2) ⊗ₖ (H2 * (1 : Matrix Qubit Qubit ℝ) * H2) := by
          conv_lhs => rw [← Matrix.mul_kronecker_mul]
    _ = Zq ⊗ₖ (1 : Matrix Qubit Qubit ℝ) := by
          simp [H2_Xq, H2_mul_self, Matrix.mul_assoc]

/-- Source contract for `QecReproduction.PhaseCircuitLevel.H2H2_Xt_conj` with the stated hypotheses. -/
theorem H2H2_Xt_conj : H2H2 * Xt * H2H2 = Zt := by
  change (H2 ⊗ₖ H2) * ((1 : Matrix Qubit Qubit ℝ) ⊗ₖ Xq) *
      (H2 ⊗ₖ H2) = ((1 : Matrix Qubit Qubit ℝ) ⊗ₖ Zq)
  calc
    (H2 ⊗ₖ H2) * ((1 : Matrix Qubit Qubit ℝ) ⊗ₖ Xq) * (H2 ⊗ₖ H2)
        = ((H2 * (1 : Matrix Qubit Qubit ℝ)) ⊗ₖ (H2 * Xq)) * (H2 ⊗ₖ H2) := by
          conv_lhs => rw [← Matrix.mul_kronecker_mul]
    _ = (H2 * (1 : Matrix Qubit Qubit ℝ) * H2) ⊗ₖ (H2 * Xq * H2) := by
          conv_lhs => rw [← Matrix.mul_kronecker_mul]
    _ = (1 : Matrix Qubit Qubit ℝ) ⊗ₖ Zq := by
          simp [H2_Xq, H2_mul_self, Matrix.mul_assoc]

/-- The parity check transforms as `H H (Zc Zt) = (Xc Xt) H H`. -/
theorem H2H2_ZZ_eq_XX :
    H2H2 * (Zc * Zt) = (Xc * Xt) * H2H2 := by
  have hZZ : Zc * Zt = Zq ⊗ₖ Zq := by
    change (Zq ⊗ₖ (1 : Matrix Qubit Qubit ℝ)) *
        ((1 : Matrix Qubit Qubit ℝ) ⊗ₖ Zq) = Zq ⊗ₖ Zq
    conv_lhs => rw [← Matrix.mul_kronecker_mul]
    simp
  have hXX : Xc * Xt = Xq ⊗ₖ Xq := by
    change (Xq ⊗ₖ (1 : Matrix Qubit Qubit ℝ)) *
        ((1 : Matrix Qubit Qubit ℝ) ⊗ₖ Xq) = Xq ⊗ₖ Xq
    conv_lhs => rw [← Matrix.mul_kronecker_mul]
    simp
  calc
    H2H2 * (Zc * Zt) = (H2 ⊗ₖ H2) * (Zq ⊗ₖ Zq) := by rw [H2H2, hZZ]
    _ = (H2 * Zq) ⊗ₖ (H2 * Zq) := by
      conv_lhs => rw [← Matrix.mul_kronecker_mul]
    _ = (Xq * H2) ⊗ₖ (Xq * H2) := by rw [H2_Zq]
    _ = (Xq ⊗ₖ Xq) * (H2 ⊗ₖ H2) := by
      rw [Matrix.mul_kronecker_mul]
    _ = (Xc * Xt) * H2H2 := by
      rw [← hXX]
      rfl

end PhaseCircuitLevel

end QecReproduction
