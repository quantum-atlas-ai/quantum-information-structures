module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic

/-!
# CNOT Pauli propagation for a 2-qubit circuit

The two-qubit basis is ordered as `(control, target)`, and `cnot` sends
`(a,b)` to `(a, a xor b)`.

Main identities:

* `cnot_Xc : cnot * Xc = (Xc * Xt) * cnot` (an X on the control is copied);
* `cnot_Xt : cnot * Xt = Xt * cnot`;
* `cnot_Zc : cnot * Zc = Zc * cnot`;
* `cnot_Zt : cnot * Zt = (Zc * Zt) * cnot` (a Z on the target is copied back).

`cnot_x_control_fault` states the single-fault semantics: if an X fault occurs
on the control before the CNOT, the output carries `Xc * Xt`.

Only the 2-qubit CNOT and single-qubit Pauli propagation table are covered.
There is no syndrome-extraction circuit, no measurement model, no fault-tolerant
recovery protocol, and no threshold theorem here.
-/

@[expose] public section

open Matrix
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false
open scoped BigOperators

namespace QecReproduction

namespace FaultTolerantCircuit

abbrev Qubit := Fin 2
abbrev QMat := Matrix (Qubit × Qubit) (Qubit × Qubit) ℝ

def X1 : Matrix Qubit Qubit ℝ := !![0, 1; 1, 0]
def Z1 : Matrix Qubit Qubit ℝ := !![1, 0; 0, -1]

def Xc : QMat := Matrix.kronecker X1 (1 : Matrix Qubit Qubit ℝ)
def Xt : QMat := Matrix.kronecker (1 : Matrix Qubit Qubit ℝ) X1
def Zc : QMat := Matrix.kronecker Z1 (1 : Matrix Qubit Qubit ℝ)
def Zt : QMat := Matrix.kronecker (1 : Matrix Qubit Qubit ℝ) Z1

def cnot : QMat :=
  Matrix.of fun p q =>
    if p.1 = q.1 ∧ p.2.val = (q.1.val + q.2.val) % 2 then 1 else 0

/-- Source contract for `QecReproduction.FaultTolerantCircuit.cnot_mul_cnot` with the stated hypotheses. -/
theorem cnot_mul_cnot : cnot * cnot = 1 := by
  ext p q
  rcases p with ⟨a, b⟩
  rcases q with ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [cnot, Matrix.mul_apply, Fintype.sum_prod_type]

/-- Source contract for `QecReproduction.FaultTolerantCircuit.cnot_Xc` with the stated hypotheses. -/
theorem cnot_Xc : cnot * Xc = (Xc * Xt) * cnot := by
  ext p q
  rcases p with ⟨a, b⟩
  rcases q with ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [cnot, Xc, Xt, X1, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply]

/-- Source contract for `QecReproduction.FaultTolerantCircuit.cnot_Xt` with the stated hypotheses. -/
theorem cnot_Xt : cnot * Xt = Xt * cnot := by
  ext p q
  rcases p with ⟨a, b⟩
  rcases q with ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [cnot, Xt, X1, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply]

/-- Source contract for `QecReproduction.FaultTolerantCircuit.cnot_Zc` with the stated hypotheses. -/
theorem cnot_Zc : cnot * Zc = Zc * cnot := by
  ext p q
  rcases p with ⟨a, b⟩
  rcases q with ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [cnot, Zc, Z1, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply]

/-- Source contract for `QecReproduction.FaultTolerantCircuit.cnot_Zt` with the stated hypotheses. -/
theorem cnot_Zt : cnot * Zt = (Zc * Zt) * cnot := by
  ext p q
  rcases p with ⟨a, b⟩
  rcases q with ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [cnot, Zc, Zt, Z1, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply]

def bitXor (a b : Qubit) : Qubit :=
  ⟨(a.val + b.val) % 2, Nat.mod_lt _ (by decide)⟩

def basisVec (p : Qubit × Qubit) : Qubit × Qubit → ℝ :=
  fun q => if q = p then 1 else 0

/-- Source contract for `QecReproduction.FaultTolerantCircuit.cnot_basis` with the stated hypotheses. -/
theorem cnot_basis (a b : Qubit) :
    cnot.mulVec (basisVec (a, b)) = basisVec (a, bitXor a b) := by
  funext q
  rcases q with ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [cnot, basisVec, bitXor, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]

/-- A control-bit X fault before CNOT is copied to the target: the output
carries `Xc * Xt`. -/
theorem cnot_x_control_fault (v : Qubit × Qubit → ℝ) :
    cnot.mulVec (Xc.mulVec v) = (Xc * Xt).mulVec (cnot.mulVec v) := by
  calc
    cnot.mulVec (Xc.mulVec v) = (cnot * Xc).mulVec v := by
      rw [Matrix.mulVec_mulVec]
    _ = ((Xc * Xt) * cnot).mulVec v := by rw [cnot_Xc]
    _ = (Xc * Xt).mulVec (cnot.mulVec v) := by
      rw [Matrix.mulVec_mulVec]

end FaultTolerantCircuit

end QecReproduction
