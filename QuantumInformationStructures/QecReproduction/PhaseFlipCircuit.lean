module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic
public import QuantumInformationStructures.QecReproduction.ThreeQubitCodeCorrection

/-!
# Phase-flip dual Hadamard core for the three-qubit code

This file formalizes the finite real Hadamard/conjugation skeleton used by the
phase-flip dual of the three-qubit bit-flip code:

* `H2` is the normalized real one-qubit Hadamard;
* `Xq`, `Zq` are the one-qubit Pauli matrices, with
  `H2 * Zq = Xq * H2` and `H2 * Xq = Zq * H2`;
* `H3` is the explicit `8 x 8` three-qubit tensor product `H2 ⊗ H2 ⊗ H2`,
  in the same `000,001,...,111` basis order as
  `ThreeQubitCodeCorrection`;
* `Zerr i` is the phase-error family `{I, Z1, Z2, Z3}` and
  `H3 * Zerr i * H3 = errOp i` for all four indices, where `errOp` is the
  existing bit-flip error family `{I, X1, X2, X3}`.

The file stops at this conjugation core.  A full phase-flip decoder would need
to specify the Hadamard-basis encoding and compose the existing X-error
correction chain; the present file does not claim that end-to-end theorem.  The
three-qubit code still cannot correct bit and phase errors simultaneously; no
Shor nine-qubit code, complex amplitudes, or threshold theorem is included.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option linter.unusedSimpArgs false

open Matrix
open scoped BigOperators

namespace QecReproduction

namespace PhaseFlipCircuit

open ThreeQubitCodeCorrection

noncomputable def s2 : ℝ := 1 / Real.sqrt 2

noncomputable def H2 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![s2, s2; s2, -s2]

/-- Source contract for `QecReproduction.PhaseFlipCircuit.s2_sq` with the stated hypotheses. -/
lemma s2_sq : s2 ^ 2 = 1 / 2 := by
  unfold s2
  rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]

/-- Source contract for `QecReproduction.PhaseFlipCircuit.s2_mul_self` with the stated hypotheses. -/
lemma s2_mul_self : s2 * s2 = 1 / 2 := by
  simpa [pow_two] using s2_sq

/-- Source contract for `QecReproduction.PhaseFlipCircuit.H2_transpose` with the stated hypotheses. -/
lemma H2_transpose : H2ᵀ = H2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [H2]

/-- Source contract for `QecReproduction.PhaseFlipCircuit.H2_mul_self` with the stated hypotheses. -/
lemma H2_mul_self : H2 * H2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [H2, Matrix.mul_apply, Fin.sum_univ_two, s2_mul_self] <;> norm_num

/-- Source contract for `QecReproduction.PhaseFlipCircuit.H2_transpose_mul_self` with the stated hypotheses. -/
lemma H2_transpose_mul_self : H2ᵀ * H2 = 1 := by
  rw [H2_transpose, H2_mul_self]

def Xq : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
def Zq : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

/-- Source contract for `QecReproduction.PhaseFlipCircuit.H2_Zq` with the stated hypotheses. -/
lemma H2_Zq : H2 * Zq = Xq * H2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [H2, Xq, Zq, Matrix.mul_apply, Fin.sum_univ_two]

/-- Source contract for `QecReproduction.PhaseFlipCircuit.H2_Xq` with the stated hypotheses. -/
lemma H2_Xq : H2 * Xq = Zq * H2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [H2, Xq, Zq, Matrix.mul_apply, Fin.sum_univ_two]

end PhaseFlipCircuit

end QecReproduction

namespace QecReproduction
namespace PhaseFlipCircuit
open ThreeQubitCodeCorrection

noncomputable def h3s : ℝ := s2 * s2 * s2

/-- Source contract for `QecReproduction.PhaseFlipCircuit.h3s_sq` with the stated hypotheses. -/
lemma h3s_sq : h3s * h3s = 1 / 8 := by
  unfold h3s
  rw [show (s2 * s2 * s2) * (s2 * s2 * s2) =
      (s2 * s2) * (s2 * s2) * (s2 * s2) by ring]
  rw [s2_mul_self]
  norm_num

noncomputable def H3 : Matrix (Fin 8) (Fin 8) ℝ :=
  !![h3s, h3s, h3s, h3s, h3s, h3s, h3s, h3s;
     h3s, -h3s, h3s, -h3s, h3s, -h3s, h3s, -h3s;
     h3s, h3s, -h3s, -h3s, h3s, h3s, -h3s, -h3s;
     h3s, -h3s, -h3s, h3s, h3s, -h3s, -h3s, h3s;
     h3s, h3s, h3s, h3s, -h3s, -h3s, -h3s, -h3s;
     h3s, -h3s, h3s, -h3s, -h3s, h3s, -h3s, h3s;
     h3s, h3s, -h3s, -h3s, -h3s, -h3s, h3s, h3s;
     h3s, -h3s, -h3s, h3s, -h3s, h3s, h3s, -h3s]

/-- Source contract for `QecReproduction.PhaseFlipCircuit.H3_transpose` with the stated hypotheses. -/
lemma H3_transpose : H3ᵀ = H3 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [H3]

/-- Source contract for `QecReproduction.PhaseFlipCircuit.H3_mul_self` with the stated hypotheses. -/
lemma H3_mul_self : H3 * H3 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [H3, Matrix.mul_apply, Fin.sum_univ_eight, h3s_sq] <;> norm_num

/-- Source contract for `QecReproduction.PhaseFlipCircuit.H3_transpose_mul_self` with the stated hypotheses. -/
lemma H3_transpose_mul_self : H3ᵀ * H3 = 1 := by
  rw [H3_transpose, H3_mul_self]

end PhaseFlipCircuit
end QecReproduction

namespace QecReproduction
namespace PhaseFlipCircuit
open ThreeQubitCodeCorrection

abbrev Z1_3 : CodeMat := ThreeQubitCodeCorrection.Z1
abbrev Z2_3 : CodeMat := ThreeQubitCodeCorrection.Z2
abbrev Z3_3 : CodeMat := ThreeQubitCodeCorrection.Z3

def Zerr : Fin 4 → CodeMat := ![1, Z1_3, Z2_3, Z3_3]

/-- Source contract for `QecReproduction.PhaseFlipCircuit.H3_Zerr_H3` with the stated hypotheses. -/
theorem H3_Zerr_H3 (i : Fin 4) : H3 * Zerr i * H3 = errOp i := by
  fin_cases i <;>
  ext a b <;> fin_cases a <;> fin_cases b <;>
  simp [H3, Zerr, errOp, Z1_3, Z2_3, Z3_3,
    ThreeQubitCodeCorrection.Z1, ThreeQubitCodeCorrection.Z2,
    ThreeQubitCodeCorrection.Z3, X1, X2, X3,
    Matrix.mul_apply, Matrix.vecMul_diagonal, Matrix.diagonal_apply, Fin.sum_univ_eight, h3s_sq] <;>
  norm_num

end PhaseFlipCircuit
end QecReproduction
