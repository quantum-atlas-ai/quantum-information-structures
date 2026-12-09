module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic
public import QuantumInformationStructures.QecReproduction.PhaseFlipCircuit
public import QuantumInformationStructures.QecReproduction.EndToEndCorrection

/-!
# Phase-flip correction operator end-to-end

This file completes the operator-level phase-flip dual of the three-qubit
bit-flip code.  The Hadamard core in `PhaseFlipCircuit.lean` proves
`H3 * Zerr i * H3 = errOp i`; here we add:

* `phaseEnc0 = H3 enc0` and `phaseErrState i = Zerr i (H3 enc0)`;
* `phaseErr_conjugates_to_bitflip`: conjugating the phase-error state by `H3`
  gives the corresponding bit-flip error state `errOp i enc0`;
* `phaseCorrection i = H3 * errOp i * H3`, with
  `phaseCorrection_eq_Zerr : phaseCorrection i = Zerr i`;
* `phase_end_to_end_correction`: the conjugated correction operator returns the
  phase-encoded state to `phaseEnc0`;
* `phase_decode_reduces_to_bitflip_decode`: the existing Boolean extraction and
  decoding chain returns the same error index `i` after the Hadamard
  conjugation.

This is an encoding-state plus correction-operator theorem.  It does not give a
5-qubit circuit with Hadamard-conjugated CNOTs and measurements, nor a
measurement-basis transformation implemented at the gate level.  The
three-qubit code still cannot correct X and Z errors simultaneously; no Shor
nine-qubit code, complex amplitudes, continuous measurements, or threshold
theorem is included.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace QecReproduction
namespace PhaseFlipEndToEnd

open Matrix
open ThreeQubitCodeCorrection
open PhaseFlipCircuit
open SyndromeExtractionCircuit
open MeasurementNoiseTolerantCode
open EndToEndCorrection

noncomputable def phaseEnc0 : Fin 8 → ℝ := H3.mulVec enc0
noncomputable def phaseErrState (i : Fin 4) : Fin 8 → ℝ :=
  (Zerr i).mulVec phaseEnc0

/-- Source contract for `QecReproduction.PhaseFlipEndToEnd.mulVec_three` with the stated hypotheses. -/
lemma mulVec_three {n : Nat} (A B C : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) :
    A.mulVec (B.mulVec (C.mulVec v)) = (A * B * C).mulVec v := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Source contract for `QecReproduction.PhaseFlipEndToEnd.phaseErr_conjugates_to_bitflip` with the stated hypotheses. -/
theorem phaseErr_conjugates_to_bitflip (i : Fin 4) :
    H3.mulVec (phaseErrState i) = (errOp i).mulVec enc0 := by
  unfold phaseErrState phaseEnc0
  rw [mulVec_three, H3_Zerr_H3]

noncomputable def phaseCorrection (i : Fin 4) : Matrix (Fin 8) (Fin 8) ℝ :=
  H3 * errOp i * H3

/-- Source contract for `QecReproduction.PhaseFlipEndToEnd.phaseCorrection_eq_Zerr` with the stated hypotheses. -/
theorem phaseCorrection_eq_Zerr (i : Fin 4) : phaseCorrection i = Zerr i := by
  unfold phaseCorrection
  calc
    H3 * errOp i * H3 = H3 * (H3 * Zerr i * H3) * H3 := by rw [H3_Zerr_H3]
    _ = Zerr i := by
      rw [show H3 * (H3 * Zerr i * H3) * H3 =
          (H3 * H3) * Zerr i * (H3 * H3) by noncomm_ring]
      rw [H3_mul_self]
      simp

/-- Source contract for `QecReproduction.PhaseFlipEndToEnd.Zerr_sq` with the stated hypotheses. -/
lemma Zerr_sq (i : Fin 4) : Zerr i * Zerr i = (1 : Matrix (Fin 8) (Fin 8) ℝ) := by
  fin_cases i <;>
  ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [Zerr, Z1_3, Z2_3, Z3_3,
      ThreeQubitCodeCorrection.Z1, ThreeQubitCodeCorrection.Z2,
      ThreeQubitCodeCorrection.Z3, Matrix.mul_apply, Matrix.one_apply,
      Matrix.diagonal_apply]

/-- Source contract for `QecReproduction.PhaseFlipEndToEnd.phase_end_to_end_correction` with the stated hypotheses. -/
theorem phase_end_to_end_correction (i : Fin 4) :
    (phaseCorrection i).mulVec (phaseErrState i) = phaseEnc0 := by
  rw [phaseCorrection_eq_Zerr]
  unfold phaseErrState phaseEnc0
  rw [Matrix.mulVec_mulVec, Zerr_sq, Matrix.one_mulVec]

/-- Source contract for `QecReproduction.PhaseFlipEndToEnd.phase_decode_reduces_to_bitflip_decode` with the stated hypotheses. -/
theorem phase_decode_reduces_to_bitflip_decode (i : Fin 4) :
    decode (syndromeBits (extract (errorState i))) = i := by
  simpa [EndToEndCorrection.extractedSyndrome] using
    EndToEndCorrection.decode_extracted i

end PhaseFlipEndToEnd
end QecReproduction
