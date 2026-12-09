module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic
public import QuantumInformationStructures.QecReproduction.SyndromeExtractionCircuit
public import QuantumInformationStructures.QecReproduction.MeasurementNoiseTolerantCode
public import QuantumInformationStructures.QecReproduction.ThreeQubitCodeCorrection

/-!
# End-to-end correction and the one-shot measurement counterexample

`extractedSyndrome i` is the Boolean syndrome produced by the extraction
circuit for a single data `X` fault (index 0 means no fault).  `decode_extracted`
shows that decoding it returns `i`, and `end_to_end_correction` composes
extraction, decoding, correction, and recovery back to `enc0`.

The file also formalizes an honest counterexample: for an `X1` fault the true
syndrome is `(false,true)`; flipping the second measured bit gives
`(false,false)=trueSyndrome 2`, so the decoder applies `X2` and the state is
`X2 (X1 enc0) ≠ enc0`.  This is why one-shot syndrome extraction is not
measurement-fault tolerant; `three_shot_measurement_repairs` records the
existing three-measurement/majority-vote repair.

This is still a Boolean functional model.  It covers single data `X` faults and
Boolean syndrome-bit flips only; there are no gate-level faults inside CNOTs,
no amplitudes or phases, no general measurement model, and no threshold theorem.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false

namespace QecReproduction

namespace EndToEndCorrection

open SyndromeExtractionCircuit
open MeasurementNoiseTolerantCode
open ThreeQubitCodeCorrection
open TolerantSyndromeExtraction

def extractedSyndrome (i : Fin 4) : Bool × Bool :=
  syndromeBits (extract (errorState i))

/-- Source contract for `QecReproduction.EndToEndCorrection.decode_extracted` with the stated hypotheses. -/
theorem decode_extracted (i : Fin 4) :
    decode (extractedSyndrome i) = i := by
  rw [extractedSyndrome, extract_single_error_syndrome, decode_trueSyndrome]

/-- Source contract for `QecReproduction.EndToEndCorrection.end_to_end_correction` with the stated hypotheses. -/
theorem end_to_end_correction (i : Fin 4) :
    (errOp (decode (extractedSyndrome i))).mulVec ((errOp i).mulVec enc0) = enc0 := by
  simpa [extractedSyndrome, extract_single_error_syndrome] using
    recover_of_trueSyndrome i

/-- For an `X1` fault the true syndrome is `(false, true)`.  Flipping the
second measured bit gives `(false, false)`, which is `trueSyndrome 2`. -/
def oneShotFaultSyndrome : Bool × Bool := (false, false)

/-- Source contract for `QecReproduction.EndToEndCorrection.oneShotFaultSyndrome_flipped` with the stated hypotheses. -/
theorem oneShotFaultSyndrome_flipped :
    oneShotFaultSyndrome = ((trueSyndrome 1).1, !(trueSyndrome 1).2) := rfl

/-- Source contract for `QecReproduction.EndToEndCorrection.oneShotFaultSyndrome_eq_two` with the stated hypotheses. -/
theorem oneShotFaultSyndrome_eq_two : oneShotFaultSyndrome = trueSyndrome 2 := rfl

/-- Source contract for `QecReproduction.EndToEndCorrection.one_shot_measurement_fault_breaks` with the stated hypotheses. -/
theorem one_shot_measurement_fault_breaks :
    (errOp (decode oneShotFaultSyndrome)).mulVec ((errOp 1).mulVec enc0) ≠ enc0 := by
  intro h
  have h6 := congrFun h 6
  simp [oneShotFaultSyndrome, decode, errOp, X1, X2, enc0, Matrix.mulVec,
    dotProduct, Fin.sum_univ_eight] at h6

/-- The three-measurement scheme repairs the one-shot measurement fault when
each syndrome bit has at most one wrong measurement. -/
theorem three_shot_measurement_repairs (i : Fin 4) (m1 m2 : Fin 3 → Bool)
    (h1 : AtMostOneError (trueSyndrome i).1 m1)
    (h2 : AtMostOneError (trueSyndrome i).2 m2) :
    (errOp (decode (tolerantSyndrome m1 m2))).mulVec
      ((errOp i).mulVec enc0) = enc0 :=
  measurement_noise_tolerant_recovery i m1 m2 h1 h2

end EndToEndCorrection

end QecReproduction
