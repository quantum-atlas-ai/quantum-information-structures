module

/-
# Five-qubit phase-syndrome circuit: decode and correction end-to-end

This file connects the ideal five-qubit double-syndrome extraction in
`PhaseSyndrome5.lean` to the operator-level phase-error correction in
`PhaseFlipEndToEnd.lean`.

The measured data parities are `(d1 xor d2, d2 xor d3)`.  The phase-code
decoder uses the complemented `trueSyndrome` convention, so the bridge is

`phaseMeasuredSyndrome i = toTrueSyndrome (measuredSyndrome ...)`.

The protocol represented here is:

* prepare the X-basis phase-encoded state `phaseEnc0`;
* extract the two data parities with the five-qubit circuit
  (`phaseExtract5_deterministic`);
* decode the complemented syndrome to the correction index;
* apply the phase correction `phaseCorrection i`, which is `Zerr i`;
* recover `phaseEnc0`.

This is an ideal measurement, state/operator-level result.  It does not model
gate-level faults, Hadamard-basis state preparation, measurement noise, the
full nine-qubit Shor code, or fault-tolerant thresholds.
-/

public import QuantumInformationStructures.QecReproduction.PhaseSyndrome5
public import QuantumInformationStructures.QecReproduction.PhaseFlipEndToEnd

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option linter.unusedSimpArgs false
open scoped BigOperators

namespace QecReproduction
namespace PhaseCircuitEndToEnd

open PhaseSyndrome5
open PhaseFlipEndToEnd
open MeasurementNoiseTolerantCode

/-- Complement the measured phase-code parities to the decoder's
`trueSyndrome` convention. -/
def phaseMeasuredSyndrome (i : Fin 4) : Bool × Bool :=
  toTrueSyndrome
    (measuredSyndrome (dOf i).d1 (dOf i).d2 (dOf i).d3)

/-- The five-qubit circuit deterministically produces the measured parities
for the single-Z-error pattern `dOf i`. -/
theorem phaseExtract5_measured_syndrome_deterministic (i : Fin 4) :
    probA5
      (phaseExtract5 (init5 (dOf i).d1 (dOf i).d2 (dOf i).d3))
      (measuredSyndrome (dOf i).d1 (dOf i).d2 (dOf i).d3).1
      (measuredSyndrome (dOf i).d1 (dOf i).d2 (dOf i).d3).2 = 1 := by
  simpa [measuredSyndrome] using
    (phaseExtract5_deterministic (dOf i).d1 (dOf i).d2 (dOf i).d3).1

/-- The complemented measured syndrome is exactly the decoder's table entry. -/
theorem phaseMeasuredSyndrome_eq_trueSyndrome (i : Fin 4) :
    phaseMeasuredSyndrome i = trueSyndrome i := by
  simpa [phaseMeasuredSyndrome] using phase_single_Z_syndrome i

/-- The measured syndrome decodes to the original error index. -/
theorem phase_measured_decode_eq (i : Fin 4) :
    decode (phaseMeasuredSyndrome i) = i := by
  simpa [phaseMeasuredSyndrome] using decode_phase_single_Z_syndrome i

/-- The same bridge with the complement written out explicitly.  Note that
`decode` is not applied directly to the raw measured pair: the phase-code
convention complements both measured parities first. -/
theorem phase_measured_decode_eq_raw (i : Fin 4) :
    decode (toTrueSyndrome
      (measuredSyndrome (dOf i).d1 (dOf i).d2 (dOf i).d3)) = i := by
  simpa [phaseMeasuredSyndrome] using phase_measured_decode_eq i

/-- The decoded correction acts on the phase-error state and restores the
encoded state.  This is the state/operator-level end-to-end theorem. -/
theorem phase_circuit_end_to_end (i : Fin 4) :
    (phaseCorrection i).mulVec (phaseErrState i) = phaseEnc0 :=
  phase_end_to_end_correction i

/-- The same end-to-end statement with the correction index coming from the
five-qubit measurement and decoder. -/
theorem phase_circuit_end_to_end_via_measurement (i : Fin 4) :
    (phaseCorrection (decode (phaseMeasuredSyndrome i))).mulVec
      (phaseErrState i) = phaseEnc0 := by
  rw [phase_measured_decode_eq i]
  exact phase_circuit_end_to_end i

end PhaseCircuitEndToEnd
end QecReproduction
