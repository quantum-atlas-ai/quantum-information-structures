module

/-
# A single ancillary X fault breaks the repetition-code extractor

This file records a concrete gate-level fault in the Boolean/Pauli-X model of
the three-qubit bit-flip code.  The five bits are `0,1,2` data and `3,4`
syndrome ancillas, with CNOT sequence

`cnot 0 3`, `cnot 1 3`, `cnot 1 4`, `cnot 2 4`.

The fault is `Xat 0 + Xat 3`: a data error on bit 0 together with an X fault on
ancilla 3 before both of its CNOTs.  The propagated Pauli vector is `Xat 0`, but
the extracted Boolean syndrome is `(true,true)`, whereas the true syndrome for
the data error is `(false,true)`.  The decoder therefore applies no correction
and leaves the nonzero data error `Xat3 0`, which is not a stabilizer.

This is a single-fault counterexample to naive fault tolerance, not a threshold
theorem.  It does not model amplitudes, Y errors, measurement noise, or a full
fault-tolerant gadget.
-/

public import QuantumInformationStructures.QecReproduction.SyndromeExtractionCircuit
public import QuantumInformationStructures.QecReproduction.ThreeQubitCodeCorrection
public import QuantumInformationStructures.QecReproduction.FaultTolerantCircuit

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

namespace QecReproduction
namespace SyndromeFaultCounterexample
open SyndromeExtractionCircuit
open MeasurementNoiseTolerantCode
open ThreeQubitCodeCorrection
open FaultTolerantCircuit

def Xat (q : Fin 5) : Fin 5 → ZMod 2 :=
  fun i => if i = q then 1 else 0

def propCNOT (c t : Fin 5) (p : Fin 5 → ZMod 2) : Fin 5 → ZMod 2 :=
  fun q => if q = t then p t + p c else p q

def propCircuit (p : Fin 5 → ZMod 2) : Fin 5 → ZMod 2 :=
  propCNOT 2 4 (propCNOT 1 4 (propCNOT 1 3 (propCNOT 0 3 p)))

def measuredSyndrome (p : Fin 5 → ZMod 2) : Bool × Bool :=
  (decide (p 3 = 0), decide (p 4 = 0))

def faultPauli : Fin 5 → ZMod 2 := Xat 0 + Xat 3
def ancilla3FaultState : State := ![true, false, false, true, false]

/-- Source contract for `QecReproduction.SyndromeFaultCounterexample.propCircuit_fault` with the stated hypotheses. -/
lemma propCircuit_fault : propCircuit faultPauli = Xat 0 := by
  decide

/-- Source contract for `QecReproduction.SyndromeFaultCounterexample.ancilla3_measured` with the stated hypotheses. -/
lemma ancilla3_measured :
    syndromeBits (extract ancilla3FaultState) =
      measuredSyndrome (propCircuit faultPauli) := by
  decide

/-- Source contract for `QecReproduction.SyndromeFaultCounterexample.ancilla3_fault_syndrome` with the stated hypotheses. -/
lemma ancilla3_fault_syndrome :
    syndromeBits (extract ancilla3FaultState) = (true, true) ∧
      trueSyndrome 1 = (false, true) := by
  decide

/-- Source contract for `QecReproduction.SyndromeFaultCounterexample.ancilla3_fault_decode` with the stated hypotheses. -/
lemma ancilla3_fault_decode :
    decode (syndromeBits (extract ancilla3FaultState)) = 0 := by
  decide

def Xat3 (q : Fin 3) : Fin 3 → ZMod 2 :=
  fun i => if i = q then 1 else 0

def dataErr (i : Fin 4) : Fin 3 → ZMod 2 :=
  if i = 0 then 0
  else if i = 1 then Xat3 0
  else if i = 2 then Xat3 1
  else Xat3 2

def faultResidual : Fin 3 → ZMod 2 :=
  dataErr 1 + dataErr (decode (syndromeBits (extract ancilla3FaultState)))

def one3 : Fin 3 → ZMod 2 := ![1, 1, 1]

def IsStabilizer (v : Fin 3 → ZMod 2) : Prop :=
  v = 0 ∨ v = one3

/-- Source contract for `QecReproduction.SyndromeFaultCounterexample.faultResidual_eq` with the stated hypotheses. -/
lemma faultResidual_eq : faultResidual = Xat3 0 := by
  decide

/-- Source contract for `QecReproduction.SyndromeFaultCounterexample.faultResidual_ne_zero` with the stated hypotheses. -/
lemma faultResidual_ne_zero : faultResidual ≠ 0 := by
  decide

/-- Source contract for `QecReproduction.SyndromeFaultCounterexample.faultResidual_not_stabilizer` with the stated hypotheses. -/
lemma faultResidual_not_stabilizer : ¬ IsStabilizer faultResidual := by
  rw [faultResidual_eq]
  intro h
  rcases h with h0 | h1
  · have h00 := congrFun h0 0
    simp [Xat3] at h00
  · have h01 := congrFun h1 1
    simp [Xat3, one3] at h01

/-- Source contract for `QecReproduction.SyndromeFaultCounterexample.single_ancilla_fault_breaks_repetition` with the stated hypotheses. -/
theorem single_ancilla_fault_breaks_repetition :
    syndromeBits (extract ancilla3FaultState) ≠ trueSyndrome 1 ∧
      faultResidual ≠ 0 ∧ ¬ IsStabilizer faultResidual := by
  refine ⟨?_, ?_, ?_⟩
  · decide
  · exact faultResidual_ne_zero
  · exact faultResidual_not_stabilizer

end SyndromeFaultCounterexample
end QecReproduction
