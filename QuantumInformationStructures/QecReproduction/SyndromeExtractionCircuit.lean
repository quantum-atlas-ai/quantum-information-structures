module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic
public import QuantumInformationStructures.QecReproduction.MeasurementNoiseTolerantCode

/-!
# Functional syndrome-extraction circuit for the 3-qubit code

Five Boolean bits are used: bits 0,1,2 are data and bits 3,4 are the two
syndrome ancillas.  The CNOT sequence is

`cnot 0 3`, `cnot 1 3`, `cnot 1 4`, `cnot 2 4`,

so ancilla 3 holds the `Z1Z2` parity and ancilla 4 holds the `Z2Z3` parity.
`syndromeBits` flips the two parities into the Boolean convention of
`MeasurementNoiseTolerantCode.trueSyndrome` (`true` means `+1`, i.e. even
parity; `false` means `-1`, i.e. odd parity).

The file proves the no-error formula and that a single data `X` error produces
exactly `trueSyndrome 0..3`.  This is a Boolean functional model of the
extraction circuit: it does not model amplitudes or phases, does not simulate
the circuit as a unitary matrix, and does not cover measurement errors, two or
more data errors, fault-tolerant recovery, or a threshold theorem.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 0

namespace QecReproduction

namespace SyndromeExtractionCircuit

open MeasurementNoiseTolerantCode

abbrev State := Fin 5 → Bool

def cnotBit (i j : Fin 5) (s : State) : State :=
  fun k => if k = j then s j != s i else s k

def xBit (i : Fin 5) (s : State) : State :=
  fun k => if k = i then !s k else s k

def extract (s : State) : State :=
  cnotBit 2 4 (cnotBit 1 4 (cnotBit 1 3 (cnotBit 0 3 s)))

def dataState (d : Fin 3 → Bool) : State :=
  ![d 0, d 1, d 2, false, false]

def errorState : Fin 4 → State
  | 0 => ![false, false, false, false, false]
  | 1 => ![true, false, false, false, false]
  | 2 => ![false, true, false, false, false]
  | 3 => ![false, false, true, false, false]

def syndromeBits (s : State) : Bool × Bool := (!s 3, !s 4)

/-- Source contract for `QecReproduction.SyndromeExtractionCircuit.extract_data_syndrome` with the stated hypotheses. -/
theorem extract_data_syndrome (d : Fin 3 → Bool) :
    (extract (dataState d)) 3 = (d 0 != d 1) ∧
    (extract (dataState d)) 4 = (d 1 != d 2) := by
  cases h0 : d 0 <;> cases h1 : d 1 <;> cases h2 : d 2 <;>
    simp [dataState, extract, cnotBit, h0, h1, h2]

/-- A single data `X` error (index 0 means no error) yields the encoded
syndrome of `MeasurementNoiseTolerantCode.trueSyndrome`. -/
theorem extract_single_error_syndrome (i : Fin 4) :
    syndromeBits (extract (errorState i)) = trueSyndrome i := by
  fin_cases i <;> decide

end SyndromeExtractionCircuit

end QecReproduction
