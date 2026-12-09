module

/-
# A finite single-fault syndrome-extraction gadget

This is a deliberately small Boolean model of one two-qubit `ZZ` stabilizer
measured with a two-ancilla repetition "cat" state.  The cat state is prepared
with both ancillas equal; the two CNOT-derived measurement bits are

`m1 = data0 xor cat` and `m2 = data1 xor cat`.

The data are assumed to be in the two-qubit repetition-code space
`data 0 = data 1` (the even-parity subspace whose `ZZ` parity is protected).
That is the setting in which the two ideal ancilla readouts agree.  A single
fault may flip one data bit, flip the cat preparation, fail one CNOT
(equivalently flip one ancilla readout), or flip one measurement bit.  The
model is finite and exhaustively checked.

The unrestricted statement for arbitrary data is **false**: on odd-parity data
one data flip (or one ancilla/CNOT fault) can leave the two readouts equal while
changing the measured parity.  Explicit counterexamples are recorded below.

For two faults, the literal statement "the two readouts agree and the measured
parity differs from the original code-state `ZZ` parity" is impossible: equal
readouts force measured parity `false`, while a code state also has `ZZ` parity
`false`.  This no-go is recorded below.  Two faults can nevertheless fail
silently in two precise ways:

* a weight-two logical `X` (one data flip on each data bit) preserves both the
  code space and the `ZZ` syndrome but flips the logical value; and
* a data flip plus a CNOT/measurement fault can leave the two readouts equal
  while making the measured syndrome wrong for the data actually present (the
  post-data-fault parity).

Thus this gadget has **one-fault** syndrome-extraction tolerance in this finite
model, not distance-two or full Shor9 fault tolerance.  This is **not** a full
Shor9 circuit, does not model a verified cat state, and makes no threshold or
gate-level claim.
-/

public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option linter.unusedSimpArgs false

namespace QecReproduction
namespace FTGadget

/-- A single fault class in the Boolean gadget. -/
inductive Fault
  | none
  | data0
  | data1
  | catPrep
  | cnot0
  | cnot1
  | meas0
  | meas1
  -- Fintype is intentionally not derived: no proof below uses it, and the
  -- generated enumList/Finset construction is the source of the 4.35 build
  -- failure.  The finite case analysis below uses `cases`, not `Fintype`.
  deriving DecidableEq, Repr

/-- The two ancilla measurement bits. -/
structure Outcome where
  m1 : Bool
  m2 : Bool
  deriving DecidableEq, Repr

/-- The true `ZZ` parity of the two data bits. -/
def trueParity (data : Fin 2 → Bool) : Bool :=
  Bool.xor (data 0) (data 1)

/-- The parity reconstructed from the two ancilla bits. -/
def measuredParity (o : Outcome) : Bool :=
  Bool.xor o.m1 o.m2

/-- Apply one fault and return the two measured ancilla bits. -/
def run (data : Fin 2 → Bool) (fault : Fault) : Outcome :=
  let d0 := if fault = Fault.data0 then !(data 0) else data 0
  let d1 := if fault = Fault.data1 then !(data 1) else data 1
  let cat := if fault = Fault.catPrep then true else false
  let m1 := Bool.xor d0 cat
  let m2 := Bool.xor d1 cat
  let m1 := if fault = Fault.cnot0 ∨ fault = Fault.meas0 then !m1 else m1
  let m2 := if fault = Fault.cnot1 ∨ fault = Fault.meas1 then !m2 else m2
  { m1 := m1, m2 := m2 }

/-- The two-qubit repetition-code space: the even-parity subspace. -/
def code_state (data : Fin 2 → Bool) : Prop :=
  data 0 = data 1

/-- A logical `Z` representative on the repetition code.  It is unchanged by
the `ZZ` stabilizer but flipped by a weight-two logical `X`. -/
def logicalValue (data : Fin 2 → Bool) : Bool :=
  data 0

/-- Apply one data-bit fault. -/
def applyDataFault (data : Fin 2 → Bool) (fault : Fault) : Fin 2 → Bool :=
  fun i => if i.val = 0 then
    (if fault = Fault.data0 then !(data i) else data i)
  else
    (if fault = Fault.data1 then !(data i) else data i)

/-- The cat-preparation toggle contributed by one fault. -/
def catFault (fault : Fault) : Bool :=
  if fault = Fault.catPrep then true else false

/-- Whether a fault flips the first ancilla readout. -/
def flipM1 (fault : Fault) : Bool :=
  fault = Fault.cnot0 ∨ fault = Fault.meas0

/-- Whether a fault flips the second ancilla readout. -/
def flipM2 (fault : Fault) : Bool :=
  fault = Fault.cnot1 ∨ fault = Fault.meas1

/-- Apply two faults and return the two measured ancilla bits.  Data and cat
faults are applied before the readout; CNOT/measurement faults flip the
corresponding readout.  With the second fault `Fault.none` this agrees with
`run`. -/
def runTwo (data : Fin 2 → Bool) (f1 f2 : Fault) : Outcome :=
  let d := applyDataFault (applyDataFault data f1) f2
  let cat := Bool.xor (catFault f1) (catFault f2)
  let m1 := Bool.xor (Bool.xor (Bool.xor (d 0) cat) (flipM1 f1)) (flipM1 f2)
  let m2 := Bool.xor (Bool.xor (Bool.xor (d 1) cat) (flipM2 f1)) (flipM2 f2)
  { m1 := m1, m2 := m2 }

/-- A concrete odd-parity data word, used only for the scope counterexamples. -/
def oddData : Fin 2 → Bool := fun i => if i.val = 0 then false else true

/-- On the repetition-code space, a single fault is either visible as a
disagreement of the two ancilla bits, or leaves the measured parity equal to the
true parity. -/
theorem code_state_single_fault_detected_or_correct
    (data : Fin 2 → Bool) (hcode : data 0 = data 1) (fault : Fault) :
    let o := run data fault
    o.m1 ≠ o.m2 ∨ measuredParity o = trueParity data := by
  have h1 : data 1 = data 0 := hcode.symm
  cases h : data 0 <;> cases fault <;>
    simp [run, measuredParity, trueParity, h, h1]

/-- The requested theorem name, with the repetition-code hypothesis that makes
the claim true.  The unrestricted version is false; see the counterexamples
below. -/
theorem single_fault_detected_or_correct
    (data : Fin 2 → Bool) (hcode : data 0 = data 1) (fault : Fault) :
    let o := run data fault
    o.m1 ≠ o.m2 ∨ measuredParity o = trueParity data :=
  code_state_single_fault_detected_or_correct data hcode fault

/-- If the two ancilla bits agree on the repetition-code space, their parity is
the true `ZZ` parity even under one fault. -/
theorem code_state_single_fault_no_silent_wrong
    (data : Fin 2 → Bool) (hcode : data 0 = data 1) (fault : Fault) :
    (run data fault).m1 = (run data fault).m2 →
      measuredParity (run data fault) = trueParity data := by
  have h1 : data 1 = data 0 := hcode.symm
  cases h : data 0 <;> cases fault <;>
    simp [run, measuredParity, trueParity, h, h1]

/-- The fault-free gadget measures the exact `ZZ` parity, for every data word. -/
theorem no_fault_parity (data : Fin 2 → Bool) :
    measuredParity (run data Fault.none) = trueParity data := by
  cases h : data 0 <;> cases h1 : data 1 <;>
    simp [run, measuredParity, trueParity, h, h1]

/-- Scope counterexample: on odd-parity data, a single data-bit flip can leave
the two ancilla readouts equal while producing the wrong measured parity. -/
theorem odd_parity_data_fault_silent :
    let o := run oddData Fault.data0
    o.m1 = o.m2 ∧ measuredParity o ≠ trueParity oddData := by
  decide

/-- Scope counterexample: on odd-parity data, one failed CNOT can likewise leave
the two ancilla readouts equal while producing the wrong measured parity. -/
theorem odd_parity_cnot_fault_silent :
    let o := run oddData Fault.cnot0
    o.m1 = o.m2 ∧ measuredParity o ≠ trueParity oddData := by
  decide

/-- Two faults can leave the two ancilla readouts equal while giving the wrong
syndrome for the data after the data fault.  Here the data starts in the code
space, then a data flip and a failed first CNOT cancel in the two readouts. -/
theorem two_faults_silent_wrong :
    ∃ (data : Fin 2 → Bool) (f1 f2 : Fault),
      code_state data ∧
      let o := runTwo data f1 f2
      let d := applyDataFault (applyDataFault data f1) f2
      o.m1 = o.m2 ∧ measuredParity o ≠ trueParity d := by
  refine ⟨fun _ => false, Fault.data0, Fault.cnot0, ?_, ?_⟩
  · rfl
  · decide

/-- Two data flips implement a weight-two logical `X`: the code space and the
`ZZ` syndrome are unchanged, but the logical value is flipped.  This is a silent
logical error not visible to this one-stabilizer gadget. -/
theorem two_faults_silent_logical_error :
    ∃ (data : Fin 2 → Bool) (f1 f2 : Fault),
      code_state data ∧
      let o := runTwo data f1 f2
      let d := applyDataFault (applyDataFault data f1) f2
      o.m1 = o.m2 ∧ measuredParity o = trueParity data ∧
      logicalValue d ≠ logicalValue data := by
  refine ⟨fun _ => true, Fault.data0, Fault.data1, ?_, ?_⟩
  · rfl
  · decide

/-- No-go for the literal two-fault statement against the *original* code-state
`ZZ` parity: if the two readouts agree, the measured parity is `false`, and a
code state also has `ZZ` parity `false`.  The meaningful two-fault failures are
the post-data-fault syndrome error and the weight-two logical `X` above. -/
theorem code_state_two_fault_equal_parity
    (data : Fin 2 → Bool) (hcode : code_state data) (f1 f2 : Fault)
    (h : (runTwo data f1 f2).m1 = (runTwo data f1 f2).m2) :
    measuredParity (runTwo data f1 f2) = trueParity data := by
  have ht : trueParity data = false := by
    unfold trueParity
    rw [hcode]
    exact Bool.xor_self _
  unfold measuredParity
  rw [h]
  simp [ht]

/-- The two-fault runner specializes to the one-fault runner when the second
fault is `none`. -/
theorem runTwo_none (data : Fin 2 → Bool) (fault : Fault) :
    runTwo data fault Fault.none = run data fault := by
  cases fault <;> cases h0 : data 0 <;> cases h1 : data 1 <;>
    simp [runTwo, run, applyDataFault, catFault, flipM1, flipM2, h0, h1]

end FTGadget
end QecReproduction
