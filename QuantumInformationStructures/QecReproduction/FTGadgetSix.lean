module

/-
# Six-qubit Boolean syndrome gadget

This file extends the two-qubit toy in `FTGadget.lean` to the six data bits of
one weight-six Shor9 `Z` generator.  It is still a Boolean/Pauli-level model:
there is no state-vector or circuit simulation.

The two ancilla readouts are ideal cat-state parities of the two groups of
three data bits.  The model includes one data-bit flip, cat-preparation flip,
one failed CNOT/ancilla readout, or one measurement flip.  On the even-parity
six-bit subspace one fault is either visible as `m1 ≠ m2`, or leaves the
measured parity equal to the true parity.  The unrestricted arbitrary-data
statement is false; a scope counterexample is recorded below.

For the two-fault boundary, `runTwo` applies both faults before and after the
readout.  A data flip plus a failed first CNOT can cancel in the two ancilla
bits: the readouts agree and give the old parity, while the data word has been
changed.  This is a silent logical error, so the fault-tolerance order of this
finite gadget remains one.
-/

public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option linter.unusedSimpArgs false

namespace QecReproduction
namespace FTGadgetSix

/-- A single fault class in the six-bit Boolean gadget. -/
inductive Fault
  | none
  | data0 | data1 | data2 | data3 | data4 | data5
  | catPrep
  | cnot0 | cnot1 | cnot2 | cnot3 | cnot4 | cnot5
  | meas0 | meas1
  deriving DecidableEq, Repr

/-- The two ancilla measurement bits. -/
structure Outcome where
  m1 : Bool
  m2 : Bool
  deriving DecidableEq, Repr

/-- Parity of three bits. -/
def parity3 (a b c : Bool) : Bool :=
  Bool.xor (Bool.xor a b) c

/-- The true parity of the six data bits. -/
def trueParity (data : Fin 6 → Bool) : Bool :=
  Bool.xor (parity3 (data 0) (data 1) (data 2))
    (parity3 (data 3) (data 4) (data 5))

/-- The parity reconstructed from the two ancilla bits. -/
def measuredParity (o : Outcome) : Bool :=
  Bool.xor o.m1 o.m2

/-- The six-bit even-parity code space. -/
def code_state (data : Fin 6 → Bool) : Prop :=
  trueParity data = false

/-- The bit mask contributed by one data fault. -/
def dataFaultMask (fault : Fault) (i : Fin 6) : Bool :=
  if fault = Fault.data0 then decide (i = 0)
  else if fault = Fault.data1 then decide (i = 1)
  else if fault = Fault.data2 then decide (i = 2)
  else if fault = Fault.data3 then decide (i = 3)
  else if fault = Fault.data4 then decide (i = 4)
  else if fault = Fault.data5 then decide (i = 5)
  else false

/-- The cat-preparation flip. -/
def catFault (fault : Fault) : Bool :=
  decide (fault = Fault.catPrep)

/-- Whether the fault flips the first ancilla readout. -/
def flipM1 (fault : Fault) : Bool :=
  decide (fault = Fault.cnot0 ∨ fault = Fault.cnot1 ∨
    fault = Fault.cnot2 ∨ fault = Fault.meas0)

/-- Whether the fault flips the second ancilla readout. -/
def flipM2 (fault : Fault) : Bool :=
  decide (fault = Fault.cnot3 ∨ fault = Fault.cnot4 ∨
    fault = Fault.cnot5 ∨ fault = Fault.meas1)

/-- Apply one fault and return the two measured ancilla bits. -/
def run (data : Fin 6 → Bool) (fault : Fault) : Outcome :=
  let d : Fin 6 → Bool :=
    fun i => Bool.xor (data i) (dataFaultMask fault i)
  let cat := catFault fault
  let m1 := Bool.xor (parity3 (d 0) (d 1) (d 2)) cat
  let m2 := Bool.xor (parity3 (d 3) (d 4) (d 5)) cat
  { m1 := Bool.xor m1 (flipM1 fault)
    m2 := Bool.xor m2 (flipM2 fault) }

/-- A concrete odd-parity word, used only for the scope counterexample. -/
def oddData : Fin 6 → Bool := fun i => decide (i = 0)

/-- If the total parity is even, the two three-bit half-parities agree. -/
lemma half_parities_eq_of_even (data : Fin 6 → Bool)
    (hcode : trueParity data = false) :
    parity3 (data 0) (data 1) (data 2) =
      parity3 (data 3) (data 4) (data 5) := by
  have h : Bool.xor (parity3 (data 0) (data 1) (data 2))
      (parity3 (data 3) (data 4) (data 5)) = false := by
    simpa [trueParity] using hcode
  have hfalse : Bool.xor (parity3 (data 3) (data 4) (data 5))
      (parity3 (data 3) (data 4) (data 5)) = false := by
    simp
  rw [← hfalse] at h
  exact Bool.xor_left_inj.mp h

/-- Flipping one bit changes its three-bit parity. -/
lemma parity3_flip_left (a b c : Bool) :
    parity3 (!a) b c ≠ parity3 a b c := by
  cases a <;> cases b <;> cases c <;> decide

lemma parity3_flip_mid (a b c : Bool) :
    parity3 a (!b) c ≠ parity3 a b c := by
  cases a <;> cases b <;> cases c <;> decide

lemma parity3_flip_right (a b c : Bool) :
    parity3 a b (!c) ≠ parity3 a b c := by
  cases a <;> cases b <;> cases c <;> decide

lemma not_xor_not (a b : Bool) :
    Bool.xor (!a) (!b) = Bool.xor a b := by
  cases a <;> cases b <;> rfl

lemma not_ne_self (b : Bool) : (!b) ≠ b := by
  cases b <;> decide

/-- On the even-parity six-bit code space, a single fault is either detected
by disagreement of the two ancilla readouts, or leaves the measured parity
equal to the original true parity. -/
theorem six_single_fault_detected_or_correct
    (data : Fin 6 → Bool) (fault : Fault) (hcode : trueParity data = false) :
    let o := run data fault
    o.m1 ≠ o.m2 ∨ measuredParity o = trueParity data := by
  have hpar := half_parities_eq_of_even data hcode
  cases fault
  · -- none
    right
    have h1 : (run data Fault.none).m1 =
        parity3 (data 0) (data 1) (data 2) := by
      simp [run, dataFaultMask, catFault, flipM1, flipM2, parity3]
    have h2 : (run data Fault.none).m2 =
        parity3 (data 3) (data 4) (data 5) := by
      simp [run, dataFaultMask, catFault, flipM1, flipM2, parity3]
    simp [measuredParity, trueParity, h1, h2]
  · -- data0
    left
    have h1 : (run data Fault.data0).m1 =
        parity3 (!(data 0)) (data 1) (data 2) := by
      simp [run, dataFaultMask, catFault, flipM1, flipM2, parity3]
    have h2 : (run data Fault.data0).m2 =
        parity3 (data 3) (data 4) (data 5) := by
      simp [run, dataFaultMask, catFault, flipM1, flipM2, parity3]
    rw [h1, h2, ← hpar]
    exact parity3_flip_left _ _ _
  · -- data1
    left
    have h1 : (run data Fault.data1).m1 =
        parity3 (data 0) (!(data 1)) (data 2) := by
      simp [run, dataFaultMask, catFault, flipM1, flipM2, parity3]
    have h2 : (run data Fault.data1).m2 =
        parity3 (data 3) (data 4) (data 5) := by
      simp [run, dataFaultMask, catFault, flipM1, flipM2, parity3]
    rw [h1, h2, ← hpar]
    exact parity3_flip_mid _ _ _
  · -- data2
    left
    have h1 : (run data Fault.data2).m1 =
        parity3 (data 0) (data 1) (!(data 2)) := by
      simp [run, dataFaultMask, catFault, flipM1, flipM2, parity3]
    have h2 : (run data Fault.data2).m2 =
        parity3 (data 3) (data 4) (data 5) := by
      simp [run, dataFaultMask, catFault, flipM1, flipM2, parity3]
    rw [h1, h2, ← hpar]
    exact parity3_flip_right _ _ _
  · -- data3
    left
    have h1 : (run data Fault.data3).m1 =
        parity3 (data 0) (data 1) (data 2) := by
      simp [run, dataFaultMask, catFault, flipM1, flipM2, parity3]
    have h2 : (run data Fault.data3).m2 =
        parity3 (!(data 3)) (data 4) (data 5) := by
      simp [run, dataFaultMask, catFault, flipM1, flipM2, parity3]
    rw [h1, h2, hpar]
    exact (parity3_flip_left _ _ _).symm
  · -- data4
    left
    have h1 : (run data Fault.data4).m1 =
        parity3 (data 0) (data 1) (data 2) := by
      simp [run, dataFaultMask, catFault, flipM1, flipM2, parity3]
    have h2 : (run data Fault.data4).m2 =
        parity3 (data 3) (!(data 4)) (data 5) := by
      simp [run, dataFaultMask, catFault, flipM1, flipM2, parity3]
    rw [h1, h2, hpar]
    exact (parity3_flip_mid _ _ _).symm
  · -- data5
    left
    have h1 : (run data Fault.data5).m1 =
        parity3 (data 0) (data 1) (data 2) := by
      simp [run, dataFaultMask, catFault, flipM1, flipM2, parity3]
    have h2 : (run data Fault.data5).m2 =
        parity3 (data 3) (data 4) (!(data 5)) := by
      simp [run, dataFaultMask, catFault, flipM1, flipM2, parity3]
    rw [h1, h2, hpar]
    exact (parity3_flip_right _ _ _).symm
  · -- catPrep
    right
    have h1 : (run data Fault.catPrep).m1 =
        !(parity3 (data 0) (data 1) (data 2)) := by
      simp [run, dataFaultMask, catFault, flipM1, flipM2, parity3]
    have h2 : (run data Fault.catPrep).m2 =
        !(parity3 (data 3) (data 4) (data 5)) := by
      simp [run, dataFaultMask, catFault, flipM1, flipM2, parity3]
    simp [measuredParity, trueParity, h1, h2, not_xor_not]
  · -- cnot0
    left
    have h1 : (run data Fault.cnot0).m1 =
        !(parity3 (data 0) (data 1) (data 2)) := by
      simp [run, dataFaultMask, catFault, flipM1, flipM2, parity3]
    have h2 : (run data Fault.cnot0).m2 =
        parity3 (data 3) (data 4) (data 5) := by
      simp [run, dataFaultMask, catFault, flipM1, flipM2, parity3]
    rw [h1, h2, ← hpar]
    exact not_ne_self _
  · -- cnot1
    left
    have h1 : (run data Fault.cnot1).m1 =
        !(parity3 (data 0) (data 1) (data 2)) := by
      simp [run, dataFaultMask, catFault, flipM1, flipM2, parity3]
    have h2 : (run data Fault.cnot1).m2 =
        parity3 (data 3) (data 4) (data 5) := by
      simp [run, dataFaultMask, catFault, flipM1, flipM2, parity3]
    rw [h1, h2, ← hpar]
    exact not_ne_self _
  · -- cnot2
    left
    have h1 : (run data Fault.cnot2).m1 =
        !(parity3 (data 0) (data 1) (data 2)) := by
      simp [run, dataFaultMask, catFault, flipM1, flipM2, parity3]
    have h2 : (run data Fault.cnot2).m2 =
        parity3 (data 3) (data 4) (data 5) := by
      simp [run, dataFaultMask, catFault, flipM1, flipM2, parity3]
    rw [h1, h2, ← hpar]
    exact not_ne_self _
  · -- cnot3
    left
    have h1 : (run data Fault.cnot3).m1 =
        parity3 (data 0) (data 1) (data 2) := by
      simp [run, dataFaultMask, catFault, flipM1, flipM2, parity3]
    have h2 : (run data Fault.cnot3).m2 =
        !(parity3 (data 3) (data 4) (data 5)) := by
      simp [run, dataFaultMask, catFault, flipM1, flipM2, parity3]
    rw [h1, h2, hpar]
    exact (not_ne_self _).symm
  · -- cnot4
    left
    have h1 : (run data Fault.cnot4).m1 =
        parity3 (data 0) (data 1) (data 2) := by
      simp [run, dataFaultMask, catFault, flipM1, flipM2, parity3]
    have h2 : (run data Fault.cnot4).m2 =
        !(parity3 (data 3) (data 4) (data 5)) := by
      simp [run, dataFaultMask, catFault, flipM1, flipM2, parity3]
    rw [h1, h2, hpar]
    exact (not_ne_self _).symm
  · -- cnot5
    left
    have h1 : (run data Fault.cnot5).m1 =
        parity3 (data 0) (data 1) (data 2) := by
      simp [run, dataFaultMask, catFault, flipM1, flipM2, parity3]
    have h2 : (run data Fault.cnot5).m2 =
        !(parity3 (data 3) (data 4) (data 5)) := by
      simp [run, dataFaultMask, catFault, flipM1, flipM2, parity3]
    rw [h1, h2, hpar]
    exact (not_ne_self _).symm
  · -- meas0
    left
    have h1 : (run data Fault.meas0).m1 =
        !(parity3 (data 0) (data 1) (data 2)) := by
      simp [run, dataFaultMask, catFault, flipM1, flipM2, parity3]
    have h2 : (run data Fault.meas0).m2 =
        parity3 (data 3) (data 4) (data 5) := by
      simp [run, dataFaultMask, catFault, flipM1, flipM2, parity3]
    rw [h1, h2, ← hpar]
    exact not_ne_self _
  · -- meas1
    left
    have h1 : (run data Fault.meas1).m1 =
        parity3 (data 0) (data 1) (data 2) := by
      simp [run, dataFaultMask, catFault, flipM1, flipM2, parity3]
    have h2 : (run data Fault.meas1).m2 =
        !(parity3 (data 3) (data 4) (data 5)) := by
      simp [run, dataFaultMask, catFault, flipM1, flipM2, parity3]
    rw [h1, h2, hpar]
    exact (not_ne_self _).symm

/-- Scope counterexample: on odd-parity data a single data flip can leave the
two readouts equal while changing the measured parity. -/
theorem odd_parity_data_fault_silent :
    let o := run oddData Fault.data0
    o.m1 = o.m2 ∧ measuredParity o ≠ trueParity oddData := by
  decide


/-- Apply a data fault to the six data bits. -/
def applyDataFault (data : Fin 6 → Bool) (fault : Fault) : Fin 6 → Bool :=
  fun i => Bool.xor (data i) (dataFaultMask fault i)

/-- Apply two faults.  Data and cat faults are applied before the readout;
CNOT/measurement faults flip the corresponding ancilla bit. -/
def runTwo (data : Fin 6 → Bool) (f1 f2 : Fault) : Outcome :=
  let d : Fin 6 → Bool := fun i =>
    Bool.xor (Bool.xor (data i) (dataFaultMask f1 i)) (dataFaultMask f2 i)
  let cat := Bool.xor (catFault f1) (catFault f2)
  let m1 := Bool.xor (parity3 (d 0) (d 1) (d 2)) cat
  let m2 := Bool.xor (parity3 (d 3) (d 4) (d 5)) cat
  { m1 := Bool.xor (Bool.xor m1 (flipM1 f1)) (flipM1 f2)
    m2 := Bool.xor (Bool.xor m2 (flipM2 f1)) (flipM2 f2) }

/-- A Boolean representative of the logical value. -/
def logicalValue (data : Fin 6 → Bool) : Bool := data 0

/-- The two-fault runner specializes to `run` when the second fault is `none`. -/
theorem runTwo_none (data : Fin 6 → Bool) (fault : Fault) :
    runTwo data fault Fault.none = run data fault := by
  cases fault <;>
    simp [runTwo, run, applyDataFault, dataFaultMask, catFault, flipM1, flipM2,
      parity3]

/-- Two faults can leave the two readouts equal and the measured parity equal
to the original code-space parity, while the actual data word has been changed.
This is a silent logical error, so the finite gadget has one-fault tolerance,
not distance-two fault tolerance. -/
theorem six_two_faults_silent_logical_error :
    ∃ (data : Fin 6 → Bool) (f1 f2 : Fault),
      trueParity data = false ∧
      let d := applyDataFault (applyDataFault data f1) f2
      let o := runTwo data f1 f2
      o.m1 = o.m2 ∧
      measuredParity o = trueParity data ∧
      logicalValue d ≠ logicalValue data := by
  refine ⟨fun _ => false, Fault.data0, Fault.cnot0, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide

end FTGadgetSix
end QecReproduction
