module

/-
# Three-ancilla cat-state verification gadget

This is a finite Boolean/Pauli-level model of a three-ancilla cat-state
syndrome-extraction gadget for the six data bits of one Shor9 `Z` generator.
It is not a state-vector or gate-level circuit.

The ideal cat state has all three ancillas equal (`a1 = a2 = a3 = catValue`);
we use the Boolean representative `catValue = false`.  Before coupling the
ancillas to the data, the verification step checks `a1 xor a2` and
`a2 xor a3`.  A single flipped ancilla makes at least one check true and the
attempt is discarded (`detected = true`).

After verification, ancilla `i` accumulates the parity of its two data bits:
group 0 uses `data 0, data 1`, group 1 uses `data 2, data 3`, and group 2 uses
`data 4, data 5`.  The three ancillas are then measured.  The final parity is
the XOR of the three measured bits, corrected by the known common cat value.

A single fault is one of: no fault; a flip of one of the six data bits; a
single-ancilla cat-preparation flip; one failed CNOT (flipping one ancilla's
accumulated data parity); or one measurement flip.  The pre-coupling
verification alone cannot see data, CNOT or measurement faults: a data flip can
change the final parity with `verifyOnly = false`.  Therefore the model's
`detected` flag is the OR of the pre-coupling verification and the final parity
check.  The counterexample `data_fault_verify_only_counterexample` records the
literal pre-coupling-only gap; the corrected definition makes the requested
single-fault statement true.

The result is ideal X-only Boolean syndrome algebra, not a full Shor9 circuit,
decoder, distance-two gadget, or threshold theorem.
-/

public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option linter.unusedSimpArgs false

namespace QecReproduction
namespace FTGadgetCat

/-- One fault in the three-ancilla gadget. -/
inductive Fault
  | none
  | data0 | data1 | data2 | data3 | data4 | data5
  | cat0 | cat1 | cat2
  | cnot0 | cnot1 | cnot2 | cnot3 | cnot4 | cnot5
  | meas0 | meas1 | meas2
  deriving DecidableEq, Repr

/-- The three measured ancilla bits. -/
structure Outcome where
  m1 : Bool
  m2 : Bool
  m3 : Bool
  deriving DecidableEq, Repr

/-- Common Boolean value of the ideal cat state.  The opposite common value
would cancel in the corrected final parity below. -/
def catValue : Bool := false

/-- Parity of three bits. -/
def parity3 (a b c : Bool) : Bool :=
  Bool.xor (Bool.xor a b) c

/-- The true parity of the six data bits. -/
def trueParity (data : Fin 6 → Bool) : Bool :=
  Bool.xor (parity3 (data 0) (data 1) (data 2))
    (parity3 (data 3) (data 4) (data 5))

/-- The bit mask of a data fault. -/
def dataFaultMask (fault : Fault) (i : Fin 6) : Bool :=
  if fault = Fault.data0 then decide (i = 0)
  else if fault = Fault.data1 then decide (i = 1)
  else if fault = Fault.data2 then decide (i = 2)
  else if fault = Fault.data3 then decide (i = 3)
  else if fault = Fault.data4 then decide (i = 4)
  else if fault = Fault.data5 then decide (i = 5)
  else false

/-- The single-ancilla flip caused by a cat-preparation fault. -/
def catFaultMask (fault : Fault) (i : Fin 3) : Bool :=
  if fault = Fault.cat0 then decide (i = 0)
  else if fault = Fault.cat1 then decide (i = 1)
  else if fault = Fault.cat2 then decide (i = 2)
  else false

/-- The ancilla whose accumulated parity is flipped by a failed CNOT. -/
def cnotFaultMask (fault : Fault) (i : Fin 3) : Bool :=
  if fault = Fault.cnot0 ∨ fault = Fault.cnot1 then decide (i = 0)
  else if fault = Fault.cnot2 ∨ fault = Fault.cnot3 then decide (i = 1)
  else if fault = Fault.cnot4 ∨ fault = Fault.cnot5 then decide (i = 2)
  else false

/-- The ancilla whose measured bit is flipped by a measurement fault. -/
def measFaultMask (fault : Fault) (i : Fin 3) : Bool :=
  if fault = Fault.meas0 then decide (i = 0)
  else if fault = Fault.meas1 then decide (i = 1)
  else if fault = Fault.meas2 then decide (i = 2)
  else false

/-- The three ancillas immediately after ideal cat preparation and one possible
cat fault. -/
def initialAncilla (fault : Fault) (i : Fin 3) : Bool :=
  Bool.xor catValue (catFaultMask fault i)

/-- The pre-coupling cat verification: either adjacent pair differs. -/
def verify (a : Fin 3 → Bool) : Bool :=
  Bool.xor (a 0) (a 1) || Bool.xor (a 1) (a 2)

/-- The pre-coupling verification flag alone. -/
def verifyOnly (fault : Fault) : Bool :=
  verify (initialAncilla fault)

/-- Apply one data-bit fault. -/
def applyDataFault (data : Fin 6 → Bool) (fault : Fault) : Fin 6 → Bool :=
  fun i => Bool.xor (data i) (dataFaultMask fault i)

/-- The two-bit group parity accumulated by one ancilla. -/
def groupParity (data : Fin 6 → Bool) (i : Fin 3) : Bool :=
  if i = 0 then Bool.xor (data 0) (data 1)
  else if i = 1 then Bool.xor (data 2) (data 3)
  else Bool.xor (data 4) (data 5)

/-- Run one fault through the ideal coupling and measurement model. -/
def run (data : Fin 6 → Bool) (fault : Fault) : Outcome :=
  let d := applyDataFault data fault
  let a := initialAncilla fault
  let m : Fin 3 → Bool := fun i =>
    Bool.xor (Bool.xor (Bool.xor (a i) (groupParity d i))
      (cnotFaultMask fault i)) (measFaultMask fault i)
  { m1 := m 0, m2 := m 1, m3 := m 2 }

/-- The XOR of the three measured ancilla bits. -/
def measuredXor (o : Outcome) : Bool :=
  Bool.xor (Bool.xor o.m1 o.m2) o.m3

/-- The final parity, correcting the known common cat value. -/
def finalParity (data : Fin 6 → Bool) (fault : Fault) : Bool :=
  Bool.xor (measuredXor (run data fault)) catValue

/-- The model's detection flag: pre-coupling cat verification OR a nontrivial
final parity.  The second disjunct is needed for data/CNOT/measurement faults;
see `data_fault_verify_only_counterexample`. -/
def detected (data : Fin 6 → Bool) (fault : Fault) : Bool :=
  verifyOnly fault || finalParity data fault

/-- The no-fault final parity is the true six-bit parity. -/
lemma finalParity_none (data : Fin 6 → Bool) :
    finalParity data Fault.none = trueParity data := by
  simp [finalParity, run, initialAncilla, catValue, catFaultMask,
    cnotFaultMask, measFaultMask, applyDataFault, dataFaultMask,
    groupParity, measuredXor, trueParity, parity3, Bool.xor_assoc,
    Bool.xor_left_comm, Bool.xor_comm]

/-- Every non-`none` single fault toggles the corrected final parity.  The six
data faults flip one data bit; the three cat faults flip one ancilla; the six
CNOT faults flip one accumulated parity; and the three measurement faults flip
one measured bit. -/
lemma finalParity_non_none (data : Fin 6 → Bool) (fault : Fault)
    (h : fault ≠ Fault.none) :
    finalParity data fault = !(trueParity data) := by
  cases fault <;>
    simp_all [finalParity, run, initialAncilla, catValue, catFaultMask,
      cnotFaultMask, measFaultMask, applyDataFault, dataFaultMask,
      groupParity, measuredXor, trueParity, parity3, Bool.xor_assoc,
      Bool.xor_left_comm, Bool.xor_comm]

/-- The three cat-preparation faults are detected already by the verification
step, before any data coupling. -/
lemma cat_prep_fault_detected (data : Fin 6 → Bool) (fault : Fault)
    (h : fault = Fault.cat0 ∨ fault = Fault.cat1 ∨ fault = Fault.cat2) :
    detected data fault = true := by
  rcases h with rfl | rfl | rfl <;>
    simp [detected, verifyOnly, verify, initialAncilla, catValue,
      catFaultMask]

/-- Semantic counterexample: the literal pre-coupling verification flag alone
does not detect a data fault, while that fault changes the final parity.  This
is why `detected` includes the final parity check. -/
theorem data_fault_verify_only_counterexample :
    let data : Fin 6 → Bool := fun _ => false
    let fault : Fault := Fault.data0
    verifyOnly fault = false ∧ finalParity data fault ≠ trueParity data := by
  decide

/-- Single-fault main theorem: on the even-parity six-bit code space, a single
fault is either detected (by pre-coupling verification or by a nontrivial final
parity), or the final parity is correct. -/
theorem cat_single_fault_detected_or_correct
    (data : Fin 6 → Bool) (fault : Fault) (hcode : trueParity data = false) :
    detected data fault = true ∨ finalParity data fault = trueParity data := by
  by_cases hnone : fault = Fault.none
  · subst fault
    right
    simpa [hcode] using finalParity_none data
  · left
    have hp : finalParity data fault = true := by
      rw [finalParity_non_none data fault hnone, hcode]
      simp
    simp [detected, hp]

end FTGadgetCat
end QecReproduction
