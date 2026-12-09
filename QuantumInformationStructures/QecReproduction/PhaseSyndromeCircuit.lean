module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic
public import QuantumInformationStructures.QecReproduction.PhaseFlipCircuit
public import QuantumInformationStructures.QecReproduction.PhaseCircuitLevel

/-!
# 8-dimensional X-basis syndrome extraction model

This file models two data bits and one ancilla in the eight-dimensional real
space `Idx = Fin 8`, with the bit order `(d1, d2, a)`.  It proves the
single-syndrome-bit X-basis extraction used by the phase code.

The exact circuit in the task request (`|+>` ancilla, **data-to-ancilla**
CNOTs, then `H` on the ancilla) is *not* an X-parity extractor.  With the
ancilla in `|+>`, a data-controlled `X` on the ancilla acts as the identity,
so the two CNOTs do nothing and `H` returns `|0>`; `requestedPlusDataToAux`
proves this for every `d1 d2`, and `requestedPlusDataToAux_not_parity` records
a parity-one counterexample.

The correct X-basis circuit uses the **ancilla-to-data** CNOTs
(`cnotAuxToD1`, `cnotAuxToD2`), then `H` on the ancilla and a `Z`
measurement.  For data prepared in the X basis (`false = |+>`,
`true = |->`), `xParityExtraction` gives the exact output amplitude and
`xParityExtraction_deterministic` proves that the ancilla is `d1 xor d2`
with probability 1 and the opposite outcome with probability 0.

Connection to the phase code: in the X basis, `d1 xor d2` is the `X1X2`
parity; a single `Z` data error is conjugated by `H` to an `X` error, so the
same parity table as `SyndromeExtractionCircuit.extract_single_error_syndrome`
applies.  That Boolean error-table connection is stated here as a comment,
not as a separate Lean theorem.

Boundary: this is a three-bit (two data + one ancilla) single-syndrome model.
The full five-qubit (three data + two ancilla) double-syndrome circuit,
measurement model, and end-to-end phase-code decoder are not formalized.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option linter.unusedSimpArgs false

open scoped BigOperators

namespace QecReproduction
namespace PhaseSyndromeCircuit

open PhaseFlipCircuit

abbrev Idx := Fin 8
abbrev Bits := Bool × Bool × Bool

def bitVal (b : Bool) : Nat := if b then 1 else 0

def bitsToIdx (p : Bits) : Idx :=
  ⟨(bitVal p.1 + 2 * bitVal p.2.1 + 4 * bitVal p.2.2) % 8,
    Nat.mod_lt _ (by decide)⟩

def idxToBits (i : Idx) : Bits :=
  (decide (i.val % 2 = 1),
   decide ((i.val / 2) % 2 = 1),
   decide ((i.val / 4) % 2 = 1))

/-- Source contract for `QecReproduction.PhaseSyndromeCircuit.idxToBits_bitsToIdx` with the stated hypotheses. -/
lemma idxToBits_bitsToIdx (p : Bits) : idxToBits (bitsToIdx p) = p := by
  rcases p with ⟨b1, b2, b3⟩
  cases b1 <;> cases b2 <;> cases b3 <;> rfl

/-- Source contract for `QecReproduction.PhaseSyndromeCircuit.bitsToIdx_idxToBits` with the stated hypotheses. -/
lemma bitsToIdx_idxToBits (i : Idx) : bitsToIdx (idxToBits i) = i := by
  fin_cases i <;> rfl

/-- Source contract for `QecReproduction.PhaseSyndromeCircuit.idxToBits_zero` with the stated hypotheses. -/
@[simp] lemma idxToBits_zero : idxToBits 0 = (false, false, false) := rfl
/-- Source contract for `QecReproduction.PhaseSyndromeCircuit.idxToBits_one` with the stated hypotheses. -/
@[simp] lemma idxToBits_one : idxToBits 1 = (true, false, false) := rfl
/-- Source contract for `QecReproduction.PhaseSyndromeCircuit.idxToBits_two` with the stated hypotheses. -/
@[simp] lemma idxToBits_two : idxToBits 2 = (false, true, false) := rfl
/-- Source contract for `QecReproduction.PhaseSyndromeCircuit.idxToBits_three` with the stated hypotheses. -/
@[simp] lemma idxToBits_three : idxToBits 3 = (true, true, false) := rfl
/-- Source contract for `QecReproduction.PhaseSyndromeCircuit.idxToBits_four` with the stated hypotheses. -/
@[simp] lemma idxToBits_four : idxToBits 4 = (false, false, true) := rfl
/-- Source contract for `QecReproduction.PhaseSyndromeCircuit.idxToBits_five` with the stated hypotheses. -/
@[simp] lemma idxToBits_five : idxToBits 5 = (true, false, true) := rfl
/-- Source contract for `QecReproduction.PhaseSyndromeCircuit.idxToBits_six` with the stated hypotheses. -/
@[simp] lemma idxToBits_six : idxToBits 6 = (false, true, true) := rfl
/-- Source contract for `QecReproduction.PhaseSyndromeCircuit.idxToBits_seven` with the stated hypotheses. -/
@[simp] lemma idxToBits_seven : idxToBits 7 = (true, true, true) := rfl

def aOf (i : Idx) : Bool := (idxToBits i).2.2

def basisVec (d1 d2 a : Bool) : Idx → ℝ :=
  fun i => if idxToBits i = (d1, d2, a) then 1 else 0

noncomputable def initPlus (d1 d2 : Bool) : Idx → ℝ :=
  fun i => if idxToBits i = (d1, d2, false) then s2
    else if idxToBits i = (d1, d2, true) then s2 else 0

def normSq (v : Idx → ℝ) : ℝ := ∑ i, (v i) ^ 2

/-- Source contract for `QecReproduction.PhaseSyndromeCircuit.initPlus_normSq` with the stated hypotheses. -/
lemma initPlus_normSq (d1 d2 : Bool) : normSq (initPlus d1 d2) = 1 := by
  cases d1 <;> cases d2 <;>
    simp [normSq, initPlus, Fin.sum_univ_eight, s2_sq] <;> norm_num

/-- Data bit 0 controls a flip of the ancilla. -/
def cnot8 (ctrl : Fin 2) (i : Idx) : Idx :=
  let p := idxToBits i
  let c := if ctrl = 0 then p.1 else p.2.1
  bitsToIdx (p.1, p.2.1, if c then !p.2.2 else p.2.2)

def applyCnot (ctrl : Fin 2) (v : Idx → ℝ) : Idx → ℝ :=
  fun i => v (cnot8 ctrl i)

/-- Source contract for `QecReproduction.PhaseSyndromeCircuit.cnot8_involutive` with the stated hypotheses. -/
lemma cnot8_involutive (ctrl : Fin 2) : Function.Involutive (cnot8 ctrl) := by
  intro i
  fin_cases ctrl <;> fin_cases i <;> rfl

/-- Source contract for `QecReproduction.PhaseSyndromeCircuit.applyCnot_applyCnot` with the stated hypotheses. -/
lemma applyCnot_applyCnot (ctrl : Fin 2) (v : Idx → ℝ) :
    applyCnot ctrl (applyCnot ctrl v) = v := by
  funext i
  simp [applyCnot, cnot8_involutive ctrl i]

/-- Source contract for `QecReproduction.PhaseSyndromeCircuit.cnot8_basis_D1` with the stated hypotheses. -/
theorem cnot8_basis_D1 (d1 d2 a : Bool) :
    applyCnot 0 (basisVec d1 d2 a) =
      basisVec d1 d2 (if d1 then !a else a) := by
  funext i
  fin_cases i <;> cases d1 <;> cases d2 <;> cases a <;>
    simp [applyCnot, cnot8, basisVec, idxToBits_bitsToIdx]

/-- Source contract for `QecReproduction.PhaseSyndromeCircuit.cnot8_basis_D2` with the stated hypotheses. -/
theorem cnot8_basis_D2 (d1 d2 a : Bool) :
    applyCnot 1 (basisVec d1 d2 a) =
      basisVec d1 d2 (if d2 then !a else a) := by
  funext i
  fin_cases i <;> cases d1 <;> cases d2 <;> cases a <;>
    simp [applyCnot, cnot8, basisVec, idxToBits_bitsToIdx]

def cnotAuxToD1 (i : Idx) : Idx :=
  let p := idxToBits i
  bitsToIdx (p.1 != p.2.2, p.2.1, p.2.2)

def cnotAuxToD2 (i : Idx) : Idx :=
  let p := idxToBits i
  bitsToIdx (p.1, p.2.1 != p.2.2, p.2.2)

def applyAuxD1 (v : Idx → ℝ) : Idx → ℝ := fun i => v (cnotAuxToD1 i)
def applyAuxD2 (v : Idx → ℝ) : Idx → ℝ := fun i => v (cnotAuxToD2 i)

/-- Source contract for `QecReproduction.PhaseSyndromeCircuit.cnotAuxToD1_involutive` with the stated hypotheses. -/
lemma cnotAuxToD1_involutive : Function.Involutive cnotAuxToD1 := by
  intro i
  fin_cases i <;> rfl

/-- Source contract for `QecReproduction.PhaseSyndromeCircuit.cnotAuxToD2_involutive` with the stated hypotheses. -/
lemma cnotAuxToD2_involutive : Function.Involutive cnotAuxToD2 := by
  intro i
  fin_cases i <;> rfl

noncomputable def hA (v : Idx → ℝ) : Idx → ℝ :=
  fun i =>
    let p := idxToBits i
    if p.2.2 then
      (v (bitsToIdx (p.1, p.2.1, false)) - v (bitsToIdx (p.1, p.2.1, true))) * s2
    else
      (v (bitsToIdx (p.1, p.2.1, false)) + v (bitsToIdx (p.1, p.2.1, true))) * s2

/-- X-basis amplitude: `false` is `|+>` and `true` is `|->`. -/
noncomputable def xAmp (d b : Bool) : ℝ :=
  if d then (if b then -s2 else s2) else s2

noncomputable def xDataPlus (d1 d2 : Bool) : Idx → ℝ :=
  fun i =>
    let p := idxToBits i
    xAmp d1 p.1 * xAmp d2 p.2.1 * s2

/-- Source contract for `QecReproduction.PhaseSyndromeCircuit.s2_cube_sq` with the stated hypotheses. -/
lemma s2_cube_sq : (s2 * s2 * s2) ^ 2 = 1 / 8 := by
  rw [show (s2 * s2 * s2) ^ 2 = (s2 * s2) * (s2 * s2) * (s2 * s2) by ring]
  rw [s2_mul_self]
  norm_num

/-- Source contract for `QecReproduction.PhaseSyndromeCircuit.xDataPlus_normSq` with the stated hypotheses. -/
lemma xDataPlus_normSq (d1 d2 : Bool) : normSq (xDataPlus d1 d2) = 1 := by
  cases d1 <;> cases d2 <;>
    simp [normSq, xDataPlus, xAmp, Fin.sum_univ_eight, s2_cube_sq]

/-- Source contract for `QecReproduction.PhaseSyndromeCircuit.xParityExtraction` with the stated hypotheses. -/
theorem xParityExtraction (d1 d2 : Bool) :
    hA (applyAuxD2 (applyAuxD1 (xDataPlus d1 d2))) =
      fun i =>
        let p := idxToBits i
        if p.2.2 = (d1 != d2) then xAmp d1 p.1 * xAmp d2 p.2.1 else 0 := by
  funext i
  cases d1 <;> cases d2 <;> fin_cases i <;>
    simp [hA, applyAuxD1, applyAuxD2, cnotAuxToD1, cnotAuxToD2, xDataPlus, xAmp,
      idxToBits_bitsToIdx, s2_sq, s2_mul_self] <;> ring_nf <;> norm_num [s2_sq]

def probA (v : Idx → ℝ) (a : Bool) : ℝ :=
  ∑ i, if aOf i = a then (v i) ^ 2 else 0

/-- Source contract for `QecReproduction.PhaseSyndromeCircuit.xParityExtraction_deterministic` with the stated hypotheses. -/
theorem xParityExtraction_deterministic (d1 d2 : Bool) :
    probA (hA (applyAuxD2 (applyAuxD1 (xDataPlus d1 d2)))) (d1 != d2) = 1 ∧
      probA (hA (applyAuxD2 (applyAuxD1 (xDataPlus d1 d2)))) (!(d1 != d2)) = 0 := by
  cases d1 <;> cases d2 <;>
    simp [probA, xParityExtraction, xAmp, aOf, Fin.sum_univ_eight, s2_mul_self] <;> norm_num

/-- Source contract for `QecReproduction.PhaseSyndromeCircuit.requestedPlusDataToAux` with the stated hypotheses. -/
theorem requestedPlusDataToAux (d1 d2 : Bool) :
    hA (applyCnot 1 (applyCnot 0 (initPlus d1 d2))) =
      basisVec d1 d2 false := by
  funext i
  cases d1 <;> cases d2 <;> fin_cases i <;>
    simp [hA, applyCnot, cnot8, initPlus, basisVec, idxToBits_bitsToIdx,
      s2_sq, s2_mul_self] <;> ring_nf <;> norm_num [s2_sq]

/-- The requested `|+>` ancilla plus data-to-ancilla CNOTs followed by `H`
does **not** extract the parity: its output is always the ancilla state `|0>`,
independent of `d1 d2`. -/
theorem requestedPlusDataToAux_not_parity :
    hA (applyCnot 1 (applyCnot 0 (initPlus false true))) ≠
      (fun i => if aOf i = (false != true) then s2 else 0) := by
  intro h
  have h1 := congrFun h (bitsToIdx (false, true, true))
  have hs2 : s2 ≠ 0 := by
    unfold s2
    positivity
  simp [requestedPlusDataToAux, basisVec, idxToBits_bitsToIdx, aOf, hs2] at h1
  exact hs2 h1.symm

end PhaseSyndromeCircuit
end QecReproduction
