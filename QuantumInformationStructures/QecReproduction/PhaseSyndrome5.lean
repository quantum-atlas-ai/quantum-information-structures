module

/-
# Five-qubit double X-syndrome extraction (three data, two ancillas)

This file extends `PhaseSyndromeCircuit.lean` from the two-data/one-ancilla
model to five qubits: data bits `d1,d2,d3` and ancillas `a1,a2`.

The X-basis data state uses `false = |+>` and `true = |->`; both ancillas
start in `|+>`.  The circuit applies the four ancilla-to-data CNOTs

* `a1` controls `d1` and `d2`;
* `a2` controls `d2` and `d3`;

then Hadamards both ancillas.  `phaseExtract5_eq` gives the exact 32-component
output, and `phaseExtract5_deterministic` proves that measuring the ancillas in
the Z basis deterministically yields
`(a1,a2) = (d1 xor d2, d2 xor d3)`.  The final theorems connect a single
phase-code Z error (a bit flip in the X basis) to the Boolean `trueSyndrome`
table used by `EndToEndCorrection.decode`; the phase-code convention is the
complement of the two measured parities.

Boundary: this is a fixed five-qubit, ideal X-basis model.  It does not include
gate-level faults, preparation of the encoded/Hadamard-basis state, a full
nine-qubit phase-code decoder, measurement noise, or a threshold theorem.
-/

public import QuantumInformationStructures.QecReproduction.PhaseSyndromeCircuit
public import QuantumInformationStructures.QecReproduction.EndToEndCorrection

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option linter.unusedSimpArgs false
open scoped BigOperators
namespace QecReproduction
namespace PhaseSyndrome5

open PhaseFlipCircuit
open PhaseSyndromeCircuit

abbrev Idx5 := Fin 32

structure Bits5 where
  d1 : Bool
  d2 : Bool
  d3 : Bool
  a1 : Bool
  a2 : Bool
  deriving DecidableEq, Repr

def bitVal (b : Bool) : Nat := if b then 1 else 0

def bitsToIdx5 (p : Bits5) : Idx5 :=
  ⟨(bitVal p.d1 + 2 * bitVal p.d2 + 4 * bitVal p.d3 +
    8 * bitVal p.a1 + 16 * bitVal p.a2) % 32,
    Nat.mod_lt _ (by decide)⟩

def idx5ToBits (i : Idx5) : Bits5 :=
  { d1 := decide (i.val % 2 = 1)
    d2 := decide ((i.val / 2) % 2 = 1)
    d3 := decide ((i.val / 4) % 2 = 1)
    a1 := decide ((i.val / 8) % 2 = 1)
    a2 := decide ((i.val / 16) % 2 = 1) }

/-- Source contract for `QecReproduction.PhaseSyndrome5.idx5ToBits_bitsToIdx5` with the stated hypotheses. -/
lemma idx5ToBits_bitsToIdx5 (p : Bits5) : idx5ToBits (bitsToIdx5 p) = p := by
  rcases p with ⟨b1, b2, b3, b4, b5⟩
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> rfl

/-- Source contract for `QecReproduction.PhaseSyndrome5.bitsToIdx5_idx5ToBits` with the stated hypotheses. -/
lemma bitsToIdx5_idx5ToBits (i : Idx5) : bitsToIdx5 (idx5ToBits i) = i := by
  fin_cases i <;> rfl

def a1Of (i : Idx5) : Bool := (idx5ToBits i).a1
def a2Of (i : Idx5) : Bool := (idx5ToBits i).a2

noncomputable def init5 (d1 d2 d3 : Bool) : Idx5 → ℝ :=
  fun i =>
    let p := idx5ToBits i
    xAmp d1 p.d1 * xAmp d2 p.d2 * xAmp d3 p.d3 * s2 * s2

def normSq5 (v : Idx5 → ℝ) : ℝ := ∑ i, (v i) ^ 2

/-- Source contract for `QecReproduction.PhaseSyndrome5.s2_pow4_two` with the stated hypotheses. -/
lemma s2_pow4_two : s2 ^ 4 * 2 = (1 / 2 : ℝ) := by
  rw [show s2 ^ 4 = (s2 ^ 2) ^ 2 by ring, s2_sq]
  norm_num

/-- Source contract for `QecReproduction.PhaseSyndrome5.s2_pow5_two` with the stated hypotheses. -/
lemma s2_pow5_two : s2 ^ 5 * 2 = s2 * (1 / 2 : ℝ) := by
  rw [show s2 ^ 5 = (s2 ^ 2) ^ 2 * s2 by ring, s2_sq]
  ring

/-- Source contract for `QecReproduction.PhaseSyndrome5.init_amp_sq` with the stated hypotheses. -/
lemma init_amp_sq : ((2⁻¹ : ℝ) * s2 * s2 * s2) ^ 2 = 1 / 32 := by
  have hs : (2⁻¹ : ℝ) = s2 * s2 := by
    rw [show (2⁻¹ : ℝ) = 1 / 2 by norm_num, ← s2_mul_self]
  rw [hs]
  ring_nf
  rw [show s2 ^ 10 = (s2 ^ 2) ^ 5 by ring]
  rw [s2_sq]
  norm_num

/-- Source contract for `QecReproduction.PhaseSyndrome5.s2_ne_zero` with the stated hypotheses. -/
lemma s2_ne_zero : s2 ≠ 0 := by
  unfold s2
  positivity

/-- Source contract for `QecReproduction.PhaseSyndrome5.init5_normSq` with the stated hypotheses. -/
lemma init5_normSq (d1 d2 d3 : Bool) : normSq5 (init5 d1 d2 d3) = 1 := by
  cases d1 <;> cases d2 <;> cases d3 <;>
    simp [normSq5, init5, idx5ToBits_bitsToIdx5, xAmp, Fin.sum_univ_succ,
      s2_sq, s2_mul_self] <;> rw [init_amp_sq] <;> norm_num

end PhaseSyndrome5
end QecReproduction

namespace QecReproduction
namespace PhaseSyndrome5
open PhaseFlipCircuit PhaseSyndromeCircuit

def cnotA1D1 (p : Bits5) : Bits5 := if p.a1 then {p with d1 := !p.d1} else p
def cnotA1D2 (p : Bits5) : Bits5 := if p.a1 then {p with d2 := !p.d2} else p
def cnotA2D2 (p : Bits5) : Bits5 := if p.a2 then {p with d2 := !p.d2} else p
def cnotA2D3 (p : Bits5) : Bits5 := if p.a2 then {p with d3 := !p.d3} else p

def circuitBits5 (p : Bits5) : Bits5 :=
  cnotA2D3 (cnotA2D2 (cnotA1D2 (cnotA1D1 p)))

def applyCNOT5 (v : Idx5 → ℝ) : Idx5 → ℝ :=
  fun i => v (bitsToIdx5 (circuitBits5 (idx5ToBits i)))

noncomputable def hA1 (v : Idx5 → ℝ) : Idx5 → ℝ :=
  fun i =>
    let p := idx5ToBits i
    if p.a1 then
      (v (bitsToIdx5 {p with a1 := false}) -
        v (bitsToIdx5 {p with a1 := true})) * s2
    else
      (v (bitsToIdx5 {p with a1 := false}) +
        v (bitsToIdx5 {p with a1 := true})) * s2

noncomputable def hA2 (v : Idx5 → ℝ) : Idx5 → ℝ :=
  fun i =>
    let p := idx5ToBits i
    if p.a2 then
      (v (bitsToIdx5 {p with a2 := false}) -
        v (bitsToIdx5 {p with a2 := true})) * s2
    else
      (v (bitsToIdx5 {p with a2 := false}) +
        v (bitsToIdx5 {p with a2 := true})) * s2

noncomputable def phaseExtract5 (v : Idx5 → ℝ) : Idx5 → ℝ :=
  hA2 (hA1 (applyCNOT5 v))

/-- Source contract for `QecReproduction.PhaseSyndrome5.parity_data` with the stated hypotheses. -/
lemma parity_data (d1 d2 d3 : Bool) :
    (d1 != d2, d2 != d3) = (d1 != d2, d2 != d3) := rfl

set_option maxHeartbeats 0 in
/-- Source contract for `QecReproduction.PhaseSyndrome5.phaseExtract5_eq` with the stated hypotheses. -/
theorem phaseExtract5_eq (d1 d2 d3 : Bool) :
    phaseExtract5 (init5 d1 d2 d3) =
      fun i =>
        let p := idx5ToBits i
        if p.a1 = (d1 != d2) ∧ p.a2 = (d2 != d3) then
          xAmp d1 p.d1 * xAmp d2 p.d2 * xAmp d3 p.d3
        else 0 := by
  funext i
  cases d1 <;> cases d2 <;> cases d3 <;> fin_cases i <;>
    simp [phaseExtract5, applyCNOT5, circuitBits5, cnotA1D1, cnotA1D2,
      cnotA2D2, cnotA2D3, hA1, hA2, init5, xAmp, idx5ToBits, bitsToIdx5, bitVal,
      idx5ToBits_bitsToIdx5, s2_sq, s2_mul_self, s2_ne_zero] <;>
    ring_nf <;> simp [s2_pow4_two, s2_pow5_two] <;> ring

def probA5 (v : Idx5 → ℝ) (a1 a2 : Bool) : ℝ :=
  ∑ i, if a1Of i = a1 ∧ a2Of i = a2 then (v i) ^ 2 else 0

/-- Source contract for `QecReproduction.PhaseSyndrome5.phaseExtract5_deterministic` with the stated hypotheses. -/
theorem phaseExtract5_deterministic (d1 d2 d3 : Bool) :
    probA5 (phaseExtract5 (init5 d1 d2 d3)) (d1 != d2) (d2 != d3) = 1 ∧
      probA5 (phaseExtract5 (init5 d1 d2 d3))
        (!(d1 != d2)) (d2 != d3) = 0 ∧
      probA5 (phaseExtract5 (init5 d1 d2 d3))
        (d1 != d2) (!(d2 != d3)) = 0 ∧
      probA5 (phaseExtract5 (init5 d1 d2 d3))
        (!(d1 != d2)) (!(d2 != d3)) = 0 := by
  cases d1 <;> cases d2 <;> cases d3 <;>
    simp [probA5, phaseExtract5_eq, xAmp, a1Of, a2Of, idx5ToBits, bitsToIdx5, bitVal,
      Fin.sum_univ_succ, s2_mul_self, s2_sq, s2_ne_zero] <;>
    nlinarith [s2_sq]

end PhaseSyndrome5
end QecReproduction

namespace QecReproduction
namespace PhaseSyndrome5
open MeasurementNoiseTolerantCode

def dOf : Fin 4 → Bits5
  | 0 => { d1 := false, d2 := false, d3 := false, a1 := false, a2 := false }
  | 1 => { d1 := true, d2 := false, d3 := false, a1 := false, a2 := false }
  | 2 => { d1 := false, d2 := true, d3 := false, a1 := false, a2 := false }
  | 3 => { d1 := false, d2 := false, d3 := true, a1 := false, a2 := false }

def measuredSyndrome (d1 d2 d3 : Bool) : Bool × Bool :=
  (d1 != d2, d2 != d3)

def toTrueSyndrome (p : Bool × Bool) : Bool × Bool :=
  (!p.1, !p.2)

/-- Source contract for `QecReproduction.PhaseSyndrome5.phase_single_Z_syndrome` with the stated hypotheses. -/
theorem phase_single_Z_syndrome (i : Fin 4) :
    toTrueSyndrome (measuredSyndrome (dOf i).d1 (dOf i).d2 (dOf i).d3) =
      trueSyndrome i := by
  fin_cases i <;> rfl

/-- Source contract for `QecReproduction.PhaseSyndrome5.decode_phase_single_Z_syndrome` with the stated hypotheses. -/
theorem decode_phase_single_Z_syndrome (i : Fin 4) :
    decode (toTrueSyndrome
      (measuredSyndrome (dOf i).d1 (dOf i).d2 (dOf i).d3)) = i := by
  rw [phase_single_Z_syndrome]
  exact decode_trueSyndrome i

end PhaseSyndrome5
end QecReproduction
