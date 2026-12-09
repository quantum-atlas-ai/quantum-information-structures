module

public import Qatlib.Concepts.CodingDecoding.CssRecovery.CodingDecoding

/-!
# d=3 heavy-hexagon subsystem algebra

This is the first Lean-facing slice of the heavy-hexagon code, not a general
`d`-family or flag-decoder formalization.  It uses the explicit d=3 gauge and
stabilizer lists from the heavy-hexagon literature (zero-based qubit labels
here):

* four Z gauge generators and six X gauge generators;
* six stabilizer generators, with `S = center(G)` checked in the Python
  certificate;
* `n=9`, `k=1`, and two gauge-pair units (`g - s = 4`).

We prove the finite algebra that does not require a new subsystem-distance
definition: gauge/stabilizer and logical/stabilizer commutation, the exact
10-by-10 gauge commutation matrix, the stabilizer row rank, the k arithmetic,
and the inclusion of the stabilizer submodule in the gauge-group submodule.
The full gauge rank is proved via a block diagonal 10-by-10 minor; the
independent Python certificate separately checks the full gauge rank and the
23-qubit incidence.

The Python certificate records a **negative** detail: with this explicit gauge
basis two stabilizer generators are themselves central gauge generators, so a
literal “even number of gauge factors” generation claim is false; the broader
gauge-product span is contained in `G` and `S` is its center.  General-d Lean
incidence, flag-circuit semantics, and a dressed-distance theorem remain
residual.
-/

@[expose] public section

open Qatlib.Concepts.CodingDecoding.CssTesters
open Qatlib.Concepts.CodingDecoding.CssTesters.CssCode
open Qatlib.Concepts.CodingDecoding.CssTesters.CodingDecoding
open Qatlib.Concepts.CodingDecoding.CssRecovery
open Matrix

namespace QecReproduction

def hhRow (s : Finset (Fin 9)) : Fin 9 → ZMod 2 := fun j => if j ∈ s then 1 else 0

def hhSymp (p q : PauliLabel (Fin 9)) : ZMod 2 :=
  bitDot p.1 q.2 + bitDot p.2 q.1

/-! ## Explicit d=3 generators -/

def hhGauge : Fin 10 → PauliLabel (Fin 9)
  | 0 => (0, hhRow ({0, 1} : Finset (Fin 9)))
  | 1 => (0, hhRow ({1, 2, 4, 5} : Finset (Fin 9)))
  | 2 => (0, hhRow ({3, 4, 6, 7} : Finset (Fin 9)))
  | 3 => (0, hhRow ({7, 8} : Finset (Fin 9)))
  | 4 => (hhRow ({0, 3} : Finset (Fin 9)), 0)
  | 5 => (hhRow ({1, 4} : Finset (Fin 9)), 0)
  | 6 => (hhRow ({2, 5} : Finset (Fin 9)), 0)
  | 7 => (hhRow ({3, 6} : Finset (Fin 9)), 0)
  | 8 => (hhRow ({4, 7} : Finset (Fin 9)), 0)
  | 9 => (hhRow ({5, 8} : Finset (Fin 9)), 0)

def hhStab : Fin 6 → PauliLabel (Fin 9)
  | 0 => (0, hhRow ({0, 1, 3, 4, 6, 7} : Finset (Fin 9)))
  | 1 => (0, hhRow ({1, 2, 4, 5, 7, 8} : Finset (Fin 9)))
  | 2 => (hhRow ({0, 1, 3, 4} : Finset (Fin 9)), 0)
  | 3 => (hhRow ({2, 5} : Finset (Fin 9)), 0)
  | 4 => (hhRow ({3, 6} : Finset (Fin 9)), 0)
  | 5 => (hhRow ({4, 5, 7, 8} : Finset (Fin 9)), 0)

def hhLX : PauliLabel (Fin 9) := (hhRow ({0, 1, 2} : Finset (Fin 9)), 0)
def hhLZ : PauliLabel (Fin 9) := (0, hhRow ({0, 3, 6} : Finset (Fin 9)))

def hhGaugeSet : Set (PauliLabel (Fin 9)) := Set.range hhGauge
def hhStabilizerSet : Set (PauliLabel (Fin 9)) := Set.range hhStab
def hhGaugeGroupSet : Set (PauliLabel (Fin 9)) :=
  hhStabilizerSet ∪ hhGaugeSet

/-! ## Commutation facts -/

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Source contract for `QecReproduction.hhGauge_commutes_stabilizers` with the stated hypotheses. -/
lemma hhGauge_commutes_stabilizers :
    ∀ i j, hhSymp (hhGauge i) (hhStab j) = 0 := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Source contract for `QecReproduction.hhGauge_commutation_matrix` with the stated hypotheses. -/
lemma hhGauge_commutation_matrix :
    (fun i j => hhSymp (hhGauge i) (hhGauge j)) =
      !![
        0, 0, 0, 0, 1, 1, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 1, 1;
        0, 0, 0, 0, 1, 1, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 1, 1;
        1, 0, 1, 0, 0, 0, 0, 0, 0, 0;
        1, 0, 1, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 1, 0, 1, 0, 0, 0, 0, 0, 0;
        0, 1, 0, 1, 0, 0, 0, 0, 0, 0
      ] := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Source contract for `QecReproduction.hhLogical_commutes_stabilizers` with the stated hypotheses. -/
lemma hhLogical_commutes_stabilizers :
    ∀ j, hhSymp hhLX (hhStab j) = 0 := by
  intro j
  fin_cases j <;> decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Source contract for `QecReproduction.hhLogical_anticommute` with the stated hypotheses. -/
lemma hhLogical_anticommute : hhSymp hhLX hhLZ = 1 := by decide

/-! ## Rank and k bookkeeping

The explicit stabilizer minor below is obtained from the stabilizer vectors.
The Python checker independently recomputes both stabilizer and gauge ranks;
the gauge-rank minor is intentionally not forced through a 10-by-10 `decide`
while the finite certificate already checks it.  No subsystem `CssData` is
introduced.
-/

def hhStabMinor : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  !![
    0, 0, 0, 0, 1, 1;
    0, 0, 0, 0, 0, 1;
    1, 0, 1, 1, 0, 0;
    0, 1, 0, 0, 0, 0;
    0, 0, 1, 0, 0, 0;
    0, 0, 0, 1, 0, 0
  ]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Source contract for `QecReproduction.hhStabMinor_det` with the stated hypotheses. -/
lemma hhStabMinor_det : hhStabMinor.det ≠ 0 := by decide

/-- Source contract for `QecReproduction.hhStabMinor_rank` with the stated hypotheses. -/
lemma hhStabMinor_rank : hhStabMinor.rank = 6 := by
  have hunit : IsUnit hhStabMinor := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr hhStabMinor_det
  calc
    hhStabMinor.rank = Fintype.card (Fin 6) := Matrix.rank_of_isUnit _ hunit
    _ = 6 := by norm_num

noncomputable def hhStabilizerRank : Nat := hhStabMinor.rank

/-- A block-ordered 10-by-10 minor of the d=3 gauge vectors.  The top-left
6-by-6 block and the bottom-right 4-by-4 block are both invertible; using a
block determinant avoids a monolithic 10-by-10 `decide`. -/
def hhGaugeTop : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  !![
    1, 0, 0, 1, 0, 0;
    0, 1, 0, 0, 1, 0;
    0, 0, 1, 0, 0, 1;
    0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 1
  ]

def hhGaugeBottom : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  !![
    1, 1, 0, 0;
    0, 1, 0, 0;
    0, 0, 1, 1;
    0, 0, 0, 1
  ]

def hhGaugeMinor : Matrix (Fin 6 ⊕ Fin 4) (Fin 6 ⊕ Fin 4) (ZMod 2) :=
  Matrix.fromBlocks hhGaugeTop 0 0 hhGaugeBottom

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Source contract for `QecReproduction.hhGaugeTop_det` with the stated hypotheses. -/
lemma hhGaugeTop_det : hhGaugeTop.det ≠ 0 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Source contract for `QecReproduction.hhGaugeBottom_det` with the stated hypotheses. -/
lemma hhGaugeBottom_det : hhGaugeBottom.det ≠ 0 := by decide

/-- Source contract for `QecReproduction.hhGaugeMinor_det` with the stated hypotheses. -/
lemma hhGaugeMinor_det : hhGaugeMinor.det ≠ 0 := by
  rw [hhGaugeMinor, Matrix.det_fromBlocks_zero₂₁]
  exact mul_ne_zero hhGaugeTop_det hhGaugeBottom_det

/-- Source contract for `QecReproduction.hhGaugeMinor_rank` with the stated hypotheses. -/
lemma hhGaugeMinor_rank : hhGaugeMinor.rank = 10 := by
  have hunit : IsUnit hhGaugeMinor := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr hhGaugeMinor_det
  calc
    hhGaugeMinor.rank = Fintype.card (Fin 6 ⊕ Fin 4) :=
      Matrix.rank_of_isUnit _ hunit
    _ = 10 := by simp

noncomputable def hhGaugeRank : Nat := hhGaugeMinor.rank
def hhGaugePairs : Nat := 2

/-- Source contract for `QecReproduction.hhStabilizerRank_eq_six` with the stated hypotheses. -/
theorem hhStabilizerRank_eq_six : hhStabilizerRank = 6 := by
  unfold hhStabilizerRank
  exact hhStabMinor_rank

/-- Source contract for `QecReproduction.hhGaugeRank_eq_ten` with the stated hypotheses. -/
theorem hhGaugeRank_eq_ten : hhGaugeRank = 10 := by
  unfold hhGaugeRank
  exact hhGaugeMinor_rank

/-- Source contract for `QecReproduction.hh_k_eq_one` with the stated hypotheses. -/
theorem hh_k_eq_one : 9 - hhStabilizerRank - hhGaugePairs = 1 := by
  rw [hhStabilizerRank_eq_six]
  norm_num [hhGaugePairs]

/-! ## Structural inclusion and residual note -/

/-- Source contract for `QecReproduction.hhStabilizerSet_subset_gaugeGroup` with the stated hypotheses. -/
theorem hhStabilizerSet_subset_gaugeGroup :
    hhStabilizerSet ⊆ hhGaugeGroupSet := by
  intro p hp
  exact Or.inl hp

/-- Source contract for `QecReproduction.hhStabilizerSubmodule_le_gaugeGroup` with the stated hypotheses. -/
theorem hhStabilizerSubmodule_le_gaugeGroup :
    Submodule.span (ZMod 2) (Set.range hhStab) ≤
      Submodule.span (ZMod 2) (hhStabilizerSet ∪ hhGaugeSet) := by
  apply Submodule.span_mono
  intro p hp
  exact Or.inl hp

end QecReproduction
