module

public import Qatlib.Concepts.CodingDecoding.CssRecovery.CodingDecoding

/-!
Finite d=5 heavy-hexagon subsystem algebra.

Status: library.

Explicit 25-data-qubit gauge/stabilizer incidence for the odd-d heavy-hexagon
construction.  This file proves finite commutation, full gauge/stabilizer rank
via selected triangular minors linked to the explicit vectors, the carrier-count
ledger, k arithmetic, and stabilizer inclusion.  It does not formalize a
general-d support generator, a flag-circuit decoder, or a dressed-distance
theorem.
-/

@[expose] public section

open Qatlib.Concepts.CodingDecoding.CssTesters
open Qatlib.Concepts.CodingDecoding.CssTesters.CssCode
open Qatlib.Concepts.CodingDecoding.CssTesters.CodingDecoding
open Qatlib.Concepts.CodingDecoding.CssRecovery
open Matrix

namespace QecReproduction

/-- Row indicator on 25 data qubits. -/
def hh5Row (s : Finset (Fin 25)) : Fin 25 → ZMod 2 := fun j => if j ∈ s then 1 else 0

def hh5Symp (p q : PauliLabel (Fin 25)) : ZMod 2 :=
  bitDot p.1 q.2 + bitDot p.2 q.1

/-! ## Explicit gauge and stabilizer incidence -/

def hh5Gauge : Fin 32 → PauliLabel (Fin 25) :=
  Fin.cases (0, hh5Row ({1, 2, 6, 7} : Finset (Fin 25))) <|
  Fin.cases (0, hh5Row ({3, 4, 8, 9} : Finset (Fin 25))) <|
  Fin.cases (0, hh5Row ({5, 6, 10, 11} : Finset (Fin 25))) <|
  Fin.cases (0, hh5Row ({7, 8, 12, 13} : Finset (Fin 25))) <|
  Fin.cases (0, hh5Row ({11, 12, 16, 17} : Finset (Fin 25))) <|
  Fin.cases (0, hh5Row ({13, 14, 18, 19} : Finset (Fin 25))) <|
  Fin.cases (0, hh5Row ({15, 16, 20, 21} : Finset (Fin 25))) <|
  Fin.cases (0, hh5Row ({17, 18, 22, 23} : Finset (Fin 25))) <|
  Fin.cases (0, hh5Row ({0, 1} : Finset (Fin 25))) <|
  Fin.cases (0, hh5Row ({21, 22} : Finset (Fin 25))) <|
  Fin.cases (0, hh5Row ({2, 3} : Finset (Fin 25))) <|
  Fin.cases (0, hh5Row ({23, 24} : Finset (Fin 25))) <|
  Fin.cases (hh5Row ({0, 5} : Finset (Fin 25)), 0) <|
  Fin.cases (hh5Row ({1, 6} : Finset (Fin 25)), 0) <|
  Fin.cases (hh5Row ({2, 7} : Finset (Fin 25)), 0) <|
  Fin.cases (hh5Row ({3, 8} : Finset (Fin 25)), 0) <|
  Fin.cases (hh5Row ({4, 9} : Finset (Fin 25)), 0) <|
  Fin.cases (hh5Row ({5, 10} : Finset (Fin 25)), 0) <|
  Fin.cases (hh5Row ({6, 11} : Finset (Fin 25)), 0) <|
  Fin.cases (hh5Row ({7, 12} : Finset (Fin 25)), 0) <|
  Fin.cases (hh5Row ({8, 13} : Finset (Fin 25)), 0) <|
  Fin.cases (hh5Row ({9, 14} : Finset (Fin 25)), 0) <|
  Fin.cases (hh5Row ({10, 15} : Finset (Fin 25)), 0) <|
  Fin.cases (hh5Row ({11, 16} : Finset (Fin 25)), 0) <|
  Fin.cases (hh5Row ({12, 17} : Finset (Fin 25)), 0) <|
  Fin.cases (hh5Row ({13, 18} : Finset (Fin 25)), 0) <|
  Fin.cases (hh5Row ({14, 19} : Finset (Fin 25)), 0) <|
  Fin.cases (hh5Row ({15, 20} : Finset (Fin 25)), 0) <|
  Fin.cases (hh5Row ({16, 21} : Finset (Fin 25)), 0) <|
  Fin.cases (hh5Row ({17, 22} : Finset (Fin 25)), 0) <|
  Fin.cases (hh5Row ({18, 23} : Finset (Fin 25)), 0) <|
  fun _ => (hh5Row ({19, 24} : Finset (Fin 25)), 0)

def hh5Stab : Fin 16 → PauliLabel (Fin 25) :=
  Fin.cases (0, hh5Row ({0, 1, 5, 6, 10, 11, 15, 16, 20, 21} : Finset (Fin 25))) <|
  Fin.cases (0, hh5Row ({1, 2, 6, 7, 11, 12, 16, 17, 21, 22} : Finset (Fin 25))) <|
  Fin.cases (0, hh5Row ({2, 3, 7, 8, 12, 13, 17, 18, 22, 23} : Finset (Fin 25))) <|
  Fin.cases (0, hh5Row ({3, 4, 8, 9, 13, 14, 18, 19, 23, 24} : Finset (Fin 25))) <|
  Fin.cases (hh5Row ({0, 1, 5, 6} : Finset (Fin 25)), 0) <|
  Fin.cases (hh5Row ({2, 3, 7, 8} : Finset (Fin 25)), 0) <|
  Fin.cases (hh5Row ({6, 7, 11, 12} : Finset (Fin 25)), 0) <|
  Fin.cases (hh5Row ({8, 9, 13, 14} : Finset (Fin 25)), 0) <|
  Fin.cases (hh5Row ({10, 11, 15, 16} : Finset (Fin 25)), 0) <|
  Fin.cases (hh5Row ({12, 13, 17, 18} : Finset (Fin 25)), 0) <|
  Fin.cases (hh5Row ({16, 17, 21, 22} : Finset (Fin 25)), 0) <|
  Fin.cases (hh5Row ({18, 19, 23, 24} : Finset (Fin 25)), 0) <|
  Fin.cases (hh5Row ({4, 9} : Finset (Fin 25)), 0) <|
  Fin.cases (hh5Row ({5, 10} : Finset (Fin 25)), 0) <|
  Fin.cases (hh5Row ({14, 19} : Finset (Fin 25)), 0) <|
  fun _ => (hh5Row ({15, 20} : Finset (Fin 25)), 0)

def hh5LX : PauliLabel (Fin 25) := (hh5Row ({0, 1, 2, 3, 4} : Finset (Fin 25)), 0)
def hh5LZ : PauliLabel (Fin 25) := (0, hh5Row ({0, 5, 10, 15, 20} : Finset (Fin 25)))

def hh5GaugeSet : Set (PauliLabel (Fin 25)) := Set.range hh5Gauge
def hh5StabilizerSet : Set (PauliLabel (Fin 25)) := Set.range hh5Stab
def hh5GaugeGroupSet : Set (PauliLabel (Fin 25)) := hh5StabilizerSet ∪ hh5GaugeSet

/-! ## Carrier ledger and counts -/

structure HeavyHexCarrierLedger where
  d : Nat
  data : Nat
  syndromeAncillas : Nat
  flags : Nat
  total : Nat

def hh5Ledger : HeavyHexCarrierLedger where
  d := 5
  data := 25
  syndromeAncillas := 12
  flags := 20
  total := 57

/-- Source contract for `QecReproduction.hh5_carrier_counts` with the stated hypotheses. -/
theorem hh5_carrier_counts :
    hh5Ledger.d = 5 ∧ hh5Ledger.data = 25 ∧
      hh5Ledger.syndromeAncillas = 12 ∧ hh5Ledger.flags = 20 ∧
      hh5Ledger.total = 57 := by
  decide

/-! ## Commutation facts -/

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Source contract for `QecReproduction.hh5Gauge_commutes_stabilizers` with the stated hypotheses. -/
lemma hh5Gauge_commutes_stabilizers :
    ∀ i j, hh5Symp (hh5Gauge i) (hh5Stab j) = 0 := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Source contract for `QecReproduction.hh5Logical_commutes_stabilizers` with the stated hypotheses. -/
lemma hh5Logical_commutes_stabilizers :
    ∀ j, hh5Symp hh5LX (hh5Stab j) = 0 := by
  intro j
  fin_cases j <;> decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Source contract for `QecReproduction.hh5Logical_anticommute` with the stated hypotheses. -/
lemma hh5Logical_anticommute : hh5Symp hh5LX hh5LZ = 1 := by
  decide

/-! ## Explicit rank witnesses

The matrices below are selected triangular coordinate minors of the gauge and
stabilizer vectors.  They are stored transposed so the upper-triangular
determinant lemma applies.  The row/column selections are recorded above each
matrix; later lemmas link each selected matrix to the full explicit vector
matrix by finite evaluation.  Python independently checks the same full rank.
-/

def hh5GaugeTopRows : Fin 20 → Fin 20 :=
  ![19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0]
def hh5GaugeTopCols : Fin 20 → Fin 25 :=
  ![19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0]
def hh5GaugeBottomRows : Fin 12 → Fin 12 :=
  ![7, 9, 6, 5, 4, 3, 2, 1, 10, 0, 11, 8]
def hh5GaugeBottomCols : Fin 12 → Fin 25 :=
  ![17, 21, 15, 13, 11, 7, 5, 3, 2, 1, 24, 0]

def hh5GaugeTop : Matrix (Fin 20) (Fin 20) (ZMod 2) :=
  !![
    1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
    0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
    0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
    0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
    0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
    1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
    0,1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0;
    0,0,1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0;
    0,0,0,1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0;
    0,0,0,0,1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0;
    0,0,0,0,0,1,0,0,0,0,1,0,0,0,0,0,0,0,0,0;
    0,0,0,0,0,0,1,0,0,0,0,1,0,0,0,0,0,0,0,0;
    0,0,0,0,0,0,0,1,0,0,0,0,1,0,0,0,0,0,0,0;
    0,0,0,0,0,0,0,0,1,0,0,0,0,1,0,0,0,0,0,0;
    0,0,0,0,0,0,0,0,0,1,0,0,0,0,1,0,0,0,0,0;
    0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,1,0,0,0,0;
    0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,1,0,0,0;
    0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,1,0,0;
    0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,1,0;
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,1
  ].transpose

def hh5GaugeBottom : Matrix (Fin 12) (Fin 12) (ZMod 2) :=
  !![
    1,0,0,0,0,0,0,0,0,0,0,0;
    0,1,0,0,0,0,0,0,0,0,0,0;
    0,1,1,0,0,0,0,0,0,0,0,0;
    0,0,0,1,0,0,0,0,0,0,0,0;
    1,0,0,0,1,0,0,0,0,0,0,0;
    0,0,0,1,0,1,0,0,0,0,0,0;
    0,0,0,0,1,0,1,0,0,0,0,0;
    0,0,0,0,0,0,0,1,0,0,0,0;
    0,0,0,0,0,0,0,1,1,0,0,0;
    0,0,0,0,0,1,0,0,1,1,0,0;
    0,0,0,0,0,0,0,0,0,0,1,0;
    0,0,0,0,0,0,0,0,0,1,0,1
  ].transpose

def hh5GaugeMinor : Matrix (Fin 20 ⊕ Fin 12) (Fin 20 ⊕ Fin 12) (ZMod 2) :=
  Matrix.fromBlocks hh5GaugeTop 0 0 hh5GaugeBottom

def hh5StabTopRows : Fin 12 → Fin 12 :=
  ![7, 6, 5, 4, 10, 3, 2, 1, 9, 0, 11, 8]
def hh5StabTopCols : Fin 12 → Fin 25 :=
  ![18, 16, 12, 10, 14, 8, 6, 2, 5, 0, 20, 4]
def hh5StabBottomRows : Fin 4 → Fin 4 := ![3, 2, 1, 0]
def hh5StabBottomCols : Fin 4 → Fin 25 := ![3, 2, 1, 0]

def hh5StabTop : Matrix (Fin 12) (Fin 12) (ZMod 2) :=
  !![
    1,0,0,0,0,0,0,0,0,0,0,0;
    0,1,0,0,0,0,0,0,0,0,0,0;
    1,0,1,0,0,0,0,0,0,0,0,0;
    0,1,0,1,0,0,0,0,0,0,0,0;
    0,0,0,0,1,0,0,0,0,0,0,0;
    0,0,0,0,1,1,0,0,0,0,0,0;
    0,0,1,0,0,0,1,0,0,0,0,0;
    0,0,0,0,0,1,0,1,0,0,0,0;
    0,0,0,1,0,0,0,0,1,0,0,0;
    0,0,0,0,0,0,1,0,1,1,0,0;
    0,0,0,0,0,0,0,0,0,0,1,0;
    0,0,0,0,0,0,0,0,0,0,0,1
  ].transpose

def hh5StabBottom : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  !![
    1,0,0,0;
    1,1,0,0;
    0,1,1,0;
    0,0,1,1
  ].transpose

def hh5StabMinor : Matrix (Fin 12 ⊕ Fin 4) (Fin 12 ⊕ Fin 4) (ZMod 2) :=
  Matrix.fromBlocks hh5StabTop 0 0 hh5StabBottom

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Source contract for `QecReproduction.hh5GaugeTop_upper` with the stated hypotheses. -/
lemma hh5GaugeTop_upper : hh5GaugeTop.BlockTriangular id := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all <;> decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Source contract for `QecReproduction.hh5GaugeBottom_upper` with the stated hypotheses. -/
lemma hh5GaugeBottom_upper : hh5GaugeBottom.BlockTriangular id := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all <;> decide

/-- Source contract for `QecReproduction.hh5GaugeTop_diag` with the stated hypotheses. -/
lemma hh5GaugeTop_diag : ∀ i : Fin 20, hh5GaugeTop i i = 1 := by
  intro i
  fin_cases i <;> decide

/-- Source contract for `QecReproduction.hh5GaugeBottom_diag` with the stated hypotheses. -/
lemma hh5GaugeBottom_diag : ∀ i : Fin 12, hh5GaugeBottom i i = 1 := by
  intro i
  fin_cases i <;> decide

/-- Source contract for `QecReproduction.hh5GaugeTop_det` with the stated hypotheses. -/
lemma hh5GaugeTop_det : hh5GaugeTop.det ≠ 0 := by
  rw [Matrix.det_of_isUpperTriangular hh5GaugeTop_upper]
  simp [hh5GaugeTop_diag]

/-- Source contract for `QecReproduction.hh5GaugeBottom_det` with the stated hypotheses. -/
lemma hh5GaugeBottom_det : hh5GaugeBottom.det ≠ 0 := by
  rw [Matrix.det_of_isUpperTriangular hh5GaugeBottom_upper]
  simp [hh5GaugeBottom_diag]

/-- Source contract for `QecReproduction.hh5GaugeMinor_det` with the stated hypotheses. -/
lemma hh5GaugeMinor_det : hh5GaugeMinor.det ≠ 0 := by
  rw [hh5GaugeMinor, Matrix.det_fromBlocks_zero₂₁]
  exact mul_ne_zero hh5GaugeTop_det hh5GaugeBottom_det

/-- Source contract for `QecReproduction.hh5GaugeMinor_rank` with the stated hypotheses. -/
lemma hh5GaugeMinor_rank : hh5GaugeMinor.rank = 32 := by
  have hunit : IsUnit hh5GaugeMinor := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr hh5GaugeMinor_det
  calc
    hh5GaugeMinor.rank = Fintype.card (Fin 20 ⊕ Fin 12) :=
      Matrix.rank_of_isUnit _ hunit
    _ = 32 := by simp

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Source contract for `QecReproduction.hh5StabTop_upper` with the stated hypotheses. -/
lemma hh5StabTop_upper : hh5StabTop.BlockTriangular id := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all <;> decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Source contract for `QecReproduction.hh5StabBottom_upper` with the stated hypotheses. -/
lemma hh5StabBottom_upper : hh5StabBottom.BlockTriangular id := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all <;> decide

/-- Source contract for `QecReproduction.hh5StabTop_diag` with the stated hypotheses. -/
lemma hh5StabTop_diag : ∀ i : Fin 12, hh5StabTop i i = 1 := by
  intro i
  fin_cases i <;> decide

/-- Source contract for `QecReproduction.hh5StabBottom_diag` with the stated hypotheses. -/
lemma hh5StabBottom_diag : ∀ i : Fin 4, hh5StabBottom i i = 1 := by
  intro i
  fin_cases i <;> decide

/-- Source contract for `QecReproduction.hh5StabTop_det` with the stated hypotheses. -/
lemma hh5StabTop_det : hh5StabTop.det ≠ 0 := by
  rw [Matrix.det_of_isUpperTriangular hh5StabTop_upper]
  simp [hh5StabTop_diag]

/-- Source contract for `QecReproduction.hh5StabBottom_det` with the stated hypotheses. -/
lemma hh5StabBottom_det : hh5StabBottom.det ≠ 0 := by
  rw [Matrix.det_of_isUpperTriangular hh5StabBottom_upper]
  simp [hh5StabBottom_diag]

/-- Source contract for `QecReproduction.hh5StabMinor_det` with the stated hypotheses. -/
lemma hh5StabMinor_det : hh5StabMinor.det ≠ 0 := by
  rw [hh5StabMinor, Matrix.det_fromBlocks_zero₂₁]
  exact mul_ne_zero hh5StabTop_det hh5StabBottom_det

/-- Source contract for `QecReproduction.hh5StabMinor_rank` with the stated hypotheses. -/
lemma hh5StabMinor_rank : hh5StabMinor.rank = 16 := by
  have hunit : IsUnit hh5StabMinor := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr hh5StabMinor_det
  calc
    hh5StabMinor.rank = Fintype.card (Fin 12 ⊕ Fin 4) :=
      Matrix.rank_of_isUnit _ hunit
    _ = 16 := by simp


/-! ## Link the triangular minors to the explicit gauge/stabilizer vectors -/

def hh5GaugeMatrix : Matrix (Fin 32) (Fin 25 ⊕ Fin 25) (ZMod 2) :=
  fun i j =>
    match j with
    | Sum.inl q => (hh5Gauge i).1 q
    | Sum.inr q => (hh5Gauge i).2 q

def hh5GaugeRowMap : Fin 20 ⊕ Fin 12 → Fin 32
  | Sum.inl i => ⟨12 + (hh5GaugeTopRows i).val, by omega⟩
  | Sum.inr i => ⟨(hh5GaugeBottomRows i).val, by omega⟩

def hh5GaugeColMap : Fin 20 ⊕ Fin 12 → Fin 25 ⊕ Fin 25
  | Sum.inl i => Sum.inl (hh5GaugeTopCols i)
  | Sum.inr i => Sum.inr (hh5GaugeBottomCols i)

def hh5GaugeSub : Matrix (Fin 20 ⊕ Fin 12) (Fin 20 ⊕ Fin 12) (ZMod 2) :=
  hh5GaugeMatrix.submatrix hh5GaugeRowMap hh5GaugeColMap

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Source contract for `QecReproduction.hh5GaugeSub_eq` with the stated hypotheses. -/
lemma hh5GaugeSub_eq : hh5GaugeSub = hh5GaugeMinor.transpose := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Source contract for `QecReproduction.hh5GaugeSub_rank_eq` with the stated hypotheses. -/
lemma hh5GaugeSub_rank_eq : hh5GaugeMinor.rank = hh5GaugeSub.rank := by
  rw [hh5GaugeSub_eq, Matrix.rank_transpose]

/-- Source contract for `QecReproduction.hh5GaugeMatrix_rank` with the stated hypotheses. -/
lemma hh5GaugeMatrix_rank : hh5GaugeMatrix.rank = 32 := by
  apply le_antisymm
  · simpa using Matrix.rank_le_card_height hh5GaugeMatrix
  · calc
      32 = hh5GaugeMinor.rank := hh5GaugeMinor_rank.symm
      _ = hh5GaugeSub.rank := hh5GaugeSub_rank_eq
      _ ≤ hh5GaugeMatrix.rank := Matrix.rank_submatrix_le _ _ _

def hh5StabMatrix : Matrix (Fin 16) (Fin 25 ⊕ Fin 25) (ZMod 2) :=
  fun i j =>
    match j with
    | Sum.inl q => (hh5Stab i).1 q
    | Sum.inr q => (hh5Stab i).2 q

def hh5StabRowMap : Fin 12 ⊕ Fin 4 → Fin 16
  | Sum.inl i => ⟨4 + (hh5StabTopRows i).val, by omega⟩
  | Sum.inr i => ⟨(hh5StabBottomRows i).val, by omega⟩

def hh5StabColMap : Fin 12 ⊕ Fin 4 → Fin 25 ⊕ Fin 25
  | Sum.inl i => Sum.inl (hh5StabTopCols i)
  | Sum.inr i => Sum.inr (hh5StabBottomCols i)

def hh5StabSub : Matrix (Fin 12 ⊕ Fin 4) (Fin 12 ⊕ Fin 4) (ZMod 2) :=
  hh5StabMatrix.submatrix hh5StabRowMap hh5StabColMap

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Source contract for `QecReproduction.hh5StabSub_eq` with the stated hypotheses. -/
lemma hh5StabSub_eq : hh5StabSub = hh5StabMinor.transpose := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Source contract for `QecReproduction.hh5StabSub_rank_eq` with the stated hypotheses. -/
lemma hh5StabSub_rank_eq : hh5StabMinor.rank = hh5StabSub.rank := by
  rw [hh5StabSub_eq, Matrix.rank_transpose]

/-- Source contract for `QecReproduction.hh5StabMatrix_rank` with the stated hypotheses. -/
lemma hh5StabMatrix_rank : hh5StabMatrix.rank = 16 := by
  apply le_antisymm
  · simpa using Matrix.rank_le_card_height hh5StabMatrix
  · calc
      16 = hh5StabMinor.rank := hh5StabMinor_rank.symm
      _ = hh5StabSub.rank := hh5StabSub_rank_eq
      _ ≤ hh5StabMatrix.rank := Matrix.rank_submatrix_le _ _ _

noncomputable def hh5GaugeRank : Nat := hh5GaugeMatrix.rank
noncomputable def hh5StabilizerRank : Nat := hh5StabMatrix.rank
def hh5GaugePairs : Nat := 8

/-- Source contract for `QecReproduction.hh5GaugeRank_eq_thirtytwo` with the stated hypotheses. -/
theorem hh5GaugeRank_eq_thirtytwo : hh5GaugeRank = 32 := by
  unfold hh5GaugeRank
  exact hh5GaugeMatrix_rank

/-- Source contract for `QecReproduction.hh5StabilizerRank_eq_sixteen` with the stated hypotheses. -/
theorem hh5StabilizerRank_eq_sixteen : hh5StabilizerRank = 16 := by
  unfold hh5StabilizerRank
  exact hh5StabMatrix_rank

/-- Source contract for `QecReproduction.hh5_k_eq_one` with the stated hypotheses. -/
theorem hh5_k_eq_one : 25 - hh5StabilizerRank - hh5GaugePairs = 1 := by
  rw [hh5StabilizerRank_eq_sixteen]
  norm_num [hh5GaugePairs]

/-- Source contract for `QecReproduction.hh5StabilizerSet_subset_gaugeGroup` with the stated hypotheses. -/
theorem hh5StabilizerSet_subset_gaugeGroup :
    hh5StabilizerSet ⊆ hh5GaugeGroupSet := by
  intro p hp
  exact Or.inl hp

/-- Source contract for `QecReproduction.hh5StabilizerSubmodule_le_gaugeGroup` with the stated hypotheses. -/
theorem hh5StabilizerSubmodule_le_gaugeGroup :
    Submodule.span (ZMod 2) (Set.range hh5Stab) ≤
      Submodule.span (ZMod 2) (hh5StabilizerSet ∪ hh5GaugeSet) := by
  apply Submodule.span_mono
  intro p hp
  exact Or.inl hp

/-- Source contract for `QecReproduction.hh5_finite_facts` with the stated hypotheses. -/
theorem hh5_finite_facts :
    hh5Ledger.d = 5 ∧ hh5Ledger.data = 25 ∧
      hh5Ledger.syndromeAncillas = 12 ∧ hh5Ledger.flags = 20 ∧
      hh5Ledger.total = 57 ∧ hh5GaugeRank = 32 ∧
      hh5StabilizerRank = 16 ∧ 25 - hh5StabilizerRank - hh5GaugePairs = 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, hh5GaugeRank_eq_thirtytwo,
    hh5StabilizerRank_eq_sixteen, hh5_k_eq_one⟩

end QecReproduction
