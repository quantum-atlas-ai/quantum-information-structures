module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic
public import Qatlib.Concepts.CodingDecoding.CssTesters.CssCode
public import Qatlib.Concepts.CodingDecoding.CssRecovery.CodingDecoding

/-!
# General-`d` rotated-surface rank and distance

This file defines the intended data qubits, face checks, boundary half-checks,
X/Z support predicates, and the compatibility target for a rotated surface
code of arbitrary positive odd `d`.  The support formulas follow the
checkerboard rotated layout used by the finite `CssRotated3/5/7` tables:
even 2x2 faces for X, odd 2x2 faces for Z, with alternating boundary pairs.

The arbitrary-odd-`d` CSS compatibility

`rotatedCompat_of_odd : Odd d → RotatedCompat d`

is proved below by decomposing every check support into row and column axes
and checking the four face/boundary relative-position classes.  Explicit
triangular minors prove both rank formulas at `d = 3,5,7`, and the general
pivot/minor chain proves the rank formulas for every odd `d`.  The same file
proves the pure-X and pure-Z logical weight lower bounds and the combined
`cssDistance = d` for the rotated `CssData`; decoder remains open.  The finite
compatibility checks at `d = 3,5,7` are retained as consistency regressions.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

open Matrix
open Qatlib.Concepts.CodingDecoding.CssTesters
open Qatlib.Concepts.CodingDecoding.CssTesters.CssCode
open Qatlib.Concepts.CodingDecoding.CssTesters.CodingDecoding
open Qatlib.Concepts.CodingDecoding.CssRecovery

namespace QecReproduction

/-- Data qubits of the `d × d` rotated grid. -/
abbrev RotData (d : Nat) := Fin d × Fin d

/-- Parity (as an element of `ZMod 2`) of the intersection with data column `j`. -/
noncomputable def rotatedSurfaceGeneral_colParity {d : Nat} (S : Finset (RotData d)) (j : Fin d) : ZMod 2 :=
  ((S.filter (fun q => q.2 = j)).card : ZMod 2)

/-- Column parity of a vector on the data grid. -/
noncomputable def colParityVec {d : Nat} (x : RotData d → ZMod 2) (j : Fin d) : ZMod 2 :=
  ∑ i : Fin d, x (i, j)

/-- The support of a `ZMod 2`-valued vector. -/
noncomputable def rotSupport {d : Nat} (x : RotData d → ZMod 2) : Finset (RotData d) :=
  Finset.univ.filter (fun q => x q = 1)

/-- Source contract for `QecReproduction.colParity_eq_one_iff_odd` with the stated hypotheses. -/
lemma colParity_eq_one_iff_odd {d : Nat} (S : Finset (RotData d)) (j : Fin d) :
    rotatedSurfaceGeneral_colParity S j = 1 ↔ (S.filter (fun q => q.2 = j)).card % 2 = 1 := by
  rw [rotatedSurfaceGeneral_colParity, ZMod.natCast_eq_one_iff_odd, Nat.odd_iff]

/-- A `ZMod 2` element is either zero or one. -/
lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have hv : x.val = 0 ∨ x.val = 1 := by
    have := ZMod.val_lt x
    omega
  rcases hv with h | h
  · exact Or.inl ((ZMod.val_eq_zero x).mp h)
  · exact Or.inr ((ZMod.val_eq_one (by norm_num) x).mp h)

/-- Source contract for `QecReproduction.colParityVec_eq_support` with the stated hypotheses. -/
lemma colParityVec_eq_support {d : Nat} (x : RotData d → ZMod 2) (j : Fin d) :
    colParityVec x j = rotatedSurfaceGeneral_colParity (rotSupport x) j := by
  unfold colParityVec rotatedSurfaceGeneral_colParity rotSupport
  have hcard : ((Finset.univ : Finset (Fin d)).filter
      (fun i => x (i, j) = 1)).card =
      (((Finset.univ : Finset (RotData d)).filter
        (fun q => x q = 1)).filter (fun q => q.2 = j)).card := by
    refine Finset.card_bij (fun i _ => (i, j)) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp [hi]
    · intro a ha b hb h
      exact congrArg Prod.fst h
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      rcases q with ⟨a, b⟩
      simp only at hq
      refine ⟨a, ?_, ?_⟩
      · simpa [hq.2] using hq.1
      · apply Prod.ext
        · rfl
        · exact hq.2.symm
  rw [← hcard]
  rw [← Finset.sum_boole (p := fun i : Fin d => x (i, j) = 1) Finset.univ]
  apply Finset.sum_congr rfl
  intro i hi
  rcases zmod2_eq_zero_or_one (x (i, j)) with h | h <;> simp [h]

/-- Explicit row-major Nat key used by the local pivot arguments. -/
def rotDataKey {d : Nat} (q : RotData d) : Nat := q.1.val * d + q.2.val

/-- Lexicographic `(i,j)` order on data coordinates, transported from the
row-major index of `Fin (d*d)`.  This is the order used by the candidate
triangular pivot list. -/
noncomputable instance rotDataLinearOrder (d : Nat) : LinearOrder (RotData d) :=
  LinearOrder.lift' (fun q : RotData d => finProdFinEquiv q)
    (by
      intro a b h
      exact finProdFinEquiv.injective h)

/-- A face (2x2 cell) is indexed by its upper-left corner in the `d-1` grid. -/
abbrev RotFace (d : Nat) := Fin (d - 1) × Fin (d - 1)

/-- Face and boundary checks share one row-index type. -/
abbrev RotCheck (d : Nat) := RotFace d ⊕ Fin (d - 1)

/-- Checkerboard parity of a face. -/
def rotParity {d : Nat} (i : RotFace d) : Nat :=
  (i.1.val + i.2.val) % 2

/-- Embeddings of the `d-1` face grid into the `d` data grid. -/
def rotCast {d : Nat} [_neZerod : NeZero d] (i : Fin (d - 1)) : Fin d :=
  ⟨i.val, by have := i.isLt; omega⟩

def rotSucc {d : Nat} [_neZerod : NeZero d] (i : Fin (d - 1)) : Fin d :=
  ⟨i.val + 1, by have := i.isLt; omega⟩

def rotLast (d : Nat) [NeZero d] : Fin d :=
  ⟨d - 1, by have h : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d); omega⟩

/-- The four data qubits of a 2x2 face. -/
def rotFaceSupport {d : Nat} [NeZero d] (i : RotFace d) : Finset (RotData d) :=
  {(rotCast i.1, rotCast i.2), (rotCast i.1, rotSucc i.2),
    (rotSucc i.1, rotCast i.2), (rotSucc i.1, rotSucc i.2)}

/-- X boundary pair: right column on even `b`, left column on odd `b`. -/
def rotXBoundarySupport {d : Nat} [NeZero d] (b : Fin (d - 1)) : Finset (RotData d) :=
  if b.val % 2 = 0 then
    {(rotCast b, rotLast d), (rotSucc b, rotLast d)}
  else
    {(rotCast b, (0 : Fin d)), (rotSucc b, (0 : Fin d))}

/-- Z boundary pair: top row on even `b`, bottom row on odd `b`. -/
def rotZBoundarySupport {d : Nat} [NeZero d] (b : Fin (d - 1)) : Finset (RotData d) :=
  if b.val % 2 = 0 then
    {((0 : Fin d), rotCast b), ((0 : Fin d), rotSucc b)}
  else
    {(rotLast d, rotCast b), (rotLast d, rotSucc b)}

/-- X stabilizer support: even 2x2 faces and alternating boundary pairs. -/
def rotXSupport {d : Nat} [NeZero d] (i : RotCheck d) : Finset (RotData d) :=
  match i with
  | Sum.inl f => if rotParity f = 0 then rotFaceSupport f else ∅
  | Sum.inr b => rotXBoundarySupport b

/-- Z stabilizer support: odd 2x2 faces and alternating boundary pairs. -/
def rotZSupport {d : Nat} [NeZero d] (i : RotCheck d) : Finset (RotData d) :=
  match i with
  | Sum.inl f => if rotParity f = 1 then rotFaceSupport f else ∅
  | Sum.inr b => rotZBoundarySupport b

/-- One data row, as a finset of data coordinates. -/
noncomputable def rotRow (d : Nat) (i : Fin d) : Finset (RotData d) :=
  Finset.univ.filter (fun q => q.1 = i)

/-- One data column, as a finset of data coordinates. -/
noncomputable def rotColumn (d : Nat) (j : Fin d) : Finset (RotData d) :=
  Finset.univ.filter (fun q => q.2 = j)

/-- The horizontal Z-check sweep between columns `j` and `j+1`: all Z faces
whose 2x2 support uses columns `j,j+1`, plus the top boundary for even `j` or
the bottom boundary for odd `j`. -/
noncomputable def rotSweepChecks (d : Nat) [_neZerod : NeZero d]
    (j : Fin (d - 1)) : Finset (RotCheck d) :=
  (Finset.univ.filter (fun i : Fin (d - 1) =>
    (i.val + j.val) % 2 = 1)).image (fun i => Sum.inl (i, j)) ∪
    {Sum.inr j}

/-- Intended X check matrix. -/
def rotHx (d : Nat) [NeZero d] : Matrix (RotCheck d) (RotData d) (ZMod 2) :=
  fun i j => if j ∈ rotXSupport i then 1 else 0

/-- Intended Z check matrix. -/
def rotHz (d : Nat) [NeZero d] : Matrix (RotCheck d) (RotData d) (ZMod 2) :=
  fun i j => if j ∈ rotZSupport i then 1 else 0

/-- Candidate X-side pivot columns for general odd `d` (the formula is
verified for `d = 3,5,7,9,11` by `tools/check_rotated_rank.py`). -/
def rotXPivotPred (d : Nat) [_neZerod : NeZero d] (q : RotData d) : Prop :=
  q.1.val < d - 1 ∧
    ((q.1.val % 2 = 0 ∧ q.2.val % 2 = 0) ∨
      (q.1.val % 2 = 1 ∧ (q.2.val = 0 ∨ q.2.val % 2 = 1)))

/-- Candidate X pivot set, before choosing/ordering check rows. -/
noncomputable def rotXpivots (d : Nat) [NeZero d] : Finset (RotData d) := by
  classical
  exact Finset.univ.filter (rotXPivotPred d)

/-- The X check selected for a pivot column: boundary on the rightmost
column of an even data row or the leftmost column of an odd data row, and
the corresponding 2x2 face otherwise.  This is the row map of the candidate
general-`d` triangular order. -/
noncomputable def rotXrowOf (d : Nat) [NeZero d]
    (p : {q : RotData d // q ∈ rotXpivots d}) : RotCheck d := by
  classical
  let q := p.1
  have hpred : rotXPivotPred d q := (Finset.mem_filter.mp p.2).2
  have hi : q.1.val < d - 1 := hpred.1
  exact
    if h : q.2.val = d - 1 ∨ (q.1.val % 2 = 1 ∧ q.2.val = 0) then
      Sum.inr ⟨q.1.val, hi⟩
    else
      Sum.inl (⟨q.1.val, hi⟩,
        ⟨q.2.val, by
          have hjne : q.2.val ≠ d - 1 := by
            intro hj; exact h (Or.inl hj)
          have := q.2.isLt
          omega⟩)

/-- Source contract for `QecReproduction.rotXrowOf_pred` with the stated hypotheses. -/
lemma rotXrowOf_pred {d : Nat} [NeZero d]
    (p : {q : RotData d // q ∈ rotXpivots d}) : rotXPivotPred d p.1 := by
  classical
  exact (Finset.mem_filter.mp p.2).2

/-- Source contract for `QecReproduction.rotXrowOf_row_lt` with the stated hypotheses. -/
lemma rotXrowOf_row_lt {d : Nat} [NeZero d]
    (p : {q : RotData d // q ∈ rotXpivots d}) : p.1.1.val < d - 1 :=
  (rotXrowOf_pred p).1

/-- The boundary branch of `rotXrowOf`, with its row coordinate exposed. -/
lemma rotXrowOf_boundary_eq {d : Nat} [NeZero d]
    (p : {q : RotData d // q ∈ rotXpivots d})
    (h : p.1.2.val = d - 1 ∨ (p.1.1.val % 2 = 1 ∧ p.1.2.val = 0)) :
    rotXrowOf d p = Sum.inr ⟨p.1.1.val, rotXrowOf_row_lt p⟩ := by
  classical
  unfold rotXrowOf
  dsimp only
  rw [dite_eq_left h]

/-- The face branch of `rotXrowOf`, with its two face coordinates exposed. -/
lemma rotXrowOf_face_eq {d : Nat} [NeZero d]
    (p : {q : RotData d // q ∈ rotXpivots d})
    (h : ¬ (p.1.2.val = d - 1 ∨ (p.1.1.val % 2 = 1 ∧ p.1.2.val = 0))) :
    rotXrowOf d p = Sum.inl
      (⟨p.1.1.val, rotXrowOf_row_lt p⟩,
       ⟨p.1.2.val, by
         have hjne : p.1.2.val ≠ d - 1 := by
           intro hj; exact h (Or.inl hj)
         have := p.1.2.isLt
         omega⟩) := by
  classical
  unfold rotXrowOf
  dsimp only
  rw [dite_eq_right h]

/-- The selected face of a non-boundary pivot has even checkerboard parity. -/
lemma rotXrowOf_face_parity {d : Nat} [NeZero d]
    (p : {q : RotData d // q ∈ rotXpivots d})
    (h : ¬ (p.1.2.val = d - 1 ∨ (p.1.1.val % 2 = 1 ∧ p.1.2.val = 0))) :
    rotParity (⟨p.1.1.val, rotXrowOf_row_lt p⟩,
      ⟨p.1.2.val, by
        have hjne : p.1.2.val ≠ d - 1 := by
          intro hj; exact h (Or.inl hj)
        have := p.1.2.isLt
        omega⟩) = 0 := by
  have hp := rotXrowOf_pred p
  rcases hp.2 with ⟨he, hje⟩ | ⟨ho, hj0 | hjodd⟩
  · simp [rotParity]
    omega
  · exfalso
    exact h (Or.inr ⟨ho, hj0⟩)
  · simp [rotParity]
    omega

/-- Source contract for `QecReproduction.rotDataKey_eq_finProd` with the stated hypotheses. -/
lemma rotDataKey_eq_finProd {d : Nat} (q : RotData d) :
    rotDataKey q = (finProdFinEquiv q).val := by
  simp [rotDataKey, finProdFinEquiv, Nat.mul_comm, Nat.add_comm]

/-- Source contract for `QecReproduction.rotDataKey_injective` with the stated hypotheses. -/
lemma rotDataKey_injective {d : Nat} : Function.Injective (rotDataKey (d := d)) := by
  intro a b h
  apply finProdFinEquiv.injective
  apply Fin.ext
  simpa [rotDataKey_eq_finProd] using h

/-- Source contract for `QecReproduction.rotDataKey_le_iff` with the stated hypotheses. -/
lemma rotDataKey_le_iff {d : Nat} (a b : RotData d) :
    rotDataKey a ≤ rotDataKey b ↔
      (finProdFinEquiv a).val ≤ (finProdFinEquiv b).val := by
  rw [rotDataKey_eq_finProd, rotDataKey_eq_finProd]

/-- The row-major key order as an explicit relation, used to sort pivots. -/
def rotDataKeyLE {d : Nat} (a b : RotData d) : Prop :=
  rotDataKey a ≤ rotDataKey b

instance rotDataKeyLE_isTrans (d : Nat) : IsTrans (RotData d) (rotDataKeyLE (d := d)) where
  trans := by
    intro a b c hab hbc
    exact le_trans hab hbc

instance rotDataKeyLE_antisymm (d : Nat) : Std.Antisymm (rotDataKeyLE (d := d)) where
  antisymm := by
    intro a b hab hba
    exact rotDataKey_injective (le_antisymm hab hba)

instance rotDataKeyLE_total (d : Nat) : Std.Total (rotDataKeyLE (d := d)) where
  total := by
    intro a b
    exact le_total (rotDataKey a) (rotDataKey b)

instance rotDataKeyLE_decidable (d : Nat) : DecidableRel (rotDataKeyLE (d := d)) :=
  fun a b => decidable_of_iff (rotDataKey a ≤ rotDataKey b) (by rfl)

/-- Explicit list of candidate X pivots ordered by `rotDataKey`. -/
noncomputable def rotXpivotList (d : Nat) [NeZero d] : List (RotData d) :=
  (rotXpivots d).sort (rotDataKeyLE (d := d))

/-- Source contract for `QecReproduction.rotXpivotList_length` with the stated hypotheses. -/
lemma rotXpivotList_length {d : Nat} [NeZero d] :
    (rotXpivotList d).length = (rotXpivots d).card := by
  simp [rotXpivotList]

/-- Source contract for `QecReproduction.rotXpivotList_nodup` with the stated hypotheses. -/
lemma rotXpivotList_nodup {d : Nat} [NeZero d] :
    (rotXpivotList d).Nodup :=
  Finset.sort_nodup (rotXpivots d) (rotDataKeyLE (d := d))

/-- The pivot at a list position. -/
noncomputable def rotXpivotAt (d : Nat) [NeZero d]
    (i : Fin (rotXpivotList d).length) : RotData d :=
  (rotXpivotList d).get i

/-- The same pivot, packaged as a member of `rotXpivots`. -/
noncomputable def rotXpivotSub (d : Nat) [NeZero d]
    (i : Fin (rotXpivotList d).length) :
    {q : RotData d // q ∈ rotXpivots d} :=
  ⟨rotXpivotAt d i, by
    have h : rotXpivotAt d i ∈ rotXpivotList d := by
      simp [rotXpivotAt]
    exact (Finset.mem_sort (r := rotDataKeyLE (d := d))).mp h⟩

/-- The explicit sorted list is strictly increasing in the row-major key. -/
lemma rotXpivotAt_key_lt {d : Nat} [NeZero d]
    {i j : Fin (rotXpivotList d).length} (hij : i < j) :
    rotDataKey (rotXpivotAt d i) < rotDataKey (rotXpivotAt d j) := by
  have hpair : List.Pairwise (rotDataKeyLE (d := d)) (rotXpivotList d) :=
    Finset.pairwise_sort (rotXpivots d) (rotDataKeyLE (d := d))
  have hle : rotDataKey (rotXpivotAt d i) ≤ rotDataKey (rotXpivotAt d j) := by
    simpa [rotXpivotAt, rotDataKeyLE] using hpair.rel_get_of_lt hij
  refine lt_of_le_of_ne hle ?_
  intro heq
  have hget : rotXpivotAt d i = rotXpivotAt d j :=
    rotDataKey_injective heq
  have hnd : (rotXpivotList d).Nodup := rotXpivotList_nodup
  have : i = j := hnd.get_inj_iff.mp (by simpa [rotXpivotAt] using hget)
  exact (ne_of_lt hij) this

/-- Candidate X triangular minor, with rows selected by `rotXrowOf` and
columns in the explicit key-sorted order. -/
noncomputable def rotXMinor (d : Nat) [NeZero d] :
    Matrix (Fin (rotXpivotList d).length) (Fin (rotXpivotList d).length) (ZMod 2) :=
  fun i j => rotHx d (rotXrowOf d (rotXpivotSub d i)) (rotXpivotAt d j)

/-- Candidate Z-side pivot columns for general odd `d`. -/
def rotZPivotPred (d : Nat) [_neZerod : NeZero d] (q : RotData d) : Prop :=
  (q.1.val = 0 ∧ q.2.val < d - 1) ∨
    (1 ≤ q.1.val ∧ q.2.val < d - 1 ∧
      ((q.1.val % 2 = 1 ∧ q.2.val % 2 = 0) ∨
        (q.1.val % 2 = 0 ∧ q.2.val % 2 = 1)))

/-- Candidate Z pivot set, before choosing/ordering check rows. -/
noncomputable def rotZpivots (d : Nat) [NeZero d] : Finset (RotData d) := by
  classical
  exact Finset.univ.filter (rotZPivotPred d)

/-- The Z check selected for a pivot column: a top-row boundary on even
columns of the first data row, bottom-row boundary on the last data row, and
the corresponding odd 2x2 face otherwise. -/
noncomputable def rotZrowOf (d : Nat) [NeZero d]
    (p : {q : RotData d // q ∈ rotZpivots d}) : RotCheck d := by
  classical
  let q := p.1
  have hpred : rotZPivotPred d q := (Finset.mem_filter.mp p.2).2
  have hj : q.2.val < d - 1 := by
    rcases hpred with h0 | h1
    · exact h0.2
    · exact h1.2.1
  exact
    if h : (q.1.val = 0 ∧ q.2.val % 2 = 0) ∨ q.1.val = d - 1 then
      Sum.inr ⟨q.2.val, hj⟩
    else
      Sum.inl (⟨q.1.val, by
        by_contra hnot
        have heq : q.1.val = d - 1 := by
          have := q.1.isLt
          omega
        exact h (Or.inr heq)⟩,
        ⟨q.2.val, hj⟩)

/-- Source contract for `QecReproduction.rotZrowOf_pred` with the stated hypotheses. -/
lemma rotZrowOf_pred {d : Nat} [NeZero d]
    (p : {q : RotData d // q ∈ rotZpivots d}) : rotZPivotPred d p.1 := by
  classical
  exact (Finset.mem_filter.mp p.2).2

/-- Source contract for `QecReproduction.rotZrowOf_col_lt` with the stated hypotheses. -/
lemma rotZrowOf_col_lt {d : Nat} [NeZero d]
    (p : {q : RotData d // q ∈ rotZpivots d}) : p.1.2.val < d - 1 := by
  rcases rotZrowOf_pred p with h0 | h1
  · exact h0.2
  · exact h1.2.1

/-- Source contract for `QecReproduction.rotZrowOf_boundary_eq` with the stated hypotheses. -/
lemma rotZrowOf_boundary_eq {d : Nat} [NeZero d]
    (p : {q : RotData d // q ∈ rotZpivots d})
    (h : (p.1.1.val = 0 ∧ p.1.2.val % 2 = 0) ∨ p.1.1.val = d - 1) :
    rotZrowOf d p = Sum.inr ⟨p.1.2.val, rotZrowOf_col_lt p⟩ := by
  classical
  unfold rotZrowOf
  dsimp only
  rw [dite_eq_left h]

/-- Source contract for `QecReproduction.rotZrowOf_face_eq` with the stated hypotheses. -/
lemma rotZrowOf_face_eq {d : Nat} [NeZero d]
    (p : {q : RotData d // q ∈ rotZpivots d})
    (h : ¬ ((p.1.1.val = 0 ∧ p.1.2.val % 2 = 0) ∨ p.1.1.val = d - 1)) :
    rotZrowOf d p = Sum.inl
      (⟨p.1.1.val, by
        by_contra hnot
        have heq : p.1.1.val = d - 1 := by
          have := p.1.1.isLt
          omega
        exact h (Or.inr heq)⟩,
       ⟨p.1.2.val, rotZrowOf_col_lt p⟩) := by
  classical
  unfold rotZrowOf
  dsimp only
  rw [dite_eq_right h]

/-- Source contract for `QecReproduction.rotZrowOf_face_parity` with the stated hypotheses. -/
lemma rotZrowOf_face_parity {d : Nat} [NeZero d]
    (p : {q : RotData d // q ∈ rotZpivots d})
    (h : ¬ ((p.1.1.val = 0 ∧ p.1.2.val % 2 = 0) ∨ p.1.1.val = d - 1)) :
    rotParity (⟨p.1.1.val, by
        by_contra hnot
        have heq : p.1.1.val = d - 1 := by
          have := p.1.1.isLt
          omega
        exact h (Or.inr heq)⟩,
      ⟨p.1.2.val, rotZrowOf_col_lt p⟩) = 1 := by
  have hp := rotZrowOf_pred p
  rcases hp with ⟨hi0, hj⟩ | ⟨hi1, hj, hpar⟩
  · have hjodd : p.1.2.val % 2 = 1 := by
      by_contra hne
      have h0 : p.1.2.val % 2 = 0 := by omega
      exact h (Or.inl ⟨hi0, h0⟩)
    simp [rotParity, hi0, hjodd]
  · rcases hpar with ⟨hio, hje⟩ | ⟨hie, hjo⟩
    · simp [rotParity]
      omega
    · simp [rotParity]
      omega

/-- Compatibility target for the general rotated-surface family. -/
def RotatedCompat (d : Nat) [NeZero d] : Prop :=
  rotHx d * (rotHz d)ᵀ = 0

/-- A boundary path of length `d`; the intended weight-`d` logical witness. -/
def rotBoundaryPath (d : Nat) [NeZero d] : Finset (RotData d) :=
  Finset.univ.image fun c : Fin d => ((0 : Fin d), c)

/-- A support with odd intersection with every column has at least one qubit
in each of the `d` disjoint columns, hence weight at least `d`. -/
theorem card_ge_of_column_odd {d : Nat} (S : Finset (Fin d × Fin d))
    (h : ∀ j : Fin d, (S.filter (fun q => q.2 = j)).card % 2 = 1) :
    d ≤ S.card := by
  classical
  have hcard : S.card = ∑ j : Fin d, (S.filter (fun q => q.2 = j)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (s := S)
      (t := (Finset.univ : Finset (Fin d)))
      (f := fun q : Fin d × Fin d => q.2)]
    simp
  have hpos : ∀ j : Fin d, 1 ≤ (S.filter (fun q => q.2 = j)).card := by
    intro j
    have := h j
    omega
  calc
    d = ∑ _j : Fin d, (1 : Nat) := by simp
    _ ≤ ∑ j : Fin d, (S.filter (fun q => q.2 = j)).card := by
      apply Finset.sum_le_sum
      intro j hj
      exact hpos j
    _ = S.card := hcard.symm

/-- The logical target: path lies in the X kernel and outside the Z row span. -/
def RotatedLogicalTarget (d : Nat) [NeZero d] : Prop :=
  (rotHz d *ᵥ (fun q => if q ∈ rotBoundaryPath d then (1 : ZMod 2) else 0)) = 0 ∧
  (fun q => if q ∈ rotBoundaryPath d then 1 else 0) ∉
    LinearMap.range (Matrix.mulVecLin (rotHx d)ᵀ)


/-- A consecutive pair of grid coordinates, used as one axis of a check. -/
def rotPair {d : Nat} [NeZero d] (a : Fin (d - 1)) : Finset (Fin d) :=
  {rotCast a, rotSucc a}

/-- Source contract for `QecReproduction.rotFaceSupport_code_ge` with the stated hypotheses. -/
lemma rotFaceSupport_code_ge {d : Nat} [NeZero d] (i j : Fin (d - 1))
    {q : RotData d} (hq : q ∈ rotFaceSupport (i, j)) :
    rotDataKey (rotCast i, rotCast j) ≤ rotDataKey q := by
  simp only [rotFaceSupport, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact le_rfl
  · simp [rotDataKey, rotCast, rotSucc]
  · simp [rotDataKey, rotCast, rotSucc]
    exact Nat.mul_le_mul_right d (by omega)
  · simp [rotDataKey, rotCast, rotSucc]
    exact Nat.add_le_add (Nat.mul_le_mul_right d (by omega)) (Nat.le_succ j)

/-- Source contract for `QecReproduction.rotZBoundarySupport_code_ge` with the stated hypotheses. -/
lemma rotZBoundarySupport_code_ge {d : Nat} [NeZero d] (b : Fin (d - 1))
    {q : RotData d} (hq : q ∈ rotZBoundarySupport b) :
    rotDataKey ((if b.val % 2 = 0 then (0 : Fin d) else rotLast d),
      rotCast b) ≤ rotDataKey q := by
  by_cases hb : b.val % 2 = 0
  · have hq' : q = ((0 : Fin d), rotCast b) ∨
        q = ((0 : Fin d), rotSucc b) := by
      simpa [rotZBoundarySupport, hb] using hq
    rcases hq' with rfl | rfl
    · simp [rotDataKey, hb, rotCast]
    · simp [rotDataKey, hb, rotCast, rotSucc]
  · have hq' : q = (rotLast d, rotCast b) ∨
        q = (rotLast d, rotSucc b) := by
      simpa [rotZBoundarySupport, hb] using hq
    rcases hq' with rfl | rfl
    · simp [rotDataKey, hb, rotCast, rotLast]
    · simp [rotDataKey, hb, rotCast, rotSucc, rotLast]

/-- Source contract for `QecReproduction.rotZpivots_boundary_row` with the stated hypotheses. -/
lemma rotZpivots_boundary_row {d : Nat} [NeZero d] (hd : d % 2 = 1)
    (p : {q : RotData d // q ∈ rotZpivots d})
    (h : (p.1.1.val = 0 ∧ p.1.2.val % 2 = 0) ∨ p.1.1.val = d - 1) :
    p.1.1.val = if p.1.2.val % 2 = 0 then 0 else d - 1 := by
  have hp := rotZrowOf_pred p
  by_cases hj : p.1.2.val % 2 = 0
  · rcases h with ⟨hi0, _⟩ | hi_last
    · simp [hj, hi0]
    · exfalso
      rcases hp with ⟨hi0, hjlt⟩ | ⟨hi1, hjlt, hpar⟩
      · omega
      · rcases hpar with ⟨hio, hje⟩ | ⟨hie, hjo⟩
        · omega
        · omega
  · have hjodd : p.1.2.val % 2 = 1 := by omega
    rcases h with ⟨hi0, hje⟩ | hi_last
    · omega
    · simp [hjodd, hi_last]

/-- Source contract for `QecReproduction.rotZrowOf_support_ge` with the stated hypotheses. -/
lemma rotZrowOf_support_ge {d : Nat} [NeZero d] (hd : d % 2 = 1)
    (p : {q : RotData d // q ∈ rotZpivots d}) {q : RotData d}
    (hq : q ∈ rotZSupport (rotZrowOf d p)) :
    rotDataKey p.1 ≤ rotDataKey q := by
  classical
  by_cases hb : (p.1.1.val = 0 ∧ p.1.2.val % 2 = 0) ∨
      p.1.1.val = d - 1
  · rw [rotZrowOf_boundary_eq p hb] at hq
    simp only [rotZSupport] at hq
    have h := rotZBoundarySupport_code_ge
      (d := d) ⟨p.1.2.val, rotZrowOf_col_lt p⟩ hq
    have hrow := rotZpivots_boundary_row hd p hb
    have hkey : rotDataKey p.1 =
        rotDataKey ((if p.1.2.val % 2 = 0 then (0 : Fin d) else rotLast d),
          rotCast ⟨p.1.2.val, rotZrowOf_col_lt p⟩) := by
      by_cases hp0 : p.1.2.val % 2 = 0 <;>
        simp [rotDataKey, rotCast, rotLast, hrow, hp0]
    rw [hkey]
    exact h
  · rw [rotZrowOf_face_eq p hb] at hq
    have hpar := rotZrowOf_face_parity p hb
    simp only [rotZSupport, hpar] at hq
    have h := rotFaceSupport_code_ge
      (d := d) ⟨p.1.1.val, by
        by_contra hnot
        have heq : p.1.1.val = d - 1 := by
          have := p.1.1.isLt
          omega
        exact hb (Or.inr heq)⟩
      ⟨p.1.2.val, rotZrowOf_col_lt p⟩ hq
    simpa [rotDataKey, rotCast] using h

/-- Source contract for `QecReproduction.rotXBoundarySupport_code_ge` with the stated hypotheses. -/
lemma rotXBoundarySupport_code_ge {d : Nat} [NeZero d] (b : Fin (d - 1))
    {q : RotData d} (hq : q ∈ rotXBoundarySupport b) :
    rotDataKey (rotCast b,
      if b.val % 2 = 0 then rotLast d else (0 : Fin d)) ≤ rotDataKey q := by
  by_cases hb : b.val % 2 = 0
  · have hq' : q = (rotCast b, rotLast d) ∨ q = (rotSucc b, rotLast d) := by
      simpa [rotXBoundarySupport, hb] using hq
    rcases hq' with rfl | rfl
    · simp [rotDataKey, hb, rotCast, rotLast]
    · have h : b.val * d + (d - 1) ≤ (b.val + 1) * d + (d - 1) :=
        Nat.add_le_add_right (Nat.mul_le_mul_right d (by omega)) _
      simpa [rotDataKey, hb, rotCast, rotSucc, rotLast] using h
  · have hq' : q = (rotCast b, (0 : Fin d)) ∨ q = (rotSucc b, (0 : Fin d)) := by
      simpa [rotXBoundarySupport, hb] using hq
    rcases hq' with rfl | rfl
    · simp [rotDataKey, hb, rotCast]
    · have h : b.val * d + 0 ≤ (b.val + 1) * d + 0 :=
        Nat.mul_le_mul_right d (by omega)
      simpa [rotDataKey, hb, rotCast, rotSucc] using h

/-- Source contract for `QecReproduction.rotXpivots_boundary_edge` with the stated hypotheses. -/
lemma rotXpivots_boundary_edge {d : Nat} [NeZero d]
    (hd : d % 2 = 1)
    (p : {q : RotData d // q ∈ rotXpivots d})
    (h : p.1.2.val = d - 1 ∨
      (p.1.1.val % 2 = 1 ∧ p.1.2.val = 0)) :
    p.1.2.val = if p.1.1.val % 2 = 0 then d - 1 else 0 := by
  have hp := rotXrowOf_pred p
  rcases hp.2 with ⟨he, hje⟩ | ⟨ho, hj0 | hjodd⟩
  · rcases h with hj | ⟨ho', _⟩
    · simp [he, hj]
    · omega
  · rcases h with hj | ⟨_, hj0'⟩
    · omega
    · simp [ho, hj0']
  · rcases h with hj | ⟨_, hj0'⟩ <;> omega

/-- Source contract for `QecReproduction.rotZpivot_mem_row_support` with the stated hypotheses. -/
lemma rotZpivot_mem_row_support {d : Nat} [NeZero d] (hd : d % 2 = 1)
    (p : {q : RotData d // q ∈ rotZpivots d}) :
    p.1 ∈ rotZSupport (rotZrowOf d p) := by
  classical
  by_cases hb : (p.1.1.val = 0 ∧ p.1.2.val % 2 = 0) ∨
      p.1.1.val = d - 1
  · rw [rotZrowOf_boundary_eq p hb]
    have hrow := rotZpivots_boundary_row hd p hb
    by_cases hp0 : p.1.2.val % 2 = 0
    · simp [rotZSupport, rotZBoundarySupport, hp0, rotCast]
      left
      ext <;> simp [hrow, hp0]
    · simp [rotZSupport, rotZBoundarySupport, hp0, rotCast, rotLast]
      left
      ext <;> simp [hrow, hp0]
  · rw [rotZrowOf_face_eq p hb]
    have hpar := rotZrowOf_face_parity p hb
    simp [rotZSupport, rotFaceSupport, hpar, rotCast]

/-- Every data qubit in the support of the selected X check is at or after
its pivot in the `rotDataKey` order. -/
lemma rotXrowOf_support_ge {d : Nat} [NeZero d] (hd : d % 2 = 1)
    (p : {q : RotData d // q ∈ rotXpivots d}) {q : RotData d}
    (hq : q ∈ rotXSupport (rotXrowOf d p)) :
    rotDataKey p.1 ≤ rotDataKey q := by
  classical
  by_cases hb : p.1.2.val = d - 1 ∨
      (p.1.1.val % 2 = 1 ∧ p.1.2.val = 0)
  · rw [rotXrowOf_boundary_eq p hb] at hq
    simp only [rotXSupport] at hq
    have h := rotXBoundarySupport_code_ge
      (d := d) ⟨p.1.1.val, rotXrowOf_row_lt p⟩ hq
    have hedge := rotXpivots_boundary_edge hd p hb
    have hkey : rotDataKey p.1 =
        rotDataKey (rotCast ⟨p.1.1.val, rotXrowOf_row_lt p⟩,
          if p.1.1.val % 2 = 0 then rotLast d else 0) := by
      by_cases hp0 : p.1.1.val % 2 = 0 <;>
        simp [rotDataKey, rotCast, rotLast, hedge, hp0]
    rw [hkey]
    exact h
  · rw [rotXrowOf_face_eq p hb] at hq
    have hpar := rotXrowOf_face_parity p hb
    simp only [rotXSupport, hpar] at hq
    have h := rotFaceSupport_code_ge
      (d := d) ⟨p.1.1.val, rotXrowOf_row_lt p⟩
      ⟨p.1.2.val, by
        have hjne : p.1.2.val ≠ d - 1 := by
          intro hj; exact hb (Or.inl hj)
        have := p.1.2.isLt
        omega⟩ hq
    simpa [rotDataKey, rotCast] using h

/-- Source contract for `QecReproduction.rotXpivot_mem_row_support` with the stated hypotheses. -/
lemma rotXpivot_mem_row_support {d : Nat} [NeZero d] (hd : d % 2 = 1)
    (p : {q : RotData d // q ∈ rotXpivots d}) :
    p.1 ∈ rotXSupport (rotXrowOf d p) := by
  classical
  by_cases hb : p.1.2.val = d - 1 ∨
      (p.1.1.val % 2 = 1 ∧ p.1.2.val = 0)
  · rw [rotXrowOf_boundary_eq p hb]
    have hedge := rotXpivots_boundary_edge hd p hb
    by_cases hp0 : p.1.1.val % 2 = 0
    · simp [rotXSupport, rotXBoundarySupport, hp0, rotCast, rotLast]
      left
      ext <;> simp [hedge, hp0]
    · simp [rotXSupport, rotXBoundarySupport, hp0, rotCast]
      left
      ext <;> simp [hedge, hp0]
  · rw [rotXrowOf_face_eq p hb]
    have hpar := rotXrowOf_face_parity p hb
    simp [rotXSupport, rotFaceSupport, hpar, rotCast]

/-- Source contract for `QecReproduction.rotXMinor_diag` with the stated hypotheses. -/
lemma rotXMinor_diag {d : Nat} [NeZero d] (hd : d % 2 = 1)
    (i : Fin (rotXpivotList d).length) : rotXMinor d i i = 1 := by
  unfold rotXMinor
  have h := rotXpivot_mem_row_support hd (rotXpivotSub d i)
  simpa [rotXpivotSub, rotXpivotAt, rotHx] using h

/-- Source contract for `QecReproduction.rotXMinor_lower_zero` with the stated hypotheses. -/
lemma rotXMinor_lower_zero {d : Nat} [NeZero d] (hd : d % 2 = 1)
    {i j : Fin (rotXpivotList d).length} (hij : j < i) :
    rotXMinor d i j = 0 := by
  unfold rotXMinor
  by_contra hne
  have hmem : rotXpivotAt d j ∈
      rotXSupport (rotXrowOf d (rotXpivotSub d i)) := by
    by_contra hnot
    simp [rotHx, hnot] at hne
  have hkey := rotXrowOf_support_ge hd (rotXpivotSub d i) hmem
  have hkey' : rotDataKey (rotXpivotAt d i) ≤ rotDataKey (rotXpivotAt d j) := by
    simpa [rotXpivotSub] using hkey
  have hlt := rotXpivotAt_key_lt hij
  omega

/-- Source contract for `QecReproduction.rotXMinor_blockTriangular` with the stated hypotheses. -/
lemma rotXMinor_blockTriangular {d : Nat} [NeZero d] (hd : d % 2 = 1) :
    (rotXMinor d).BlockTriangular id := by
  intro i j hij
  exact rotXMinor_lower_zero hd hij

/-- Source contract for `QecReproduction.rotXMinor_det` with the stated hypotheses. -/
lemma rotXMinor_det {d : Nat} [NeZero d] (hd : d % 2 = 1) :
    (rotXMinor d).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (rotXMinor_blockTriangular hd)]
  simp [rotXMinor_diag hd]

/-- Source contract for `QecReproduction.rotXMinor_isUnit` with the stated hypotheses. -/
lemma rotXMinor_isUnit {d : Nat} [NeZero d] (hd : d % 2 = 1) :
    IsUnit (rotXMinor d) := by
  rw [Matrix.isUnit_iff_isUnit_det, rotXMinor_det hd]
  exact isUnit_one

/-- Source contract for `QecReproduction.rotXMinor_rank` with the stated hypotheses. -/
lemma rotXMinor_rank {d : Nat} [NeZero d] (hd : d % 2 = 1) :
    (rotXMinor d).rank = (rotXpivotList d).length := by
  rw [Matrix.rank_of_isUnit _ (rotXMinor_isUnit hd)]
  simp

/-- Source contract for `QecReproduction.rotXMinor_eq_submatrix` with the stated hypotheses. -/
lemma rotXMinor_eq_submatrix {d : Nat} [NeZero d] :
    rotXMinor d = (rotHx d).submatrix
      (fun i => rotXrowOf d (rotXpivotSub d i)) (rotXpivotAt d) := rfl

/-- Source contract for `QecReproduction.rotXpivotList_length_le_rank_rotHx` with the stated hypotheses. -/
lemma rotXpivotList_length_le_rank_rotHx {d : Nat} [NeZero d]
    (hd : d % 2 = 1) :
    (rotXpivotList d).length ≤ (rotHx d).rank := by
  have h := Matrix.rank_submatrix_le (rotHx d)
    (fun i => rotXrowOf d (rotXpivotSub d i)) (rotXpivotAt d)
  rwa [← rotXMinor_eq_submatrix, rotXMinor_rank hd] at h

/-- Source contract for `QecReproduction.rotXpivotPred_of_even_face` with the stated hypotheses. -/
lemma rotXpivotPred_of_even_face {d : Nat} [NeZero d]
    {i j : Fin (d - 1)} (h : rotParity (i, j) = 0) :
    rotXPivotPred d (rotCast i, rotCast j) := by
  have hmod : (i.val + j.val) % 2 = 0 := by
    simpa [rotParity] using h
  have hi : i.val % 2 = 0 ∨ i.val % 2 = 1 := by omega
  rcases hi with hi | hi
  · have hj : j.val % 2 = 0 := by omega
    simp [rotXPivotPred, rotCast, hi, hj]
  · have hj : j.val % 2 = 1 := by omega
    simp [rotXPivotPred, rotCast, hi, hj]

/-- Source contract for `QecReproduction.rotXpivotPred_of_boundary` with the stated hypotheses. -/
lemma rotXpivotPred_of_boundary {d : Nat} [NeZero d] (hd : d % 2 = 1)
    (b : Fin (d - 1)) :
    rotXPivotPred d
      (rotCast b, if b.val % 2 = 0 then rotLast d else (0 : Fin d)) := by
  have hlast : (d - 1) % 2 = 0 := by omega
  by_cases hb : b.val % 2 = 0
  · simp [rotXPivotPred, rotCast, rotLast, hb, hlast]
  · have hb1 : b.val % 2 = 1 := by omega
    simp [rotXPivotPred, rotCast, hb1]

/-- Source contract for `QecReproduction.rotXrowOf_face_eq_of_coords` with the stated hypotheses. -/
lemma rotXrowOf_face_eq_of_coords {d : Nat} [NeZero d]
    (p : {q : RotData d // q ∈ rotXpivots d}) (i j : Fin (d - 1))
    (hp : p.1 = (rotCast i, rotCast j))
    (hpar : rotParity (i, j) = 0) :
    rotXrowOf d p = Sum.inl (i, j) := by
  have hb : ¬ (p.1.2.val = d - 1 ∨
      (p.1.1.val % 2 = 1 ∧ p.1.2.val = 0)) := by
    intro h
    rw [hp] at h
    simp [rotCast] at h
    rcases h with h | ⟨hi, hj⟩
    · omega
    · have : rotParity (i, j) = 1 := by
        simp [rotParity, hi, hj]
      omega
  rw [rotXrowOf_face_eq p hb]
  congr 1
  ext <;> simp [hp, rotCast]

/-- Source contract for `QecReproduction.rotXrowOf_boundary_eq_of_coords` with the stated hypotheses. -/
lemma rotXrowOf_boundary_eq_of_coords {d : Nat} [NeZero d]
    (p : {q : RotData d // q ∈ rotXpivots d}) (b : Fin (d - 1))
    (hp : p.1 = (rotCast b,
      if b.val % 2 = 0 then rotLast d else (0 : Fin d))) :
    rotXrowOf d p = Sum.inr b := by
  have hb : p.1.2.val = d - 1 ∨
      (p.1.1.val % 2 = 1 ∧ p.1.2.val = 0) := by
    rw [hp]
    by_cases hb0 : b.val % 2 = 0
    · left
      simp [hb0, rotLast]
    · right
      constructor
      · simp [rotCast]
        omega
      · simp [hb0]
  rw [rotXrowOf_boundary_eq p hb]
  congr 1
  ext
  simp [hp, rotCast]

/-- Source contract for `QecReproduction.rotXpivot_mem_of_pred` with the stated hypotheses. -/
lemma rotXpivot_mem_of_pred {d : Nat} [NeZero d] {q : RotData d}
    (h : rotXPivotPred d q) : q ∈ rotXpivots d := by
  classical
  simp [rotXpivots, h]

/-- Source contract for `QecReproduction.exists_rotXpivotSub_eq_of_mem` with the stated hypotheses. -/
lemma exists_rotXpivotSub_eq_of_mem {d : Nat} [NeZero d] {q : RotData d}
    (hq : q ∈ rotXpivots d) :
    ∃ i : Fin (rotXpivotList d).length,
      rotXpivotSub d i = ⟨q, hq⟩ := by
  have hmem : q ∈ rotXpivotList d := by
    rw [rotXpivotList]
    exact (Finset.mem_sort (r := rotDataKeyLE (d := d))).mpr hq
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hmem
  refine ⟨i, ?_⟩
  apply Subtype.ext
  simpa [rotXpivotSub, rotXpivotAt] using hi

/-- Row selected by a pivot list position. -/
noncomputable def rotXselectedRow (d : Nat) [NeZero d]
    (i : Fin (rotXpivotList d).length) : RotData d → ZMod 2 :=
  (rotHx d).row (rotXrowOf d (rotXpivotSub d i))

/-- The finite set of selected row vectors. -/
noncomputable def rotXselectedRowFinset (d : Nat) [NeZero d] :
    Finset (RotData d → ZMod 2) := by
  classical
  exact Finset.univ.image (rotXselectedRow d)

/-- Every X row is either zero or one of the selected pivot rows. -/
lemma rotXrow_eq_zero_or_selected {d : Nat} [NeZero d] (hd : d % 2 = 1)
    (r : RotCheck d) :
    (rotHx d).row r = 0 ∨
      ∃ i : Fin (rotXpivotList d).length,
        rotXrowOf d (rotXpivotSub d i) = r := by
  cases r with
  | inl f =>
      rcases f with ⟨i, j⟩
      by_cases hpar : rotParity (i, j) = 0
      · right
        let q : RotData d := (rotCast i, rotCast j)
        have hp : rotXPivotPred d q := rotXpivotPred_of_even_face hpar
        have hq : q ∈ rotXpivots d := rotXpivot_mem_of_pred hp
        let p : {q : RotData d // q ∈ rotXpivots d} := ⟨q, hq⟩
        have hrow : rotXrowOf d p = Sum.inl (i, j) := by
          apply rotXrowOf_face_eq_of_coords p i j
          · rfl
          · exact hpar
        obtain ⟨k, hk⟩ := exists_rotXpivotSub_eq_of_mem hq
        refine ⟨k, ?_⟩
        rw [hk]
        exact hrow
      · left
        funext q
        simp [Matrix.row, rotHx, rotXSupport, hpar]
  | inr b =>
      right
      let q : RotData d :=
        (rotCast b, if b.val % 2 = 0 then rotLast d else (0 : Fin d))
      have hp : rotXPivotPred d q := rotXpivotPred_of_boundary hd b
      have hq : q ∈ rotXpivots d := rotXpivot_mem_of_pred hp
      let p : {q : RotData d // q ∈ rotXpivots d} := ⟨q, hq⟩
      have hrow : rotXrowOf d p = Sum.inr b := by
        apply rotXrowOf_boundary_eq_of_coords p b
        · rfl
      obtain ⟨k, hk⟩ := exists_rotXpivotSub_eq_of_mem hq
      refine ⟨k, ?_⟩
      rw [hk]
      exact hrow

/-- Source contract for `QecReproduction.rotXrow_mem_span_selected` with the stated hypotheses. -/
lemma rotXrow_mem_span_selected {d : Nat} [NeZero d] (hd : d % 2 = 1)
    (r : RotCheck d) :
    (rotHx d).row r ∈ Submodule.span (ZMod 2)
      ((rotXselectedRowFinset d : Finset (RotData d → ZMod 2)) :
        Set (RotData d → ZMod 2)) := by
  classical
  rcases rotXrow_eq_zero_or_selected hd r with hzero | ⟨i, hi⟩
  · rw [hzero]
    exact Submodule.zero_mem _
  · rw [← hi]
    exact Submodule.subset_span (by
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)

/-- Source contract for `QecReproduction.rank_rotHx_le_pivot_length` with the stated hypotheses. -/
lemma rank_rotHx_le_pivot_length {d : Nat} [NeZero d] (hd : d % 2 = 1) :
    (rotHx d).rank ≤ (rotXpivotList d).length := by
  rw [Matrix.rank_eq_finrank_span_row]
  have hle : Submodule.span (ZMod 2) (Set.range (rotHx d).row) ≤
      Submodule.span (ZMod 2)
        ((rotXselectedRowFinset d : Finset (RotData d → ZMod 2)) :
          Set (RotData d → ZMod 2)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨r, rfl⟩
    exact rotXrow_mem_span_selected hd r
  calc
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range (rotHx d).row))
        ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
            ((rotXselectedRowFinset d : Finset (RotData d → ZMod 2)) :
              Set (RotData d → ZMod 2))) :=
          Submodule.finrank_mono hle
    _ ≤ (rotXselectedRowFinset d).card :=
          finrank_span_finset_le_card (rotXselectedRowFinset d)
    _ ≤ (rotXpivotList d).length := by
          classical
          unfold rotXselectedRowFinset
          calc
            (Finset.univ.image (rotXselectedRow d)).card
                ≤ (Finset.univ : Finset (Fin (rotXpivotList d).length)).card :=
                  Finset.card_image_le
            _ = (rotXpivotList d).length := by simp

/-- Source contract for `QecReproduction.rank_rotHx_eq_pivot_length` with the stated hypotheses. -/
lemma rank_rotHx_eq_pivot_length {d : Nat} [NeZero d] (hd : d % 2 = 1) :
    (rotHx d).rank = (rotXpivotList d).length :=
  le_antisymm (rank_rotHx_le_pivot_length hd)
    (rotXpivotList_length_le_rank_rotHx hd)

/-- Source contract for `QecReproduction.rank_rotHx_eq_pivots_card` with the stated hypotheses. -/
theorem rank_rotHx_eq_pivots_card {d : Nat} [NeZero d] (hd : d % 2 = 1) :
    (rotHx d).rank = (rotXpivots d).card := by
  rw [rank_rotHx_eq_pivot_length hd, rotXpivotList_length]

/-- Explicit list of candidate Z pivots ordered by `rotDataKey`. -/
noncomputable def rotZpivotList (d : Nat) [NeZero d] : List (RotData d) :=
  (rotZpivots d).sort (rotDataKeyLE (d := d))

/-- Source contract for `QecReproduction.rotZpivotList_length` with the stated hypotheses. -/
lemma rotZpivotList_length {d : Nat} [NeZero d] :
    (rotZpivotList d).length = (rotZpivots d).card := by
  simp [rotZpivotList]

/-- Source contract for `QecReproduction.rotZpivotList_nodup` with the stated hypotheses. -/
lemma rotZpivotList_nodup {d : Nat} [NeZero d] :
    (rotZpivotList d).Nodup :=
  Finset.sort_nodup (rotZpivots d) (rotDataKeyLE (d := d))

noncomputable def rotZpivotAt (d : Nat) [NeZero d]
    (i : Fin (rotZpivotList d).length) : RotData d :=
  (rotZpivotList d).get i

noncomputable def rotZpivotSub (d : Nat) [NeZero d]
    (i : Fin (rotZpivotList d).length) :
    {q : RotData d // q ∈ rotZpivots d} :=
  ⟨rotZpivotAt d i, by
    have h : rotZpivotAt d i ∈ rotZpivotList d := by
      simp [rotZpivotAt]
    exact (Finset.mem_sort (r := rotDataKeyLE (d := d))).mp h⟩

/-- Source contract for `QecReproduction.rotZpivotAt_key_lt` with the stated hypotheses. -/
lemma rotZpivotAt_key_lt {d : Nat} [NeZero d]
    {i j : Fin (rotZpivotList d).length} (hij : i < j) :
    rotDataKey (rotZpivotAt d i) < rotDataKey (rotZpivotAt d j) := by
  have hpair : List.Pairwise (rotDataKeyLE (d := d)) (rotZpivotList d) :=
    Finset.pairwise_sort (rotZpivots d) (rotDataKeyLE (d := d))
  have hle : rotDataKey (rotZpivotAt d i) ≤ rotDataKey (rotZpivotAt d j) := by
    simpa [rotZpivotAt, rotDataKeyLE] using hpair.rel_get_of_lt hij
  refine lt_of_le_of_ne hle ?_
  intro heq
  have hget : rotZpivotAt d i = rotZpivotAt d j := rotDataKey_injective heq
  have hnd : (rotZpivotList d).Nodup := rotZpivotList_nodup
  have : i = j := hnd.get_inj_iff.mp (by simpa [rotZpivotAt] using hget)
  exact (ne_of_lt hij) this

noncomputable def rotZMinor (d : Nat) [NeZero d] :
    Matrix (Fin (rotZpivotList d).length) (Fin (rotZpivotList d).length) (ZMod 2) :=
  fun i j => rotHz d (rotZrowOf d (rotZpivotSub d i)) (rotZpivotAt d j)

/-- Source contract for `QecReproduction.rotZMinor_diag` with the stated hypotheses. -/
lemma rotZMinor_diag {d : Nat} [NeZero d] (hd : d % 2 = 1)
    (i : Fin (rotZpivotList d).length) : rotZMinor d i i = 1 := by
  unfold rotZMinor
  have h := rotZpivot_mem_row_support hd (rotZpivotSub d i)
  simpa [rotZpivotSub, rotZpivotAt, rotHz] using h

/-- Source contract for `QecReproduction.rotZMinor_lower_zero` with the stated hypotheses. -/
lemma rotZMinor_lower_zero {d : Nat} [NeZero d] (hd : d % 2 = 1)
    {i j : Fin (rotZpivotList d).length} (hij : j < i) :
    rotZMinor d i j = 0 := by
  unfold rotZMinor
  by_contra hne
  have hmem : rotZpivotAt d j ∈
      rotZSupport (rotZrowOf d (rotZpivotSub d i)) := by
    by_contra hnot
    simp [rotHz, hnot] at hne
  have hkey := rotZrowOf_support_ge hd (rotZpivotSub d i) hmem
  have hkey' : rotDataKey (rotZpivotAt d i) ≤ rotDataKey (rotZpivotAt d j) := by
    simpa [rotZpivotSub] using hkey
  have hlt := rotZpivotAt_key_lt hij
  omega

/-- Source contract for `QecReproduction.rotZMinor_blockTriangular` with the stated hypotheses. -/
lemma rotZMinor_blockTriangular {d : Nat} [NeZero d] (hd : d % 2 = 1) :
    (rotZMinor d).BlockTriangular id := by
  intro i j hij
  exact rotZMinor_lower_zero hd hij

/-- Source contract for `QecReproduction.rotZMinor_det` with the stated hypotheses. -/
lemma rotZMinor_det {d : Nat} [NeZero d] (hd : d % 2 = 1) :
    (rotZMinor d).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (rotZMinor_blockTriangular hd)]
  simp [rotZMinor_diag hd]

/-- Source contract for `QecReproduction.rotZMinor_isUnit` with the stated hypotheses. -/
lemma rotZMinor_isUnit {d : Nat} [NeZero d] (hd : d % 2 = 1) :
    IsUnit (rotZMinor d) := by
  rw [Matrix.isUnit_iff_isUnit_det, rotZMinor_det hd]
  exact isUnit_one

/-- Source contract for `QecReproduction.rotZMinor_rank` with the stated hypotheses. -/
lemma rotZMinor_rank {d : Nat} [NeZero d] (hd : d % 2 = 1) :
    (rotZMinor d).rank = (rotZpivotList d).length := by
  rw [Matrix.rank_of_isUnit _ (rotZMinor_isUnit hd)]
  simp

/-- Source contract for `QecReproduction.rotZMinor_eq_submatrix` with the stated hypotheses. -/
lemma rotZMinor_eq_submatrix {d : Nat} [NeZero d] :
    rotZMinor d = (rotHz d).submatrix
      (fun i => rotZrowOf d (rotZpivotSub d i)) (rotZpivotAt d) := rfl

/-- Source contract for `QecReproduction.rotZpivotList_length_le_rank_rotHz` with the stated hypotheses. -/
lemma rotZpivotList_length_le_rank_rotHz {d : Nat} [NeZero d]
    (hd : d % 2 = 1) :
    (rotZpivotList d).length ≤ (rotHz d).rank := by
  have h := Matrix.rank_submatrix_le (rotHz d)
    (fun i => rotZrowOf d (rotZpivotSub d i)) (rotZpivotAt d)
  rwa [← rotZMinor_eq_submatrix, rotZMinor_rank hd] at h

/-- Source contract for `QecReproduction.rotZpivotPred_of_odd_face` with the stated hypotheses. -/
lemma rotZpivotPred_of_odd_face {d : Nat} [NeZero d]
    {i j : Fin (d - 1)} (h : rotParity (i, j) = 1) :
    rotZPivotPred d (rotCast i, rotCast j) := by
  have hmod : (i.val + j.val) % 2 = 1 := by
    simpa [rotParity] using h
  have hi : i.val % 2 = 0 ∨ i.val % 2 = 1 := by omega
  rcases hi with hi | hi
  · have hj : j.val % 2 = 1 := by omega
    by_cases hi0 : i.val = 0
    · simp [rotZPivotPred, rotCast, hi0, hj]
    · have hi1 : 1 ≤ i.val := by omega
      simp [rotZPivotPred, rotCast, hi1, hi, hj]
  · have hj : j.val % 2 = 0 := by omega
    have hi1 : 1 ≤ i.val := by omega
    simp [rotZPivotPred, rotCast, hi1, hi, hj]

/-- Source contract for `QecReproduction.rotZpivotPred_of_boundary` with the stated hypotheses. -/
lemma rotZpivotPred_of_boundary {d : Nat} [NeZero d] (hd : d % 2 = 1)
    (b : Fin (d - 1)) :
    rotZPivotPred d
      ((if b.val % 2 = 0 then (0 : Fin d) else rotLast d), rotCast b) := by
  have hlast : (d - 1) % 2 = 0 := by omega
  by_cases hb : b.val % 2 = 0
  · simp [rotZPivotPred, rotCast, hb]
  · have hb1 : b.val % 2 = 1 := by omega
    have hpos : 1 ≤ d - 1 := by omega
    simp [rotZPivotPred, rotCast, rotLast, hb1, hlast, hpos]

/-- Source contract for `QecReproduction.rotZrowOf_face_eq_of_coords` with the stated hypotheses. -/
lemma rotZrowOf_face_eq_of_coords {d : Nat} [NeZero d]
    (p : {q : RotData d // q ∈ rotZpivots d}) (i j : Fin (d - 1))
    (hp : p.1 = (rotCast i, rotCast j))
    (hpar : rotParity (i, j) = 1) :
    rotZrowOf d p = Sum.inl (i, j) := by
  have hb : ¬ ((p.1.1.val = 0 ∧ p.1.2.val % 2 = 0) ∨
      p.1.1.val = d - 1) := by
    intro h
    rw [hp] at h
    simp [rotCast] at h
    rcases h with ⟨hi, hj⟩ | hi
    · have : rotParity (i, j) = 0 := by
        simp [rotParity, hi, hj]
      omega
    · omega
  rw [rotZrowOf_face_eq p hb]
  congr 1
  ext <;> simp [hp, rotCast]

/-- Source contract for `QecReproduction.rotZrowOf_boundary_eq_of_coords` with the stated hypotheses. -/
lemma rotZrowOf_boundary_eq_of_coords {d : Nat} [NeZero d]
    (p : {q : RotData d // q ∈ rotZpivots d}) (b : Fin (d - 1))
    (hp : p.1 = ((if b.val % 2 = 0 then (0 : Fin d) else rotLast d),
      rotCast b)) :
    rotZrowOf d p = Sum.inr b := by
  have hb : (p.1.1.val = 0 ∧ p.1.2.val % 2 = 0) ∨
      p.1.1.val = d - 1 := by
    rw [hp]
    by_cases hb0 : b.val % 2 = 0
    · left
      simp [rotCast, hb0]
    · right
      simp [hb0, rotLast]
  rw [rotZrowOf_boundary_eq p hb]
  congr 1
  ext
  simp [hp, rotCast]

/-- Source contract for `QecReproduction.rotZpivot_mem_of_pred` with the stated hypotheses. -/
lemma rotZpivot_mem_of_pred {d : Nat} [NeZero d] {q : RotData d}
    (h : rotZPivotPred d q) : q ∈ rotZpivots d := by
  classical
  simp [rotZpivots, h]

/-- Source contract for `QecReproduction.exists_rotZpivotSub_eq_of_mem` with the stated hypotheses. -/
lemma exists_rotZpivotSub_eq_of_mem {d : Nat} [NeZero d] {q : RotData d}
    (hq : q ∈ rotZpivots d) :
    ∃ i : Fin (rotZpivotList d).length,
      rotZpivotSub d i = ⟨q, hq⟩ := by
  have hmem : q ∈ rotZpivotList d := by
    rw [rotZpivotList]
    exact (Finset.mem_sort (r := rotDataKeyLE (d := d))).mpr hq
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hmem
  refine ⟨i, ?_⟩
  apply Subtype.ext
  simpa [rotZpivotSub, rotZpivotAt] using hi

noncomputable def rotZselectedRow (d : Nat) [NeZero d]
    (i : Fin (rotZpivotList d).length) : RotData d → ZMod 2 :=
  (rotHz d).row (rotZrowOf d (rotZpivotSub d i))

noncomputable def rotZselectedRowFinset (d : Nat) [NeZero d] :
    Finset (RotData d → ZMod 2) := by
  classical
  exact Finset.univ.image (rotZselectedRow d)

/-- Source contract for `QecReproduction.rotZrow_eq_zero_or_selected` with the stated hypotheses. -/
lemma rotZrow_eq_zero_or_selected {d : Nat} [NeZero d] (hd : d % 2 = 1)
    (r : RotCheck d) :
    (rotHz d).row r = 0 ∨
      ∃ i : Fin (rotZpivotList d).length,
        rotZrowOf d (rotZpivotSub d i) = r := by
  cases r with
  | inl f =>
      rcases f with ⟨i, j⟩
      by_cases hpar : rotParity (i, j) = 1
      · right
        let q : RotData d := (rotCast i, rotCast j)
        have hp : rotZPivotPred d q := rotZpivotPred_of_odd_face hpar
        have hq : q ∈ rotZpivots d := rotZpivot_mem_of_pred hp
        let p : {q : RotData d // q ∈ rotZpivots d} := ⟨q, hq⟩
        have hrow : rotZrowOf d p = Sum.inl (i, j) := by
          apply rotZrowOf_face_eq_of_coords p i j
          · rfl
          · exact hpar
        obtain ⟨k, hk⟩ := exists_rotZpivotSub_eq_of_mem hq
        refine ⟨k, ?_⟩
        rw [hk]
        exact hrow
      · left
        funext q
        simp [Matrix.row, rotHz, rotZSupport, hpar]
  | inr b =>
      right
      let q : RotData d :=
        ((if b.val % 2 = 0 then (0 : Fin d) else rotLast d), rotCast b)
      have hp : rotZPivotPred d q := rotZpivotPred_of_boundary hd b
      have hq : q ∈ rotZpivots d := rotZpivot_mem_of_pred hp
      let p : {q : RotData d // q ∈ rotZpivots d} := ⟨q, hq⟩
      have hrow : rotZrowOf d p = Sum.inr b := by
        apply rotZrowOf_boundary_eq_of_coords p b
        · rfl
      obtain ⟨k, hk⟩ := exists_rotZpivotSub_eq_of_mem hq
      refine ⟨k, ?_⟩
      rw [hk]
      exact hrow

/-- Source contract for `QecReproduction.rotZrow_mem_span_selected` with the stated hypotheses. -/
lemma rotZrow_mem_span_selected {d : Nat} [NeZero d] (hd : d % 2 = 1)
    (r : RotCheck d) :
    (rotHz d).row r ∈ Submodule.span (ZMod 2)
      ((rotZselectedRowFinset d : Finset (RotData d → ZMod 2)) :
        Set (RotData d → ZMod 2)) := by
  classical
  rcases rotZrow_eq_zero_or_selected hd r with hzero | ⟨i, hi⟩
  · rw [hzero]
    exact Submodule.zero_mem _
  · rw [← hi]
    exact Submodule.subset_span (by
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)

/-- Source contract for `QecReproduction.rank_rotHz_le_pivot_length` with the stated hypotheses. -/
lemma rank_rotHz_le_pivot_length {d : Nat} [NeZero d] (hd : d % 2 = 1) :
    (rotHz d).rank ≤ (rotZpivotList d).length := by
  rw [Matrix.rank_eq_finrank_span_row]
  have hle : Submodule.span (ZMod 2) (Set.range (rotHz d).row) ≤
      Submodule.span (ZMod 2)
        ((rotZselectedRowFinset d : Finset (RotData d → ZMod 2)) :
          Set (RotData d → ZMod 2)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨r, rfl⟩
    exact rotZrow_mem_span_selected hd r
  calc
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range (rotHz d).row))
        ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
            ((rotZselectedRowFinset d : Finset (RotData d → ZMod 2)) :
              Set (RotData d → ZMod 2))) :=
          Submodule.finrank_mono hle
    _ ≤ (rotZselectedRowFinset d).card :=
          finrank_span_finset_le_card (rotZselectedRowFinset d)
    _ ≤ (rotZpivotList d).length := by
          classical
          unfold rotZselectedRowFinset
          calc
            (Finset.univ.image (rotZselectedRow d)).card
                ≤ (Finset.univ : Finset (Fin (rotZpivotList d).length)).card :=
                  Finset.card_image_le
            _ = (rotZpivotList d).length := by simp

/-- Source contract for `QecReproduction.rank_rotHz_eq_pivot_length` with the stated hypotheses. -/
lemma rank_rotHz_eq_pivot_length {d : Nat} [NeZero d] (hd : d % 2 = 1) :
    (rotHz d).rank = (rotZpivotList d).length :=
  le_antisymm (rank_rotHz_le_pivot_length hd)
    (rotZpivotList_length_le_rank_rotHz hd)

/-- Source contract for `QecReproduction.rank_rotHz_eq_pivots_card` with the stated hypotheses. -/
theorem rank_rotHz_eq_pivots_card {d : Nat} [NeZero d] (hd : d % 2 = 1) :
    (rotHz d).rank = (rotZpivots d).card := by
  rw [rank_rotHz_eq_pivot_length hd, rotZpivotList_length]

/-- Source contract for `QecReproduction.count_even_two_mul_add_one` with the stated hypotheses. -/
lemma count_even_two_mul_add_one (k : Nat) :
    Nat.count (fun x => x % 2 = 0) (2 * k + 1) = k + 1 := by
  induction k with
  | zero => rw [Nat.count_one]; norm_num
  | succ k ih =>
      have h : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
      rw [h, Nat.count_add, ih]
      have h2 : Nat.count (fun x => (2 * k + 1 + x) % 2 = 0) 2 = 1 := by
        rw [Nat.count_succ, Nat.count_one]
        norm_num [Nat.add_mod]
      rw [h2]

/-- Source contract for `QecReproduction.count_odd_two_mul_add_one` with the stated hypotheses. -/
lemma count_odd_two_mul_add_one (k : Nat) :
    Nat.count (fun x => x % 2 = 1) (2 * k + 1) = k := by
  induction k with
  | zero => rw [Nat.count_one]; norm_num
  | succ k ih =>
      have h : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
      rw [h, Nat.count_add, ih]
      have h2 : Nat.count (fun x => (2 * k + 1 + x) % 2 = 1) 2 = 1 := by
        rw [Nat.count_succ, Nat.count_one]
        norm_num [Nat.add_mod]
      rw [h2]

/-- Source contract for `QecReproduction.odd_eq_two_mul_div_add_one` with the stated hypotheses. -/
lemma odd_eq_two_mul_div_add_one (d : Nat) (hd : d % 2 = 1) :
    d = 2 * (d / 2) + 1 := by
  have h := Nat.div_add_mod d 2
  omega

/-- Source contract for `QecReproduction.card_fin_even` with the stated hypotheses. -/
lemma card_fin_even (d : Nat) (hd : d % 2 = 1) :
    ((Finset.univ : Finset (Fin d)).filter (fun j => j.val % 2 = 0)).card =
      (d + 1) / 2 := by
  let k := d / 2
  have hd_eq : d = 2 * k + 1 := by simpa [k] using odd_eq_two_mul_div_add_one d hd
  rw [hd_eq]
  have hdiv : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  rw [hdiv]
  have hrange : ((Finset.range (2 * k + 1)).filter (fun x => x % 2 = 0)).card = k + 1 := by
    rw [← Nat.count_eq_card_filter_range]
    exact count_even_two_mul_add_one k
  have hbij : ((Finset.univ : Finset (Fin (2 * k + 1))).filter
      (fun j => j.val % 2 = 0)).card =
      ((Finset.range (2 * k + 1)).filter (fun x => x % 2 = 0)).card := by
    refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and] at hj ⊢
      exact ⟨j.isLt, hj⟩
    · intro a ha b hb h; exact Fin.ext h
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_range] at hx
      refine ⟨⟨x, hx.1⟩, ?_, rfl⟩
      simp [hx.2]
  exact hbij.trans hrange

/-- Source contract for `QecReproduction.card_fin_odd` with the stated hypotheses. -/
lemma card_fin_odd (d : Nat) (hd : d % 2 = 1) :
    ((Finset.univ : Finset (Fin d)).filter (fun j => j.val % 2 = 1)).card =
      (d - 1) / 2 := by
  let k := d / 2
  have hd_eq : d = 2 * k + 1 := by simpa [k] using odd_eq_two_mul_div_add_one d hd
  rw [hd_eq]
  have hdiv : (2 * k + 1 - 1) / 2 = k := by omega
  rw [hdiv]
  have hrange : ((Finset.range (2 * k + 1)).filter (fun x => x % 2 = 1)).card = k := by
    rw [← Nat.count_eq_card_filter_range]
    exact count_odd_two_mul_add_one k
  have hbij : ((Finset.univ : Finset (Fin (2 * k + 1))).filter
      (fun j => j.val % 2 = 1)).card =
      ((Finset.range (2 * k + 1)).filter (fun x => x % 2 = 1)).card := by
    refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and] at hj ⊢
      exact ⟨j.isLt, hj⟩
    · intro a ha b hb h; exact Fin.ext h
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_range] at hx
      refine ⟨⟨x, hx.1⟩, ?_, rfl⟩
      simp [hx.2]
  exact hbij.trans hrange

/-- Source contract for `QecReproduction.rotXrow_count` with the stated hypotheses. -/
lemma rotXrow_count (d : Nat) (hd : d % 2 = 1) (i : Fin d) :
    ((Finset.univ : Finset (Fin d)).filter (fun j =>
      i.val < d - 1 ∧ ((i.val % 2 = 0 ∧ j.val % 2 = 0) ∨
      (i.val % 2 = 1 ∧ (j.val = 0 ∨ j.val % 2 = 1))))).card =
      if i.val < d - 1 then (d + 1) / 2 else 0 := by
  by_cases hlt : i.val < d - 1
  · rw [ite_eq_left hlt]
    by_cases hi : i.val % 2 = 0
    · rw [show (Finset.univ.filter (fun j : Fin d =>
          i.val < d - 1 ∧ ((i.val % 2 = 0 ∧ j.val % 2 = 0) ∨
          (i.val % 2 = 1 ∧ (j.val = 0 ∨ j.val % 2 = 1))))) =
          (Finset.univ.filter (fun j : Fin d => j.val % 2 = 0)) from by
        apply Finset.filter_congr
        intro j hj
        simp [hlt, hi]]
      rw [card_fin_even d hd]
    · have hi1 : i.val % 2 = 1 := by omega
      let z : Fin d := ⟨0, by omega⟩
      rw [show (Finset.univ.filter (fun j : Fin d =>
          i.val < d - 1 ∧ ((i.val % 2 = 0 ∧ j.val % 2 = 0) ∨
          (i.val % 2 = 1 ∧ (j.val = 0 ∨ j.val % 2 = 1))))) =
          (Finset.univ.filter (fun j : Fin d => j = z ∨ j.val % 2 = 1)) from by
        apply Finset.filter_congr
        intro j hj
        simp [hlt, hi1, z, Fin.ext_iff]]
      rw [Finset.filter_or]
      have hdisj : Disjoint ({z} : Finset (Fin d))
          ((Finset.univ : Finset (Fin d)).filter (fun j => j.val % 2 = 1)) := by
        simp [z]
      have hsingle : (Finset.univ.filter fun j : Fin d => j = z) =
          ({z} : Finset (Fin d)) := by
        ext j
        simp
      rw [hsingle, Finset.card_union_of_disjoint hdisj, card_fin_odd d hd]
      have hodd : (d - 1) / 2 + 1 = (d + 1) / 2 := by omega
      rw [Nat.add_comm]
      exact hodd
  · rw [ite_eq_right hlt]
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_eq_empty_iff.mpr
    intro j hj
    simp [hlt]

/-- Source contract for `QecReproduction.card_fin_lt_pred` with the stated hypotheses. -/
lemma card_fin_lt_pred {d : Nat} [_neZerod : NeZero d] :
    ((Finset.univ : Finset (Fin d)).filter (fun j => j.val < d - 1)).card = d - 1 := by
  have hbij : ((Finset.univ : Finset (Fin d)).filter
      (fun j => j.val < d - 1)).card =
      (Finset.univ : Finset (Fin (d - 1))).card := by
    refine Finset.card_bij
      (fun j hj => (⟨j.val, by simpa using hj⟩ : Fin (d - 1))) ?_ ?_ ?_
    · intro j hj
      simp
    · intro a ha b hb h
      have hv : ((fun j hj => (⟨j.val, by simpa using hj⟩ : Fin (d - 1))) a ha).val =
          ((fun j hj => (⟨j.val, by simpa using hj⟩ : Fin (d - 1))) b hb).val :=
        congrArg Fin.val h
      apply Fin.ext
      simpa using hv
    · intro x hx
      refine ⟨⟨x.val, by have := x.isLt; omega⟩, ?_, ?_⟩
      · simp
      · ext
        rfl
  simpa using hbij

/-- Source contract for `QecReproduction.card_fin_lt_odd` with the stated hypotheses. -/
lemma card_fin_lt_odd {d : Nat} [_neZerod : NeZero d] (hd : d % 2 = 1) :
    ((Finset.univ : Finset (Fin d)).filter
      (fun j => j.val < d - 1 ∧ j.val % 2 = 1)).card = (d - 1) / 2 := by
  have hfilter : ((Finset.univ : Finset (Fin d)).filter
      (fun j => j.val < d - 1 ∧ j.val % 2 = 1)) =
      ((Finset.univ : Finset (Fin d)).filter (fun j => j.val % 2 = 1)) := by
    apply Finset.filter_congr
    intro j hj
    constructor
    · intro h
      exact h.2
    · intro hodd
      have hne : j.val ≠ d - 1 := by
        intro heq
        have hlast : (d - 1) % 2 = 0 := by omega
        omega
      have hlt : j.val < d - 1 := by
        have := j.isLt
        omega
      exact ⟨hlt, hodd⟩
  rw [hfilter, card_fin_odd d hd]

/-- Source contract for `QecReproduction.card_fin_lt_even` with the stated hypotheses. -/
lemma card_fin_lt_even {d : Nat} [_neZerod : NeZero d] (hd : d % 2 = 1) :
    ((Finset.univ : Finset (Fin d)).filter
      (fun j => j.val < d - 1 ∧ j.val % 2 = 0)).card = (d - 1) / 2 := by
  have hbij : ((Finset.univ : Finset (Fin d)).filter
      (fun j => j.val < d - 1 ∧ j.val % 2 = 0)).card =
      ((Finset.univ : Finset (Fin d)).filter (fun j => j.val % 2 = 1)).card := by
    refine Finset.card_bij
      (fun j hj => (⟨j.val + 1, by
        have hj' : j.val < d - 1 ∧ j.val % 2 = 0 := by simpa using hj
        have := j.isLt
        omega⟩ : Fin d)) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have hje : j.val % 2 = 0 := hj.2
      omega
    · intro a ha b hb h
      have hv : ((fun j hj => (⟨j.val + 1, by
          have hj' : j.val < d - 1 ∧ j.val % 2 = 0 := by simpa using hj
          have := j.isLt
          omega⟩ : Fin d)) a ha).val =
          ((fun j hj => (⟨j.val + 1, by
          have hj' : j.val < d - 1 ∧ j.val % 2 = 0 := by simpa using hj
          have := j.isLt
          omega⟩ : Fin d)) b hb).val := congrArg Fin.val h
      have hv' : a.val + 1 = b.val + 1 := by simpa using hv
      apply Fin.ext
      omega
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hxodd : x.val % 2 = 1 := hx
      refine ⟨⟨x.val - 1, by have := x.isLt; omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · have := x.isLt
          omega
        · omega
      · ext
        change x.val - 1 + 1 = x.val
        have hxpos : 0 < x.val := by omega
        omega
  rw [hbij, card_fin_odd d hd]

noncomputable def rotXpivotRow (d : Nat) [NeZero d]
    (i : Fin (d - 1)) : Finset (RotData d) :=
  ((Finset.univ : Finset (Fin d)).filter (fun j =>
    (i.val % 2 = 0 ∧ j.val % 2 = 0) ∨
    (i.val % 2 = 1 ∧ (j.val = 0 ∨ j.val % 2 = 1)))).image
    (fun j => (rotCast i, j))

/-- Source contract for `QecReproduction.rotXpivotRow_card` with the stated hypotheses. -/
lemma rotXpivotRow_card {d : Nat} [NeZero d] (hd : d % 2 = 1)
    (i : Fin (d - 1)) : (rotXpivotRow d i).card = (d + 1) / 2 := by
  rw [rotXpivotRow]
  rw [Finset.card_image_of_injective]
  · have h := rotXrow_count d hd (rotCast i)
    have hlt : (rotCast i).val < d - 1 := by simp [rotCast]
    rw [ite_eq_left hlt] at h
    simpa [rotCast] using h
  · intro a b hab
    exact congrArg Prod.snd hab

/-- Source contract for `QecReproduction.rotXpivots_eq_biUnion` with the stated hypotheses. -/
lemma rotXpivots_eq_biUnion {d : Nat} [NeZero d] :
    rotXpivots d = (Finset.univ : Finset (Fin (d - 1))).biUnion (rotXpivotRow d) := by
  classical
  ext q
  constructor
  · intro hq
    have hp : rotXPivotPred d q := (Finset.mem_filter.mp hq).2
    have hi : q.1.val < d - 1 := hp.1
    let i : Fin (d - 1) := ⟨q.1.val, hi⟩
    have hqrow : q ∈ rotXpivotRow d i := by
      refine Finset.mem_image.mpr ⟨q.2, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simpa [i, rotCast] using hp.2
      · ext <;> simp [i, rotCast]
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hqrow⟩
  · intro hq
    rcases Finset.mem_biUnion.mp hq with ⟨i, hi, hqrow⟩
    rcases Finset.mem_image.mp hqrow with ⟨j, hj, rfl⟩
    simp [rotXpivots, rotXPivotPred, rotCast, i.isLt] at hj ⊢
    exact hj

/-- Source contract for `QecReproduction.rotXpivotRow_disjoint` with the stated hypotheses. -/
lemma rotXpivotRow_disjoint {d : Nat} [NeZero d]
    {i k : Fin (d - 1)} (hik : i ≠ k) :
    Disjoint (rotXpivotRow d i) (rotXpivotRow d k) := by
  rw [Finset.disjoint_left]
  intro q hqi hqk
  rcases Finset.mem_image.mp hqi with ⟨a, ha, rfl⟩
  rcases Finset.mem_image.mp hqk with ⟨b, hb, hbk⟩
  have hcast : rotCast i = rotCast k := by
    have := congrArg Prod.fst hbk
    simpa [eq_comm] using this
  have hik' : i = k := by
    apply Fin.ext
    simpa [rotCast] using congrArg Fin.val hcast
  exact hik hik'

/-- Source contract for `QecReproduction.rotXpivotRows_pairwiseDisjoint` with the stated hypotheses. -/
lemma rotXpivotRows_pairwiseDisjoint {d : Nat} [NeZero d] :
    ((Finset.univ : Finset (Fin (d - 1))) : Set (Fin (d - 1))).PairwiseDisjoint
      (rotXpivotRow d) := by
  intro i hi k hk hik
  exact rotXpivotRow_disjoint hik

/-- Source contract for `QecReproduction.card_rotXpivots` with the stated hypotheses. -/
theorem card_rotXpivots {d : Nat} [NeZero d] (hd : d % 2 = 1) :
    (rotXpivots d).card = (d * d - 1) / 2 := by
  rw [rotXpivots_eq_biUnion]
  rw [Finset.card_biUnion rotXpivotRows_pairwiseDisjoint]
  simp [rotXpivotRow_card hd]
  have hmul : d * d - 1 = (d - 1) * (d + 1) := by
    have h := sq_tsub_sq d 1
    simpa [pow_two, mul_comm] using h
  rw [hmul]
  have hdvd : 2 ∣ d + 1 := by
    rw [Nat.dvd_iff_mod_eq_zero]
    omega
  rw [← Nat.mul_div_assoc (d - 1) hdvd]

noncomputable def rotZpivotRow (d : Nat) [NeZero d]
    (i : Fin d) : Finset (RotData d) := by
  classical
  exact ((Finset.univ : Finset (Fin d)).filter
    (fun j => rotZPivotPred d (i, j))).image (fun j => (i, j))

/-- Source contract for `QecReproduction.rotZpivotRow_card` with the stated hypotheses. -/
lemma rotZpivotRow_card {d : Nat} [NeZero d] (hd : d % 2 = 1)
    (i : Fin d) : (rotZpivotRow d i).card =
      if i = 0 then d - 1 else (d - 1) / 2 := by
  classical
  rw [rotZpivotRow, Finset.card_image_of_injective]
  · by_cases hi0 : i = 0
    · rw [ite_eq_left hi0]
      rw [show ((Finset.univ : Finset (Fin d)).filter
          (fun j => rotZPivotPred d (i, j))) =
          ((Finset.univ : Finset (Fin d)).filter (fun j => j.val < d - 1)) from by
        apply Finset.filter_congr
        intro j hj
        simp [rotZPivotPred, hi0]]
      rw [card_fin_lt_pred]
    · rw [ite_eq_right hi0]
      have hi0v : i.val ≠ 0 := by
        intro h
        exact hi0 (Fin.ext h)
      have hi1 : 1 ≤ i.val := by omega
      by_cases hie : i.val % 2 = 0
      · rw [show ((Finset.univ : Finset (Fin d)).filter
            (fun j => rotZPivotPred d (i, j))) =
            ((Finset.univ : Finset (Fin d)).filter
              (fun j => j.val < d - 1 ∧ j.val % 2 = 1)) from by
          apply Finset.filter_congr
          intro j hj
          simp [rotZPivotPred, hi0v, hi1, hie]]
        rw [card_fin_lt_odd hd]
      · have hio : i.val % 2 = 1 := by omega
        rw [show ((Finset.univ : Finset (Fin d)).filter
            (fun j => rotZPivotPred d (i, j))) =
            ((Finset.univ : Finset (Fin d)).filter
              (fun j => j.val < d - 1 ∧ j.val % 2 = 0)) from by
          apply Finset.filter_congr
          intro j hj
          simp [rotZPivotPred, hi0v, hi1, hio]]
        rw [card_fin_lt_even hd]
  · intro a b hab
    exact congrArg Prod.snd hab

/-- Source contract for `QecReproduction.rotZpivots_eq_biUnion` with the stated hypotheses. -/
lemma rotZpivots_eq_biUnion {d : Nat} [NeZero d] :
    rotZpivots d = (Finset.univ : Finset (Fin d)).biUnion (rotZpivotRow d) := by
  classical
  ext q
  constructor
  · intro hq
    have hp : rotZPivotPred d q := (Finset.mem_filter.mp hq).2
    let i : Fin d := q.1
    have hqrow : q ∈ rotZpivotRow d i := by
      refine Finset.mem_image.mpr ⟨q.2, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simpa [i] using hp
      · rfl
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hqrow⟩
  · intro hq
    rcases Finset.mem_biUnion.mp hq with ⟨i, hi, hqrow⟩
    rcases Finset.mem_image.mp hqrow with ⟨j, hj, rfl⟩
    simp only [rotZpivots, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj

/-- Source contract for `QecReproduction.rotZpivotRow_disjoint` with the stated hypotheses. -/
lemma rotZpivotRow_disjoint {d : Nat} [NeZero d]
    {i k : Fin d} (hik : i ≠ k) :
    Disjoint (rotZpivotRow d i) (rotZpivotRow d k) := by
  rw [Finset.disjoint_left]
  intro q hqi hqk
  rcases Finset.mem_image.mp hqi with ⟨a, ha, rfl⟩
  rcases Finset.mem_image.mp hqk with ⟨b, hb, hbk⟩
  have hcast : k = i := by
    have := congrArg Prod.fst hbk
    simpa using this
  exact hik hcast.symm

/-- Source contract for `QecReproduction.rotZpivotRows_pairwiseDisjoint` with the stated hypotheses. -/
lemma rotZpivotRows_pairwiseDisjoint {d : Nat} [NeZero d] :
    ((Finset.univ : Finset (Fin d)) : Set (Fin d)).PairwiseDisjoint
      (rotZpivotRow d) := by
  intro i hi k hk hik
  exact rotZpivotRow_disjoint hik

/-- Source contract for `QecReproduction.rotZpivotRow_sum` with the stated hypotheses. -/
lemma rotZpivotRow_sum {d : Nat} [NeZero d] :
    (∑ i : Fin d, (if i = 0 then d - 1 else (d - 1) / 2)) =
      (d - 1) + (d - 1) * ((d - 1) / 2) := by
  classical
  have h0 : (0 : Fin d) ∈ (Finset.univ : Finset (Fin d)) := by simp
  have hsplit := Finset.sum_erase_add
    (Finset.univ : Finset (Fin d))
    (fun i : Fin d => if i = 0 then d - 1 else (d - 1) / 2) h0
  rw [← hsplit]
  change (∑ i ∈ (Finset.univ : Finset (Fin d)).erase 0,
      (if i = 0 then d - 1 else (d - 1) / 2)) +
      (if (0 : Fin d) = 0 then d - 1 else (d - 1) / 2) = _
  have hf0 : (if (0 : Fin d) = 0 then d - 1 else (d - 1) / 2) = d - 1 := by simp
  have herase : (∑ i ∈ (Finset.univ : Finset (Fin d)).erase 0,
      (if i = 0 then d - 1 else (d - 1) / 2)) =
      (d - 1) * ((d - 1) / 2) := by
    calc
      (∑ i ∈ (Finset.univ : Finset (Fin d)).erase 0,
          (if i = 0 then d - 1 else (d - 1) / 2))
          = ∑ _i ∈ (Finset.univ : Finset (Fin d)).erase 0,
              ((d - 1) / 2) := by
            apply Finset.sum_congr rfl
            intro i hi
            have hi_ne : i ≠ 0 := (Finset.mem_erase.mp hi).1
            simp [hi_ne]
      _ = ((Finset.univ : Finset (Fin d)).erase 0).card * ((d - 1) / 2) := by
            rw [Finset.sum_const, smul_eq_mul]
      _ = (d - 1) * ((d - 1) / 2) := by
            rw [Finset.card_erase_of_mem h0, Finset.card_univ, Fintype.card_fin]
  rw [herase, hf0]
  omega

/-- Source contract for `QecReproduction.card_rotZpivots` with the stated hypotheses. -/
theorem card_rotZpivots {d : Nat} [NeZero d] (hd : d % 2 = 1) :
    (rotZpivots d).card = (d * d - 1) / 2 := by
  rw [rotZpivots_eq_biUnion]
  rw [Finset.card_biUnion rotZpivotRows_pairwiseDisjoint]
  simp [rotZpivotRow_card hd]
  rw [rotZpivotRow_sum]
  have hmul : d * d - 1 = (d - 1) * (d + 1) := by
    have h := sq_tsub_sq d 1
    simpa [pow_two, mul_comm] using h
  rw [hmul]
  have hdvd : 2 ∣ d + 1 := by
    rw [Nat.dvd_iff_mod_eq_zero]
    omega
  rw [Nat.mul_div_assoc (d - 1) hdvd]
  have hdiv : (d - 1) / 2 + 1 = (d + 1) / 2 := by omega
  calc
    d - 1 + (d - 1) * ((d - 1) / 2)
        = (d - 1) * (((d - 1) / 2) + 1) := by ring
    _ = (d - 1) * ((d + 1) / 2) := by rw [hdiv]

/-- Source contract for `QecReproduction.rank_rotHz_eq_half` with the stated hypotheses. -/
theorem rank_rotHz_eq_half {d : Nat} [NeZero d] (hd : d % 2 = 1) :
    (rotHz d).rank = (d * d - 1) / 2 := by
  rw [rank_rotHz_eq_pivots_card hd, card_rotZpivots hd]

/-- Source contract for `QecReproduction.rank_rotHx_rotHz_eq_half` with the stated hypotheses. -/
theorem rank_rotHx_rotHz_eq_half {d : Nat} [NeZero d] (hd : d % 2 = 1) :
    (rotHx d).rank = (d * d - 1) / 2 ∧
      (rotHz d).rank = (d * d - 1) / 2 :=
  ⟨by rw [rank_rotHx_eq_pivots_card hd, card_rotXpivots hd], rank_rotHz_eq_half hd⟩

/-- Source contract for `QecReproduction.rank_rotHx_eq_half` with the stated hypotheses. -/
theorem rank_rotHx_eq_half {d : Nat} [NeZero d] (hd : d % 2 = 1) :
    (rotHx d).rank = (d * d - 1) / 2 := by
  rw [rank_rotHx_eq_pivots_card hd, card_rotXpivots hd]

/-- Source contract for `QecReproduction.rank_rotHx_rotHz_eq_pivot_cards` with the stated hypotheses. -/
theorem rank_rotHx_rotHz_eq_pivot_cards {d : Nat} [NeZero d] (hd : d % 2 = 1) :
    (rotHx d).rank = (rotXpivots d).card ∧
      (rotHz d).rank = (rotZpivots d).card :=
  ⟨rank_rotHx_eq_pivots_card hd, rank_rotHz_eq_pivots_card hd⟩

/-- Source contract for `QecReproduction.rotFaceSupport_eq_pair_product` with the stated hypotheses. -/
lemma rotFaceSupport_eq_pair_product {d : Nat} [NeZero d] (f : RotFace d) :
    rotFaceSupport f = rotPair f.1 ×ˢ rotPair f.2 := by
  ext x
  rcases x with ⟨a, b⟩
  simp [rotFaceSupport, rotPair, Finset.mem_product, Prod.ext_iff]
  tauto

section BoundaryLemmas
variable {d : Nat} [NeZero d]

/-- Source contract for `QecReproduction.rotCast_ne_succ` with the stated hypotheses. -/
lemma rotCast_ne_succ (a : Fin (d-1)) : rotCast a ≠ rotSucc a := by
  intro h; have := congrArg Fin.val h; simp [rotCast, rotSucc] at this
/-- Source contract for `QecReproduction.pair_card` with the stated hypotheses. -/
lemma pair_card (a : Fin (d-1)) : (rotPair a).card = 2 := by simp [rotPair, rotCast_ne_succ]
/-- Source contract for `QecReproduction.pair_inter_eq_left` with the stated hypotheses. -/
lemma pair_inter_eq_left (a b : Fin (d-1)) (h : a.val + 1 = b.val) :
    rotPair a ∩ rotPair b = {rotSucc a} := by ext x; simp [rotPair, rotCast, rotSucc, Fin.ext_iff]; omega
/-- Source contract for `QecReproduction.pair_inter_eq_right` with the stated hypotheses. -/
lemma pair_inter_eq_right (a b : Fin (d-1)) (h : b.val + 1 = a.val) :
    rotPair a ∩ rotPair b = {rotCast a} := by ext x; simp [rotPair, rotCast, rotSucc, Fin.ext_iff]; omega
/-- Source contract for `QecReproduction.pair_inter_eq_empty` with the stated hypotheses. -/
lemma pair_inter_eq_empty (a b : Fin (d-1))
    (h1 : a.val ≠ b.val) (h2 : a.val + 1 ≠ b.val) (h3 : b.val + 1 ≠ a.val) :
    rotPair a ∩ rotPair b = ∅ := by ext x; simp [rotPair, rotCast, rotSucc, Fin.ext_iff]; omega
/-- Source contract for `QecReproduction.pair_inter_card` with the stated hypotheses. -/
lemma pair_inter_card (a b : Fin (d-1)) :
    (rotPair a ∩ rotPair b).card =
      if a.val = b.val then 2
      else if a.val + 1 = b.val then 1
      else if b.val + 1 = a.val then 1
      else 0 := by
  by_cases h0 : a.val = b.val
  · have : a = b := Fin.ext h0; simp [this, pair_card]
  · by_cases h1 : a.val + 1 = b.val
    · rw [ite_eq_right h0, ite_eq_left h1, pair_inter_eq_left a b h1]; simp
    · by_cases h2 : b.val + 1 = a.val
      · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left h2, pair_inter_eq_right a b h2]; simp
      · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, pair_inter_eq_empty a b h0 h1 h2]; simp
/-- Source contract for `QecReproduction.pair_inter_odd_iff` with the stated hypotheses. -/
lemma pair_inter_odd_iff (a b : Fin (d-1)) :
    Odd ((rotPair a ∩ rotPair b).card) ↔ a.val + 1 = b.val ∨ b.val + 1 = a.val := by
  rw [pair_inter_card]
  by_cases h0 : a.val = b.val
  · simp [h0]
  · by_cases h1 : a.val + 1 = b.val
    · simp [h0, h1]
    · by_cases h2 : b.val + 1 = a.val
      · simp [h0, h1, h2]
      · simp [h0, h1, h2]
/-- Source contract for `QecReproduction.pair_mem_zero_iff` with the stated hypotheses. -/
lemma pair_mem_zero_iff (a : Fin (d-1)) : (0 : Fin d) ∈ rotPair a ↔ a.val = 0 := by
  simp [rotPair, rotCast, rotSucc, Fin.ext_iff]; omega
/-- Source contract for `QecReproduction.singleton_zero_inter_pair_card` with the stated hypotheses. -/
lemma singleton_zero_inter_pair_card (a : Fin (d-1)) :
    ({(0 : Fin d)} ∩ rotPair a).card = if a.val = 0 then 1 else 0 := by
  by_cases h : a.val = 0
  · have : (0 : Fin d) ∈ rotPair a := (pair_mem_zero_iff a).mpr h; simp [h, this]
  · have hnot : (0 : Fin d) ∉ rotPair a := by intro hh; exact h ((pair_mem_zero_iff a).mp hh)
    have hempty : ({(0 : Fin d)} ∩ rotPair a) = ∅ := by simp [hnot]
    rw [hempty]; simp [h]
/-- Source contract for `QecReproduction.singleton_zero_inter_pair_odd_iff` with the stated hypotheses. -/
lemma singleton_zero_inter_pair_odd_iff (a : Fin (d-1)) :
    Odd (({(0 : Fin d)} ∩ rotPair a).card) ↔ a.val = 0 := by
  rw [singleton_zero_inter_pair_card]; by_cases h : a.val = 0 <;> simp [h]
/-- Source contract for `QecReproduction.singleton_last_mem_pair_iff` with the stated hypotheses. -/
lemma singleton_last_mem_pair_iff (a : Fin (d-1)) : rotLast d ∈ rotPair a ↔ a.val + 1 = d - 1 := by
  simp [rotPair, rotCast, rotSucc, rotLast, Fin.ext_iff]; omega
/-- Source contract for `QecReproduction.singleton_last_inter_pair_card` with the stated hypotheses. -/
lemma singleton_last_inter_pair_card (a : Fin (d-1)) :
    (({rotLast d} : Finset (Fin d)) ∩ rotPair a).card = if a.val + 1 = d - 1 then 1 else 0 := by
  by_cases h : a.val + 1 = d - 1
  · have : rotLast d ∈ rotPair a := (singleton_last_mem_pair_iff a).mpr h; simp [h, this]
  · have hnot : rotLast d ∉ rotPair a := by intro hh; exact h ((singleton_last_mem_pair_iff a).mp hh)
    have hempty : (({rotLast d} : Finset (Fin d)) ∩ rotPair a) = ∅ := by simp [hnot]
    rw [hempty]; simp [h]
/-- Source contract for `QecReproduction.singleton_last_inter_pair_odd_iff` with the stated hypotheses. -/
lemma singleton_last_inter_pair_odd_iff (a : Fin (d-1)) :
    Odd ((({rotLast d} : Finset (Fin d)) ∩ rotPair a).card) ↔ a.val + 1 = d - 1 := by
  rw [singleton_last_inter_pair_card]; by_cases h : a.val + 1 = d - 1 <;> simp [h]

/-- Source contract for `QecReproduction.pair_inter_zero_comm_card` with the stated hypotheses. -/
lemma pair_inter_zero_comm_card (a : Fin (d - 1)) :
  (rotPair a ∩ ({0} : Finset (Fin d))).card = (({0} : Finset (Fin d)) ∩ rotPair a).card := by rw [Finset.inter_comm]
/-- Source contract for `QecReproduction.pair_inter_last_comm_card` with the stated hypotheses. -/
lemma pair_inter_last_comm_card (a : Fin (d - 1)) :
  (rotPair a ∩ ({rotLast d} : Finset (Fin d))).card = (({rotLast d} : Finset (Fin d)) ∩ rotPair a).card := by rw [Finset.inter_comm]

/-- Source contract for `QecReproduction.face_zBoundary_even` with the stated hypotheses. -/
lemma face_zBoundary_even (i j : Fin (d-1)) (b : Fin (d-1))
    (hx : (i.val + j.val) % 2 = 0) (hd : d % 2 = 1) :
    Even (((rotPair i ∩ (if b.val % 2 = 0 then ({(0:Fin d)}) else ({rotLast d} : Finset (Fin d)))) ×ˢ
      (rotPair j ∩ rotPair b)).card) := by
  rw [Finset.card_product]
  by_contra h
  have ho : Odd ((rotPair i ∩ (if b.val % 2 = 0 then ({(0:Fin d)}) else ({rotLast d} : Finset (Fin d)))).card *
      (rotPair j ∩ rotPair b).card) := Nat.not_even_iff_odd.mp h
  have hri : Odd ((rotPair i ∩ (if b.val % 2 = 0 then ({(0:Fin d)}) else ({rotLast d} : Finset (Fin d)))).card) :=
    (Nat.odd_mul.mp ho).1
  have hcj : Odd ((rotPair j ∩ rotPair b).card) := (Nat.odd_mul.mp ho).2
  have hj := (pair_inter_odd_iff j b).mp hcj
  by_cases hb : b.val % 2 = 0
  · rw [ite_eq_left hb] at hri
    have hri' : Odd (({(0:Fin d)} ∩ rotPair i).card) := by rwa [Finset.inter_comm] at hri
    have hi0 := (singleton_zero_inter_pair_odd_iff i).mp hri'
    omega
  · rw [ite_eq_right hb] at hri
    have hri' : Odd ((({rotLast d} : Finset (Fin d)) ∩ rotPair i).card) := by rwa [Finset.inter_comm] at hri
    have hil := (singleton_last_inter_pair_odd_iff i).mp hri'
    omega
/-- Source contract for `QecReproduction.xBoundary_face_even` with the stated hypotheses. -/
lemma xBoundary_face_even (b : Fin (d-1)) (i j : Fin (d-1))
    (hz : (i.val + j.val) % 2 = 1) (hd : d % 2 = 1) :
    Even ((((if b.val % 2 = 0 then ({rotLast d} : Finset (Fin d)) else ({0} : Finset (Fin d))) ∩ rotPair j) ×ˢ
      (rotPair b ∩ rotPair i)).card) := by
  rw [Finset.card_product]
  by_contra h
  have ho : Odd (((if b.val % 2 = 0 then ({rotLast d} : Finset (Fin d)) else ({0} : Finset (Fin d))) ∩ rotPair j).card *
      (rotPair b ∩ rotPair i).card) := Nat.not_even_iff_odd.mp h
  have hcj : Odd (((if b.val % 2 = 0 then ({rotLast d} : Finset (Fin d)) else ({0} : Finset (Fin d))) ∩ rotPair j).card) :=
    (Nat.odd_mul.mp ho).1
  have hri : Odd ((rotPair b ∩ rotPair i).card) := (Nat.odd_mul.mp ho).2
  have hi := (pair_inter_odd_iff b i).mp hri
  by_cases hb : b.val % 2 = 0
  · rw [ite_eq_left hb] at hcj
    have hcj' : Odd (({rotLast d} : Finset (Fin d)) ∩ rotPair j).card := hcj
    have hjl := (singleton_last_inter_pair_odd_iff j).mp hcj'
    omega
  · rw [ite_eq_right hb] at hcj
    have hcj' : Odd (({0} : Finset (Fin d)) ∩ rotPair j).card := hcj
    have hj0 := (singleton_zero_inter_pair_odd_iff j).mp hcj'
    omega

/-- Source contract for `QecReproduction.boundary_boundary_even` with the stated hypotheses. -/
lemma boundary_boundary_even (b c : Fin (d-1)) (hd : d % 2 = 1) :
    Even (((rotPair b ∩ (if c.val % 2 = 0 then ({0} : Finset (Fin d)) else ({rotLast d} : Finset (Fin d)))) ×ˢ
      ((if b.val % 2 = 0 then ({rotLast d} : Finset (Fin d)) else ({0} : Finset (Fin d))) ∩ rotPair c)).card) := by
  rw [Finset.card_product]
  by_contra h
  have ho : Odd ((rotPair b ∩ (if c.val % 2 = 0 then ({0} : Finset (Fin d)) else ({rotLast d} : Finset (Fin d)))).card *
      ((if b.val % 2 = 0 then ({rotLast d} : Finset (Fin d)) else ({0} : Finset (Fin d))) ∩ rotPair c).card) :=
    Nat.not_even_iff_odd.mp h
  have hrow : Odd ((rotPair b ∩ (if c.val % 2 = 0 then ({0} : Finset (Fin d)) else ({rotLast d} : Finset (Fin d)))).card) :=
    (Nat.odd_mul.mp ho).1
  have hcol : Odd (((if b.val % 2 = 0 then ({rotLast d} : Finset (Fin d)) else ({0} : Finset (Fin d))) ∩ rotPair c).card) :=
    (Nat.odd_mul.mp ho).2
  by_cases hb : b.val % 2 = 0
  · by_cases hc : c.val % 2 = 0
    · rw [ite_eq_left hc] at hrow
      rw [ite_eq_left hb] at hcol
      have hrow' : Odd ((rotPair b ∩ ({0} : Finset (Fin d))).card) := hrow
      have hcol' : Odd (({rotLast d} : Finset (Fin d)) ∩ rotPair c).card := hcol
      have hb0 : b.val = 0 := by
        rw [pair_inter_zero_comm_card] at hrow'
        exact (singleton_zero_inter_pair_odd_iff b).mp hrow'
      have hcl := (singleton_last_inter_pair_odd_iff c).mp hcol'
      omega
    · rw [ite_eq_right hc] at hrow
      rw [ite_eq_left hb] at hcol
      have hrow' : Odd ((rotPair b ∩ ({rotLast d} : Finset (Fin d))).card) := hrow
      have hbl : b.val + 1 = d - 1 := by
        rw [pair_inter_last_comm_card] at hrow'
        exact (singleton_last_inter_pair_odd_iff b).mp hrow'
      omega
  · by_cases hc : c.val % 2 = 0
    · rw [ite_eq_left hc] at hrow
      rw [ite_eq_right hb] at hcol
      have hrow' : Odd ((rotPair b ∩ ({0} : Finset (Fin d))).card) := hrow
      have hb0 : b.val = 0 := by
        rw [pair_inter_zero_comm_card] at hrow'
        exact (singleton_zero_inter_pair_odd_iff b).mp hrow'
      omega
    · rw [ite_eq_right hc] at hrow
      rw [ite_eq_right hb] at hcol
      have hrow' : Odd ((rotPair b ∩ ({rotLast d} : Finset (Fin d))).card) := hrow
      have hcol' : Odd (({0} : Finset (Fin d)) ∩ rotPair c).card := hcol
      have hbl : b.val + 1 = d - 1 := by
        rw [pair_inter_last_comm_card] at hrow'
        exact (singleton_last_inter_pair_odd_iff b).mp hrow'
      have hc0 := (singleton_zero_inter_pair_odd_iff c).mp hcol'
      omega


/-- Row and column axes of an X check. -/
def rotXBox (d : Nat) [NeZero d] (i : RotCheck d) : Finset (Fin d) × Finset (Fin d) :=
  match i with
  | Sum.inl f =>
      if rotParity f = 0 then (rotPair f.1, rotPair f.2) else (∅, ∅)
  | Sum.inr b =>
      (rotPair b, if b.val % 2 = 0 then ({rotLast d} : Finset (Fin d)) else ({0} : Finset (Fin d)))

/-- Row and column axes of a Z check. -/
def rotZBox (d : Nat) [NeZero d] (i : RotCheck d) : Finset (Fin d) × Finset (Fin d) :=
  match i with
  | Sum.inl f =>
      if rotParity f = 1 then (rotPair f.1, rotPair f.2) else (∅, ∅)
  | Sum.inr b =>
      ((if b.val % 2 = 0 then ({0} : Finset (Fin d)) else ({rotLast d} : Finset (Fin d))), rotPair b)

/-- Source contract for `QecReproduction.rotXSupport_eq_box` with the stated hypotheses. -/
lemma rotXSupport_eq_box {d : Nat} [NeZero d] (i : RotCheck d) :
    rotXSupport i = (rotXBox d i).1 ×ˢ (rotXBox d i).2 := by
  rcases i with f | b
  · by_cases h : rotParity f = 0
    · simp [rotXSupport, rotXBox, h, rotFaceSupport_eq_pair_product]
    · simp [rotXSupport, rotXBox, h]
  · by_cases hb : b.val % 2 = 0 <;>
      simp [rotXSupport, rotXBox, hb, rotXBoundarySupport, rotPair]

/-- Source contract for `QecReproduction.rotZSupport_eq_box` with the stated hypotheses. -/
lemma rotZSupport_eq_box {d : Nat} [NeZero d] (i : RotCheck d) :
    rotZSupport i = (rotZBox d i).1 ×ˢ (rotZBox d i).2 := by
  rcases i with f | b
  · by_cases h : rotParity f = 1
    · simp [rotZSupport, rotZBox, h, rotFaceSupport_eq_pair_product]
    · simp [rotZSupport, rotZBox, h]
  · by_cases hb : b.val % 2 = 0 <;>
      simp [rotZSupport, rotZBox, hb, rotZBoundarySupport, rotPair]

/-- Source contract for `QecReproduction.rotXBox_fst_even` with the stated hypotheses. -/
lemma rotXBox_fst_even {d : Nat} [NeZero d] (i : RotCheck d) :
    Even (rotXBox d i).1.card := by
  rcases i with f | b
  · by_cases h : rotParity f = 0
    · simp [rotXBox, h, pair_card]
    · simp [rotXBox, h]
  · simp [rotXBox, pair_card]

/-- Source contract for `QecReproduction.colParity_rotXSupport` with the stated hypotheses. -/
lemma colParity_rotXSupport {d : Nat} [NeZero d] (i : RotCheck d) (j : Fin d) :
    rotatedSurfaceGeneral_colParity (rotXSupport i) j = 0 := by
  unfold rotatedSurfaceGeneral_colParity
  rw [rotXSupport_eq_box, Finset.filter_product_right (fun x : Fin d => x = j), Finset.card_product]
  rw [ZMod.natCast_eq_zero_iff_even]
  exact Even.mul_right (rotXBox_fst_even i) _

/-- Source contract for `QecReproduction.colParityVec_zero` with the stated hypotheses. -/
lemma colParityVec_zero {d : Nat} (j : Fin d) :
    colParityVec (0 : RotData d → ZMod 2) j = 0 := by
  simp [colParityVec]

/-- Source contract for `QecReproduction.colParityVec_add` with the stated hypotheses. -/
lemma colParityVec_add {d : Nat} (x y : RotData d → ZMod 2) (j : Fin d) :
    colParityVec (x + y) j = colParityVec x j + colParityVec y j := by
  simp [colParityVec, Finset.sum_add_distrib]

/-- Source contract for `QecReproduction.colParityVec_smul` with the stated hypotheses. -/
lemma colParityVec_smul {d : Nat} (a : ZMod 2)
    (x : RotData d → ZMod 2) (j : Fin d) :
    colParityVec (a • x) j = a * colParityVec x j := by
  simp [colParityVec, Finset.mul_sum]

/-- Source contract for `QecReproduction.colParityVec_row` with the stated hypotheses. -/
lemma colParityVec_row {d : Nat} [NeZero d] (i : RotCheck d) (j : Fin d) :
    colParityVec (fun q => rotHx d i q) j = 0 := by
  rw [colParityVec_eq_support]
  have hsupp : rotSupport (fun q => rotHx d i q) = rotXSupport i := by
    ext q
    simp [rotSupport, rotHx]
  rw [hsupp, colParity_rotXSupport]

noncomputable def colParityLin (d : Nat) [NeZero d] :
    (RotData d → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun x := colParityVec x 0
  map_add' := by
    intro x y
    exact colParityVec_add x y 0
  map_smul' := by
    intro a x
    simpa using colParityVec_smul a x 0

/-- Source contract for `QecReproduction.colParityVec_eq_zero_of_mem_rowspace` with the stated hypotheses. -/
lemma colParityVec_eq_zero_of_mem_rowspace {d : Nat} [NeZero d]
    {x : RotData d → ZMod 2}
    (hx : x ∈ LinearMap.range (Matrix.mulVecLin (rotHx d)ᵀ)) (j : Fin d) :
    colParityVec x j = 0 := by
  rcases hx with ⟨a, rfl⟩
  unfold colParityVec
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, Matrix.transpose_apply, dotProduct]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro c hc
  have hmul : (∑ i : Fin d, rotHx d c (i, j)) * a c =
      ∑ i : Fin d, rotHx d c (i, j) * a c := by
    simpa using Finset.sum_mul (Finset.univ : Finset (Fin d))
      (fun i => rotHx d c (i, j)) (a c)
  have hrow : (∑ i : Fin d, rotHx d c (i, j)) = 0 := by
    simpa [colParityVec] using colParityVec_row c j
  rw [← hmul, hrow, zero_mul]

/-- Source contract for `QecReproduction.mem_rotPair_iff` with the stated hypotheses. -/
lemma mem_rotPair_iff {d : Nat} [NeZero d] {r : Fin d} {i : Fin (d - 1)} :
    r ∈ rotPair i ↔ r.val = i.val ∨ r.val = i.val + 1 := by
  simp [rotPair, rotCast, rotSucc, Fin.ext_iff]

/-- Source contract for `QecReproduction.mem_rotSweepChecks` with the stated hypotheses. -/
lemma mem_rotSweepChecks {d : Nat} [NeZero d] (j : Fin (d - 1))
    (c : RotCheck d) :
    c ∈ rotSweepChecks d j ↔
      (∃ i : Fin (d - 1), c = Sum.inl (i, j) ∧
        (i.val + j.val) % 2 = 1) ∨ c = Sum.inr j := by
  unfold rotSweepChecks
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, Finset.mem_singleton, true_and]
  constructor
  · rintro (⟨i, hi, rfl⟩ | rfl)
    · exact Or.inl ⟨i, rfl, hi⟩
    · exact Or.inr rfl
  · rintro (⟨i, rfl, hi⟩ | rfl)
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr rfl

/-- Source contract for `QecReproduction.mem_rotZSupport_inl` with the stated hypotheses. -/
lemma mem_rotZSupport_inl {d : Nat} [NeZero d]
    (i j : Fin (d - 1)) (q : RotData d) :
    q ∈ rotZSupport (Sum.inl (i, j)) ↔
      rotParity (i, j) = 1 ∧ q.1 ∈ rotPair i ∧ q.2 ∈ rotPair j := by
  rw [rotZSupport_eq_box]
  by_cases h : rotParity (i, j) = 1 <;>
    simp [rotZBox, h, Finset.mem_product]

/-- Source contract for `QecReproduction.mem_singleton_product` with the stated hypotheses. -/
lemma mem_singleton_product {α β : Type*} [_decidableEqα : DecidableEq α]
    (a : α) (s : Finset β) (q : α × β) :
    q ∈ ({a} : Finset α) ×ˢ s ↔ q.1 = a ∧ q.2 ∈ s := by
  rcases q with ⟨x, y⟩
  simp only [Finset.mem_product, Finset.mem_singleton]

/-- Source contract for `QecReproduction.mem_rotZSupport_inr` with the stated hypotheses. -/
lemma mem_rotZSupport_inr {d : Nat} [NeZero d]
    (j : Fin (d - 1)) (q : RotData d) :
    q ∈ rotZSupport (Sum.inr j) ↔
      (if j.val % 2 = 0 then q.1 = (0 : Fin d) else q.1 = rotLast d) ∧
        q.2 ∈ rotPair j := by
  rw [rotZSupport_eq_box]
  by_cases h : j.val % 2 = 0
  · rw [show (rotZBox d (Sum.inr j)).1 ×ˢ (rotZBox d (Sum.inr j)).2 =
        (({0} : Finset (Fin d)) ×ˢ rotPair j) by
        simp only [rotZBox, ite_eq_left h]]
    rw [mem_singleton_product]
    simp [h]
  · rw [show (rotZBox d (Sum.inr j)).1 ×ˢ (rotZBox d (Sum.inr j)).2 =
        (({rotLast d} : Finset (Fin d)) ×ˢ rotPair j) by
        simp only [rotZBox, ite_eq_right h]]
    rw [mem_singleton_product]
    simp [h]

/-- Source contract for `QecReproduction.card_fin_pred_odd` with the stated hypotheses. -/
lemma card_fin_pred_odd {d : Nat} [NeZero d] (hd : d % 2 = 1) :
    ((Finset.univ : Finset (Fin (d - 1))).filter
      (fun i => i.val % 2 = 1)).card = (d - 1) / 2 := by
  have hbij : ((Finset.univ : Finset (Fin (d - 1))).filter
      (fun i => i.val % 2 = 1)).card =
      ((Finset.univ : Finset (Fin d)).filter
        (fun i => i.val < d - 1 ∧ i.val % 2 = 1)).card := by
    refine Finset.card_bij (fun i _ => rotCast i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      constructor
      · simp [rotCast]
      · simpa [rotCast] using hi
    · intro a ha b hb h
      apply Fin.ext
      simpa [rotCast] using congrArg Fin.val h
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      refine ⟨⟨x.val, by omega⟩, ?_, ?_⟩
      · simpa using hx.2
      · ext
        rfl
  rw [hbij, card_fin_lt_odd hd]

/-- Source contract for `QecReproduction.card_fin_pred_even` with the stated hypotheses. -/
lemma card_fin_pred_even {d : Nat} [NeZero d] (hd : d % 2 = 1) :
    ((Finset.univ : Finset (Fin (d - 1))).filter
      (fun i => i.val % 2 = 0)).card = (d - 1) / 2 := by
  have hbij : ((Finset.univ : Finset (Fin (d - 1))).filter
      (fun i => i.val % 2 = 0)).card =
      ((Finset.univ : Finset (Fin d)).filter
        (fun i => i.val < d - 1 ∧ i.val % 2 = 0)).card := by
    refine Finset.card_bij (fun i _ => rotCast i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      constructor
      · simp [rotCast]
      · simpa [rotCast] using hi
    · intro a ha b hb h
      apply Fin.ext
      simpa [rotCast] using congrArg Fin.val h
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      refine ⟨⟨x.val, by omega⟩, ?_, ?_⟩
      · simpa using hx.2
      · ext
        rfl
  rw [hbij, card_fin_lt_even hd]

/-- Source contract for `QecReproduction.rotSweep_face_count` with the stated hypotheses. -/
lemma rotSweep_face_count {d : Nat} [NeZero d] (hd : d % 2 = 1)
    (j : Fin (d - 1)) :
    ((Finset.univ : Finset (Fin (d - 1))).filter
      (fun i => (i.val + j.val) % 2 = 1)).card = (d - 1) / 2 := by
  by_cases hj : j.val % 2 = 0
  · rw [show ((Finset.univ : Finset (Fin (d - 1))).filter
        (fun i => (i.val + j.val) % 2 = 1)) =
        ((Finset.univ : Finset (Fin (d - 1))).filter
          (fun i => i.val % 2 = 1)) from by
      apply Finset.filter_congr
      intro i hi
      omega]
    rw [card_fin_pred_odd hd]
  · rw [show ((Finset.univ : Finset (Fin (d - 1))).filter
        (fun i => (i.val + j.val) % 2 = 1)) =
        ((Finset.univ : Finset (Fin (d - 1))).filter
          (fun i => i.val % 2 = 0)) from by
      apply Finset.filter_congr
      intro i hi
      omega]
    rw [card_fin_pred_even hd]

/-- Source contract for `QecReproduction.rotRow_card` with the stated hypotheses. -/
lemma rotRow_card {d : Nat} (i : Fin d) : (rotRow d i).card = d := by
  have hbij : (rotRow d i).card = (Finset.univ : Finset (Fin d)).card := by
    refine Finset.card_bij (fun q _ => q.2) ?_ ?_ ?_
    · intro q hq
      simp
    · intro a ha b hb h
      rcases a with ⟨a1,a2⟩
      rcases b with ⟨b1,b2⟩
      simp [rotRow] at ha hb
      subst a1; subst b1
      exact Prod.ext rfl h
    · intro a ha
      refine ⟨(i, a), ?_, rfl⟩
      simp [rotRow]
  simpa using hbij

/-- Source contract for `QecReproduction.rotColumn_card` with the stated hypotheses. -/
lemma rotColumn_card {d : Nat} (j : Fin d) : (rotColumn d j).card = d := by
  have hbij : (rotColumn d j).card = (Finset.univ : Finset (Fin d)).card := by
    refine Finset.card_bij (fun q _ => q.1) ?_ ?_ ?_
    · intro q hq
      simp
    · intro a ha b hb h
      rcases a with ⟨a1,a2⟩
      rcases b with ⟨b1,b2⟩
      simp [rotColumn, eq_comm] at ha hb
      subst a2; subst b2
      exact Prod.ext h rfl
    · intro a ha
      refine ⟨(a, j), ?_, rfl⟩
      simp [rotColumn, eq_comm]
  simpa using hbij

/-- Source contract for `QecReproduction.rotColumn_disjoint` with the stated hypotheses. -/
lemma rotColumn_disjoint {d : Nat} {j k : Fin d} (hjk : j ≠ k) :
    Disjoint (rotColumn d j) (rotColumn d k) := by
  rw [Finset.disjoint_left]
  intro q hj hk
  simp [rotColumn, eq_comm] at hj hk
  exact hjk (hj.trans hk.symm)

/-- Source contract for `QecReproduction.mem_rotPair_cols` with the stated hypotheses. -/
lemma mem_rotPair_cols {d : Nat} [NeZero d] {r : Fin d} {j : Fin (d - 1)}
    (h : r ∈ rotPair j) : r = rotCast j ∨ r = rotSucc j := by
  rw [mem_rotPair_iff] at h
  rcases h with h | h
  · left
    ext
    simpa [rotCast] using h
  · right
    ext
    simpa [rotSucc] using h

/-- Source contract for `QecReproduction.rotSweep_support_subset` with the stated hypotheses. -/
lemma rotSweep_support_subset {d : Nat} [NeZero d]
    (j : Fin (d - 1)) {c : RotCheck d} (hc : c ∈ rotSweepChecks d j) :
    rotZSupport c ⊆ rotColumn d (rotCast j) ∪ rotColumn d (rotSucc j) := by
  intro q hq
  rw [mem_rotSweepChecks] at hc
  rcases hc with ⟨i, rfl, hi⟩ | rfl
  · have hq' := (mem_rotZSupport_inl i j q).mp hq
    rcases mem_rotPair_cols hq'.2.2 with h | h <;> simp [rotColumn, h]
  · have hq' := (mem_rotZSupport_inr j q).mp hq
    rcases mem_rotPair_cols hq'.2 with h | h <;> simp [rotColumn, h]

/-- Source contract for `QecReproduction.rotFaceSupport_card` with the stated hypotheses. -/
lemma rotFaceSupport_card {d : Nat} [NeZero d] (i : RotFace d) :
    (rotFaceSupport i).card = 4 := by
  rw [rotFaceSupport_eq_pair_product, Finset.card_product, pair_card, pair_card]

/-- Source contract for `QecReproduction.rotZSupport_face_card` with the stated hypotheses. -/
lemma rotZSupport_face_card {d : Nat} [NeZero d] (i j : Fin (d - 1))
    (h : rotParity (i, j) = 1) :
    (rotZSupport (Sum.inl (i, j))).card = 4 := by
  rw [rotZSupport, ite_eq_left h, rotFaceSupport_card]

/-- Source contract for `QecReproduction.rotZSupport_boundary_card` with the stated hypotheses. -/
lemma rotZSupport_boundary_card {d : Nat} [NeZero d] (j : Fin (d - 1)) :
    (rotZSupport (Sum.inr j)).card = 2 := by
  rw [rotZSupport_eq_box]
  rw [Finset.card_product]
  by_cases h : j.val % 2 = 0 <;> simp [rotZBox, h, pair_card]

/-- Source contract for `QecReproduction.rotColumn_eq_image` with the stated hypotheses. -/
lemma rotColumn_eq_image {d : Nat} (j : Fin d) :
    rotColumn d j = (Finset.univ : Finset (Fin d)).image (fun i => (i, j)) := by
  ext q
  rcases q with ⟨a, b⟩
  simp [rotColumn, eq_comm]

/-- Source contract for `QecReproduction.sum_rotColumn` with the stated hypotheses. -/
lemma sum_rotColumn {d : Nat} (x : RotData d → ZMod 2) (j : Fin d) :
    (∑ q ∈ rotColumn d j, x q) = colParityVec x j := by
  rw [rotColumn_eq_image, Finset.sum_image]
  · rfl
  · intro a ha b hb h
    exact congrArg Prod.fst h

/-- Source contract for `QecReproduction.rotHz_mulVec_apply` with the stated hypotheses. -/
lemma rotHz_mulVec_apply {d : Nat} [NeZero d]
    (x : RotData d → ZMod 2) (c : RotCheck d) :
    ((rotHz d) *ᵥ x) c = ∑ q ∈ rotZSupport c, x q := by
  rw [Matrix.mulVec, dotProduct]
  simp only [rotHz]
  have hsupp : rotZSupport c = Finset.univ.filter (fun q => q ∈ rotZSupport c) := by
    ext q
    simp
  rw [hsupp, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro q hq
  by_cases h : q ∈ rotZSupport c <;> simp [h]

noncomputable def rotTopRowVec (d : Nat) [NeZero d] : RotData d → ZMod 2 :=
  fun q => if q.1 = (0 : Fin d) then 1 else 0

/-- Source contract for `QecReproduction.colParityVec_top` with the stated hypotheses. -/
lemma colParityVec_top {d : Nat} [NeZero d] (j : Fin d) :
    colParityVec (rotTopRowVec d) j = 1 := by
  unfold colParityVec rotTopRowVec
  rw [Finset.sum_ite_eq' (Finset.univ : Finset (Fin d)) (0 : Fin d)
    (fun _ => (1 : ZMod 2))]
  simp

/-- Source contract for `QecReproduction.rotZBox_snd_even` with the stated hypotheses. -/
lemma rotZBox_snd_even {d : Nat} [NeZero d] (c : RotCheck d) :
    Even (rotZBox d c).2.card := by
  rcases c with f | b
  · by_cases h : rotParity f = 1 <;> simp [rotZBox, h, pair_card]
  · simp [rotZBox, pair_card]

/-- Source contract for `QecReproduction.rotZSupport_top_inter_even` with the stated hypotheses. -/
lemma rotZSupport_top_inter_even {d : Nat} [NeZero d] (c : RotCheck d) :
    Even ((rotZSupport c).filter (fun q => q.1 = (0 : Fin d))).card := by
  rw [rotZSupport_eq_box, Finset.filter_product_left (fun x : Fin d => x = (0 : Fin d)), Finset.card_product]
  exact Even.mul_left (rotZBox_snd_even c) _

/-- Source contract for `QecReproduction.rotTopRowVec_mem_ker` with the stated hypotheses. -/
lemma rotTopRowVec_mem_ker {d : Nat} [NeZero d] :
    rotTopRowVec d ∈ LinearMap.ker (Matrix.mulVecLin (rotHz d)) := by
  rw [LinearMap.mem_ker]
  funext c
  change ((rotHz d) *ᵥ rotTopRowVec d) c = 0
  rw [rotHz_mulVec_apply]
  have hsum : (∑ q ∈ rotZSupport c, rotTopRowVec d q) =
      ((rotZSupport c).filter (fun q => q.1 = (0 : Fin d))).card := by
    rw [← Finset.sum_boole (p := fun q : RotData d => q.1 = (0 : Fin d))
      (rotZSupport c)]
    apply Finset.sum_congr rfl
    intro q hq
    simp [rotTopRowVec]
  rw [hsum, ZMod.natCast_eq_zero_iff_even]
  exact rotZSupport_top_inter_even c

/-- Source contract for `QecReproduction.rotTopRowVec_support_card` with the stated hypotheses. -/
lemma rotTopRowVec_support_card {d : Nat} [NeZero d] :
    (rotSupport (rotTopRowVec d)).card = d := by
  have hsupp : rotSupport (rotTopRowVec d) = rotRow d 0 := by
    ext q
    by_cases h : q.1 = (0 : Fin d) <;> simp [rotSupport, rotTopRowVec, rotRow, h]
  rw [hsupp, rotRow_card]

/-- Source contract for `QecReproduction.rotTopRowVec_not_mem_rowspace` with the stated hypotheses. -/
lemma rotTopRowVec_not_mem_rowspace {d : Nat} [NeZero d] :
    rotTopRowVec d ∉ LinearMap.range (Matrix.mulVecLin (rotHx d)ᵀ) := by
  intro hx
  have hzero := colParityVec_eq_zero_of_mem_rowspace (x := rotTopRowVec d) hx 0
  have htop := colParityVec_top (d := d) 0
  rw [hzero] at htop
  exact zero_ne_one htop

/-- Source contract for `QecReproduction.rotSweep_face_disjoint` with the stated hypotheses. -/
lemma rotSweep_face_disjoint {d : Nat} [NeZero d]
    (j : Fin (d - 1)) {i k : Fin (d - 1)} (hik : i ≠ k) :
    Disjoint (rotZSupport (Sum.inl (i, j)))
      (rotZSupport (Sum.inl (k, j))) := by
  rw [Finset.disjoint_left]
  intro q hqi hqk
  have hpi := (mem_rotZSupport_inl i j q).mp hqi
  have hpk := (mem_rotZSupport_inl k j q).mp hqk
  have hpi1 : (i.val + j.val) % 2 = 1 := by
    simpa [rotParity] using hpi.1
  have hpk1 : (k.val + j.val) % 2 = 1 := by
    simpa [rotParity] using hpk.1
  have hirow := (mem_rotPair_iff.mp hpi.2.1)
  have hkrow := (mem_rotPair_iff.mp hpk.2.1)
  have hik' : i = k := by
    apply Fin.ext
    rcases hirow with hi | hi <;> rcases hkrow with hk | hk <;> omega
  exact hik hik'

/-- Source contract for `QecReproduction.rotSweep_boundary_face_disjoint` with the stated hypotheses. -/
lemma rotSweep_boundary_face_disjoint {d : Nat} [NeZero d]
    (hd : d % 2 = 1) (j : Fin (d - 1)) (i : Fin (d - 1)) :
    Disjoint (rotZSupport (Sum.inr j))
      (rotZSupport (Sum.inl (i, j))) := by
  rw [Finset.disjoint_left]
  intro q hb hf
  have hpb := (mem_rotZSupport_inr j q).mp hb
  have hpf := (mem_rotZSupport_inl i j q).mp hf
  have hpar : (i.val + j.val) % 2 = 1 := by
    simpa [rotParity] using hpf.1
  have hrow := (mem_rotPair_iff.mp hpf.2.1)
  by_cases hj : j.val % 2 = 0
  · have hqeq : q.1 = (0 : Fin d) := by
      rw [ite_eq_left hj] at hpb
      exact hpb.1
    have hq0 : q.1.val = 0 := congrArg Fin.val hqeq
    rcases hrow with h | h <;> omega
  · have hqeq : q.1 = rotLast d := by
      rw [ite_eq_right hj] at hpb
      exact hpb.1
    have hqlast : q.1.val = d - 1 := by
      simpa [rotLast] using congrArg Fin.val hqeq
    rcases hrow with h | h <;> omega

/-- Source contract for `QecReproduction.rotSweep_pairwiseDisjoint` with the stated hypotheses. -/
lemma rotSweep_pairwiseDisjoint {d : Nat} [NeZero d] (hd : d % 2 = 1)
    (j : Fin (d - 1)) :
    ((rotSweepChecks d j : Finset (RotCheck d)) : Set (RotCheck d)).PairwiseDisjoint
      (rotZSupport (d := d)) := by
  intro c hc c' hc' hne
  have hc_mem : c ∈ rotSweepChecks d j := by simpa using hc
  have hc'_mem : c' ∈ rotSweepChecks d j := by simpa using hc'
  rw [mem_rotSweepChecks] at hc_mem hc'_mem
  rcases hc_mem with ⟨i, rfl, hi⟩ | rfl
  · rcases hc'_mem with ⟨k, rfl, hk⟩ | rfl
    · by_cases hik : i = k
      · subst k
        exact (hne rfl).elim
      · exact rotSweep_face_disjoint j hik
    · exact (rotSweep_boundary_face_disjoint hd j i).symm
  · rcases hc'_mem with ⟨k, rfl, hk⟩ | rfl
    · exact rotSweep_boundary_face_disjoint hd j k
    · exact (hne rfl).elim

/-- Source contract for `QecReproduction.rotSweep_support_card_sum` with the stated hypotheses. -/
lemma rotSweep_support_card_sum {d : Nat} [NeZero d] (hd : d % 2 = 1)
    (j : Fin (d - 1)) :
    (∑ c ∈ rotSweepChecks d j, (rotZSupport c).card) = 2 * d := by
  let s : Finset (Fin (d - 1)) :=
    Finset.univ.filter (fun i => (i.val + j.val) % 2 = 1)
  have hdisj : Disjoint (s.image (fun i => (Sum.inl (i, j) : RotCheck d)))
      ({Sum.inr j} : Finset (RotCheck d)) := by
    rw [Finset.disjoint_left]
    intro c hc hc'
    rcases Finset.mem_image.mp hc with ⟨i, hi, rfl⟩
    simp at hc'
  have hinj : Set.InjOn (fun i : Fin (d - 1) => (Sum.inl (i, j) : RotCheck d)) (↑s) := by
    intro a ha b hb h
    exact (Prod.mk.inj (Sum.inl.inj h)).1
  rw [rotSweepChecks, Finset.sum_union hdisj]
  rw [Finset.sum_image hinj]
  have hface : (∑ i ∈ s, (rotZSupport (Sum.inl (i, j))).card) = 4 * s.card := by
    calc
      (∑ i ∈ s, (rotZSupport (Sum.inl (i, j))).card)
          = ∑ _i ∈ s, (4 : Nat) := by
            apply Finset.sum_congr rfl
            intro i hi
            exact rotZSupport_face_card i j (by simpa [s, rotParity] using hi)
      _ = s.card * 4 := by
            rw [Finset.sum_const, smul_eq_mul]
      _ = 4 * s.card := by ring
  rw [hface, Finset.sum_singleton, rotZSupport_boundary_card,
    show s.card = (d - 1) / 2 by simpa [s] using rotSweep_face_count hd j]
  omega

/-- Source contract for `QecReproduction.rotSweep_biUnion_card` with the stated hypotheses. -/
lemma rotSweep_biUnion_card {d : Nat} [NeZero d] (hd : d % 2 = 1)
    (j : Fin (d - 1)) :
    ((rotSweepChecks d j).biUnion (rotZSupport (d := d))).card = 2 * d := by
  rw [Finset.card_biUnion (rotSweep_pairwiseDisjoint hd j)]
  exact rotSweep_support_card_sum hd j

/-- Source contract for `QecReproduction.rotColumn_pair_card` with the stated hypotheses. -/
lemma rotColumn_pair_card {d : Nat} [NeZero d] (j : Fin (d - 1)) :
    (rotColumn d (rotCast j) ∪ rotColumn d (rotSucc j)).card = 2 * d := by
  rw [Finset.card_union_of_disjoint (rotColumn_disjoint (rotCast_ne_succ j))]
  rw [rotColumn_card, rotColumn_card]
  omega

/-- Source contract for `QecReproduction.rotSweep_biUnion_eq` with the stated hypotheses. -/
lemma rotSweep_biUnion_eq {d : Nat} [NeZero d] (hd : d % 2 = 1)
    (j : Fin (d - 1)) :
    (rotSweepChecks d j).biUnion (rotZSupport (d := d)) =
      rotColumn d (rotCast j) ∪ rotColumn d (rotSucc j) := by
  apply Finset.eq_of_subset_of_card_le
  · intro q hq
    rcases Finset.mem_biUnion.mp hq with ⟨c, hc, hqsup⟩
    exact rotSweep_support_subset j hc hqsup
  · rw [rotSweep_biUnion_card hd j, rotColumn_pair_card j]

/-- Source contract for `QecReproduction.colParityVec_adjacent_of_ker` with the stated hypotheses. -/
lemma colParityVec_adjacent_of_ker {d : Nat} [NeZero d] (hd : d % 2 = 1)
    {x : RotData d → ZMod 2} (hx : (rotHz d) *ᵥ x = 0) (j : Fin (d - 1)) :
    colParityVec x (rotCast j) + colParityVec x (rotSucc j) = 0 := by
  have hzero : ∀ c ∈ rotSweepChecks d j,
      (∑ q ∈ rotZSupport c, x q) = 0 := by
    intro c hc
    have hc' := congrFun hx c
    rwa [rotHz_mulVec_apply] at hc'
  have hsum0 : (∑ c ∈ rotSweepChecks d j,
      ∑ q ∈ rotZSupport c, x q) = 0 := by
    apply Finset.sum_eq_zero
    intro c hc
    exact hzero c hc
  have hbi := Finset.sum_biUnion (s := rotSweepChecks d j)
    (t := rotZSupport (d := d)) (f := x) (rotSweep_pairwiseDisjoint hd j)
  rw [hsum0] at hbi
  rw [rotSweep_biUnion_eq hd j] at hbi
  have hdisjcol : Disjoint (rotColumn d (rotCast j)) (rotColumn d (rotSucc j)) :=
    rotColumn_disjoint (rotCast_ne_succ j)
  have htarget : (∑ q ∈ rotColumn d (rotCast j) ∪ rotColumn d (rotSucc j), x q) =
      colParityVec x (rotCast j) + colParityVec x (rotSucc j) := by
    rw [Finset.sum_union hdisjcol, sum_rotColumn, sum_rotColumn]
  rwa [htarget] at hbi

/-- Source contract for `QecReproduction.colParityVec_adjacent_of_mem_ker` with the stated hypotheses. -/
lemma colParityVec_adjacent_of_mem_ker {d : Nat} [NeZero d]
    (hd : d % 2 = 1) {x : RotData d → ZMod 2}
    (hx : x ∈ LinearMap.ker (Matrix.mulVecLin (rotHz d))) (j : Fin (d - 1)) :
    colParityVec x (rotCast j) + colParityVec x (rotSucc j) = 0 := by
  apply colParityVec_adjacent_of_ker hd _ j
  simpa [Matrix.mulVecLin_apply] using LinearMap.mem_ker.mp hx

/-- Source contract for `QecReproduction.colParityVec_eq_const_of_mem_ker` with the stated hypotheses. -/
lemma colParityVec_eq_const_of_mem_ker {d : Nat} [NeZero d]
    (hd : d % 2 = 1) {x : RotData d → ZMod 2}
    (hx : x ∈ LinearMap.ker (Matrix.mulVecLin (rotHz d))) (j : Fin d) :
    colParityVec x j = colParityVec x 0 := by
  suffices h : ∀ n (hn : n < d), colParityVec x ⟨n, hn⟩ = colParityVec x 0 by
    exact h j.val j.isLt
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn
      by_cases h0 : n = 0
      · subst n
        simp
      · let k : Fin (d - 1) := ⟨n - 1, by omega⟩
        have hprev : colParityVec x (⟨n - 1, by omega⟩ : Fin d) =
            colParityVec x 0 := by
          exact ih (n - 1) (by omega) (by omega)
        have hadj := colParityVec_adjacent_of_mem_ker hd hx k
        have heq : colParityVec x (rotCast k) = colParityVec x (rotSucc k) := by
          have h' := eq_neg_of_add_eq_zero_left hadj
          simpa using h'
        have hsucc : (⟨n, hn⟩ : Fin d) = rotSucc k := by
          ext
          simp [k, rotSucc]
          omega
        have hcast : (⟨n - 1, by omega⟩ : Fin d) = rotCast k := by
          ext
          simp [k, rotCast]
        rw [hsucc, ← heq, ← hcast]
        exact hprev

/-- Source contract for `QecReproduction.rot_inter_card_eq` with the stated hypotheses. -/
lemma rot_inter_card_eq {d : Nat} [NeZero d] (i j : RotCheck d) :
    (rotXSupport i ∩ rotZSupport j).card =
      ((rotXBox d i).1 ∩ (rotZBox d j).1).card *
        ((rotXBox d i).2 ∩ (rotZBox d j).2).card := by
  rw [rotXSupport_eq_box, rotZSupport_eq_box, Finset.product_inter_product, Finset.card_product]

end BoundaryLemmas



/-- Source contract for `QecReproduction.face_face_even` with the stated hypotheses. -/
lemma face_face_even {d : Nat} [NeZero d] (i j i' j' : Fin (d-1))
    (hx : (i.val + j.val) % 2 = 0) (hz : (i'.val + j'.val) % 2 = 1) :
    Even (((rotPair i ∩ rotPair i') ×ˢ (rotPair j ∩ rotPair j')).card) := by
  rw [Finset.card_product]
  by_contra h
  have ho : Odd ((rotPair i ∩ rotPair i').card * (rotPair j ∩ rotPair j').card) :=
    Nat.not_even_iff_odd.mp h
  have hri : Odd ((rotPair i ∩ rotPair i').card) := (Nat.odd_mul.mp ho).1
  have hcj : Odd ((rotPair j ∩ rotPair j').card) := (Nat.odd_mul.mp ho).2
  have hi := (pair_inter_odd_iff i i').mp hri
  have hj := (pair_inter_odd_iff j j').mp hcj
  omega

/-- Source contract for `QecReproduction.rot_inter_card_even` with the stated hypotheses. -/
lemma rot_inter_card_even {d : Nat} [NeZero d] (hd : d % 2 = 1) (i j : RotCheck d) :
    Even ((rotXSupport i ∩ rotZSupport j).card) := by
  rw [rot_inter_card_eq]
  rcases i with f | b <;> rcases j with g | c
  · by_cases hx : rotParity f = 0
    · by_cases hz : rotParity g = 1
      · simpa [rotXBox, rotZBox, hx, hz, Finset.card_product] using
          face_face_even f.1 f.2 g.1 g.2 hx hz
      · simp [rotXBox, rotZBox, hx, hz]
    · simp [rotXBox, rotZBox, hx]
  · by_cases hx : rotParity f = 0
    · simpa [rotXBox, rotZBox, hx, Finset.card_product] using
        face_zBoundary_even f.1 f.2 c hx hd
    · simp [rotXBox, rotZBox, hx]
  · by_cases hz : rotParity g = 1
    · simpa [rotXBox, rotZBox, hz, Finset.card_product, Finset.inter_comm, Nat.mul_comm] using
        xBoundary_face_even b g.1 g.2 hz hd
    · simp [rotXBox, rotZBox, hz]
  · simpa [rotXBox, rotZBox, Finset.card_product] using
      boundary_boundary_even b c hd


/-- Source contract for `QecReproduction.rot_mul_apply_eq_card` with the stated hypotheses. -/
lemma rot_mul_apply_eq_card {d : Nat} [NeZero d] (i j : RotCheck d) :
    (rotHx d * (rotHz d)ᵀ) i j =
      ((rotXSupport i ∩ rotZSupport j).card : ZMod 2) := by
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, rotHx, rotHz]
  have hterm : ∀ x : RotData d,
      (if x ∈ rotXSupport i then (1 : ZMod 2) else 0) *
        (if x ∈ rotZSupport j then 1 else 0) =
      if x ∈ rotXSupport i ∩ rotZSupport j then 1 else 0 := by
    intro x
    by_cases hx : x ∈ rotXSupport i <;> by_cases hz : x ∈ rotZSupport j <;>
      simp [hx, hz]
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  rw [Finset.sum_const]
  have hfilter : (Finset.univ.filter (fun x : RotData d =>
      x ∈ rotXSupport i ∩ rotZSupport j)) =
      rotXSupport i ∩ rotZSupport j := by
    ext x
    simp
  rw [hfilter]
  simp

/-- Source contract for `QecReproduction.rotatedCompat_mod` with the stated hypotheses. -/
theorem rotatedCompat_mod {d : Nat} [NeZero d] (hd : d % 2 = 1) :
    RotatedCompat d := by
  unfold RotatedCompat
  ext i j
  simp only [Matrix.zero_apply]
  rw [rot_mul_apply_eq_card, ZMod.natCast_eq_zero_iff_even]
  exact rot_inter_card_even hd i j

/-- Source contract for `QecReproduction.rotatedCompat_of_odd` with the stated hypotheses. -/
theorem rotatedCompat_of_odd {d : Nat} [NeZero d] (hodd : Odd d) :
    RotatedCompat d := by
  have hd : d % 2 = 1 := by
    rcases hodd with ⟨k, hk⟩
    omega
  exact rotatedCompat_mod hd


/-- Source contract for `QecReproduction.rowspace_mem_ker_rotHz` with the stated hypotheses. -/
lemma rowspace_mem_ker_rotHz {d : Nat} [NeZero d] (hodd : Odd d)
    {x : RotData d → ZMod 2}
    (hx : x ∈ LinearMap.range (Matrix.mulVecLin (rotHx d)ᵀ)) :
    x ∈ LinearMap.ker (Matrix.mulVecLin (rotHz d)) := by
  have hd : d % 2 = 1 := by
    rcases hodd with ⟨k, hk⟩
    omega
  have hcompat : rotHx d * (rotHz d)ᵀ = 0 := rotatedCompat_of_odd hodd
  have hT : (rotHz d) * (rotHx d)ᵀ = 0 := by
    rw [← Matrix.transpose_eq_zero]
    simpa [Matrix.transpose_mul] using hcompat
  rcases hx with ⟨a, rfl⟩
  rw [LinearMap.mem_ker]
  -- Matrix.mulVecLin is matrix-vector multiplication
  change (rotHz d) *ᵥ ((rotHx d)ᵀ *ᵥ a) = 0
  rw [Matrix.mulVec_mulVec, hT]
  simp

/-- Source contract for `QecReproduction.finrank_rotData_fun` with the stated hypotheses. -/
lemma finrank_rotData_fun {d : Nat} [_neZerod : NeZero d] :
    Module.finrank (ZMod 2) (RotData d → ZMod 2) = d * d := by
  rw [Module.finrank_pi]
  simp [RotData, Fintype.card_prod]

/-- Source contract for `QecReproduction.finrank_ker_rotHz` with the stated hypotheses. -/
lemma finrank_ker_rotHz {d : Nat} [NeZero d] (hd : d % 2 = 1) :
    Module.finrank (ZMod 2)
      (LinearMap.ker (Matrix.mulVecLin (rotHz d))) = (d * d + 1) / 2 := by
  have h := LinearMap.finrank_range_add_finrank_ker
    (Matrix.mulVecLin (rotHz d))
  have hrank : Module.finrank (ZMod 2)
      (LinearMap.range (Matrix.mulVecLin (rotHz d))) = (d * d - 1) / 2 := by
    rw [← Matrix.rank]
    exact rank_rotHz_eq_half hd
  rw [hrank, finrank_rotData_fun] at h
  have hsq : (d * d) % 2 = 1 := by
    rw [Nat.mul_mod, hd, Nat.mul_one]
  have hdiv := Nat.div_add_mod (d * d) 2
  omega

/-- Source contract for `QecReproduction.finrank_range_rotHx` with the stated hypotheses. -/
lemma finrank_range_rotHx {d : Nat} [NeZero d] (hd : d % 2 = 1) :
    Module.finrank (ZMod 2)
      (LinearMap.range (Matrix.mulVecLin (rotHx d)ᵀ)) = (d * d - 1) / 2 := by
  change (rotHx d)ᵀ.rank = (d * d - 1) / 2
  rw [Matrix.rank_transpose]
  exact rank_rotHx_eq_half hd

noncomputable def rotHzKer (d : Nat) [NeZero d] :
    Submodule (ZMod 2) (RotData d → ZMod 2) :=
  LinearMap.ker (Matrix.mulVecLin (rotHz d))

noncomputable def colOnHz (d : Nat) [NeZero d] :
    (rotHzKer d) →ₗ[ZMod 2] ZMod 2 :=
  (colParityLin d).comp (Submodule.subtype (rotHzKer d))

noncomputable def rowspaceInHz (d : Nat) [NeZero d] :
    Submodule (ZMod 2) (rotHzKer d) :=
  Submodule.comap (Submodule.subtype (rotHzKer d))
    (LinearMap.range (Matrix.mulVecLin (rotHx d)ᵀ))

/-- Source contract for `QecReproduction.colOnHz_ne_zero` with the stated hypotheses. -/
lemma colOnHz_ne_zero {d : Nat} [NeZero d] : colOnHz d ≠ 0 := by
  intro h
  let y : rotHzKer d := ⟨rotTopRowVec d, rotTopRowVec_mem_ker⟩
  have hy := congrArg (fun f : (rotHzKer d) →ₗ[ZMod 2] ZMod 2 => f y) h
  have htop : colOnHz d y = 1 := by
    change colParityVec (rotTopRowVec d) 0 = 1
    exact colParityVec_top 0
  have hy' : (colOnHz d) y = 0 := by simpa using hy
  rw [htop] at hy'
  exact one_ne_zero hy'

/-- Source contract for `QecReproduction.finrank_ker_colOnHz` with the stated hypotheses. -/
lemma finrank_ker_colOnHz {d : Nat} [NeZero d] (hd : d % 2 = 1) :
    Module.finrank (ZMod 2) (LinearMap.ker (colOnHz d)) = (d * d - 1) / 2 := by
  have hdim := Module.Dual.finrank_ker_add_one_of_ne_zero
    (V₁ := rotHzKer d) (colOnHz_ne_zero (d := d))
  have hker : Module.finrank (ZMod 2) (rotHzKer d) = (d * d + 1) / 2 := by
    simpa [rotHzKer] using finrank_ker_rotHz hd
  rw [hker] at hdim
  omega

/-- Source contract for `QecReproduction.finrank_rowspaceInHz` with the stated hypotheses. -/
lemma finrank_rowspaceInHz {d : Nat} [NeZero d] (hd : d % 2 = 1) :
    Module.finrank (ZMod 2) (rowspaceInHz d) = (d * d - 1) / 2 := by
  have hodd : Odd d := Nat.odd_iff.mpr hd
  have hle : LinearMap.range (Matrix.mulVecLin (rotHx d)ᵀ) ≤ rotHzKer d := by
    intro x hx
    exact rowspace_mem_ker_rotHz hodd hx
  have h := (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
  rw [finrank_range_rotHx hd] at h
  simpa [rowspaceInHz] using h

/-- Source contract for `QecReproduction.rowspaceInHz_le_ker_colOnHz` with the stated hypotheses. -/
lemma rowspaceInHz_le_ker_colOnHz {d : Nat} [NeZero d] :
    rowspaceInHz d ≤ LinearMap.ker (colOnHz d) := by
  intro x hx
  rw [LinearMap.mem_ker]
  change colParityVec x.val 0 = 0
  exact colParityVec_eq_zero_of_mem_rowspace
    (x := x.val) (by simpa [rowspaceInHz] using hx) 0

/-- Source contract for `QecReproduction.rowspaceInHz_eq_ker_colOnHz` with the stated hypotheses. -/
lemma rowspaceInHz_eq_ker_colOnHz {d : Nat} [NeZero d] (hd : d % 2 = 1) :
    rowspaceInHz d = LinearMap.ker (colOnHz d) := by
  apply Submodule.eq_of_le_of_finrank_eq (rowspaceInHz_le_ker_colOnHz (d := d))
  rw [finrank_rowspaceInHz hd, finrank_ker_colOnHz hd]

/-- Source contract for `QecReproduction.colParityVec_zero_eq_zero_iff_mem_rowspace` with the stated hypotheses. -/
lemma colParityVec_zero_eq_zero_iff_mem_rowspace {d : Nat} [NeZero d]
    (hd : d % 2 = 1) {x : RotData d → ZMod 2} (hx : x ∈ rotHzKer d) :
    colParityVec x 0 = 0 ↔ x ∈ LinearMap.range (Matrix.mulVecLin (rotHx d)ᵀ) := by
  let y : rotHzKer d := ⟨x, hx⟩
  have hrow := rowspaceInHz_eq_ker_colOnHz hd
  constructor
  · intro h0
    have hyker : y ∈ LinearMap.ker (colOnHz d) := by
      rw [LinearMap.mem_ker]
      change colParityVec x 0 = 0
      exact h0
    rw [← hrow] at hyker
    simpa [rowspaceInHz, y] using hyker
  · intro hxrow
    have hyrow : y ∈ rowspaceInHz d := by
      simpa [rowspaceInHz, y] using hxrow
    rw [hrow] at hyrow
    have hy := LinearMap.mem_ker.mp hyrow
    change colParityVec x 0 = 0 at hy
    exact hy

/-- Source contract for `QecReproduction.pureX_support_card_ge` with the stated hypotheses. -/
theorem pureX_support_card_ge {d : Nat} [NeZero d] (hd : d % 2 = 1)
    {x : RotData d → ZMod 2} (hxker : x ∈ rotHzKer d)
    (hxnot : x ∉ LinearMap.range (Matrix.mulVecLin (rotHx d)ᵀ)) :
    d ≤ (rotSupport x).card := by
  have h0ne : colParityVec x 0 ≠ 0 := by
    intro h0
    exact hxnot ((colParityVec_zero_eq_zero_iff_mem_rowspace hd hxker).mp h0)
  have hcol : ∀ j : Fin d, rotatedSurfaceGeneral_colParity (rotSupport x) j = 1 := by
    intro j
    have hconst := colParityVec_eq_const_of_mem_ker hd
      (by simpa [rotHzKer] using hxker) j
    have h0one : colParityVec x 0 = 1 := by
      rcases zmod2_eq_zero_or_one (colParityVec x 0) with h | h
      · exact False.elim (h0ne h)
      · exact h
    have hj : colParityVec x j = 1 := by simpa [h0one] using hconst
    exact (colParityVec_eq_support x j).symm.trans hj
  apply card_ge_of_column_odd (rotSupport x)
  intro j
  exact (colParity_eq_one_iff_odd (rotSupport x) j).mp (hcol j)

/-- Source contract for `QecReproduction.pureX_distance_eq` with the stated hypotheses. -/
theorem pureX_distance_eq {d : Nat} [NeZero d] (hd : d % 2 = 1) :
    (∃ x : RotData d → ZMod 2,
      x ∈ rotHzKer d ∧
      x ∉ LinearMap.range (Matrix.mulVecLin (rotHx d)ᵀ) ∧
      (rotSupport x).card = d) ∧
    (∀ x : RotData d → ZMod 2,
      x ∈ rotHzKer d →
      x ∉ LinearMap.range (Matrix.mulVecLin (rotHx d)ᵀ) →
      d ≤ (rotSupport x).card) := by
  constructor
  · refine ⟨rotTopRowVec d, ?_, rotTopRowVec_not_mem_rowspace, rotTopRowVec_support_card⟩
    simpa [rotHzKer] using rotTopRowVec_mem_ker
  · intro x hx hxnot
    exact pureX_support_card_ge hd hx hxnot

/-- Row parity (as an element of `ZMod 2`) of the intersection with data row `i`. -/
noncomputable def rotatedSurfaceGeneral_rowParity {d : Nat} (S : Finset (RotData d)) (i : Fin d) : ZMod 2 :=
  ((S.filter (fun q => q.1 = i)).card : ZMod 2)

/-- Row parity of a vector on the data grid. -/
noncomputable def rowParityVec {d : Nat} (x : RotData d → ZMod 2) (i : Fin d) : ZMod 2 :=
  ∑ j : Fin d, x (i, j)

/-- Source contract for `QecReproduction.rowParity_eq_one_iff_odd` with the stated hypotheses. -/
lemma rowParity_eq_one_iff_odd {d : Nat} (S : Finset (RotData d)) (i : Fin d) :
    rotatedSurfaceGeneral_rowParity S i = 1 ↔ (S.filter (fun q => q.1 = i)).card % 2 = 1 := by
  rw [rotatedSurfaceGeneral_rowParity, ZMod.natCast_eq_one_iff_odd, Nat.odd_iff]

/-- Source contract for `QecReproduction.rowParityVec_eq_support` with the stated hypotheses. -/
lemma rowParityVec_eq_support {d : Nat} (x : RotData d → ZMod 2) (i : Fin d) :
    rowParityVec x i = rotatedSurfaceGeneral_rowParity (rotSupport x) i := by
  unfold rowParityVec rotatedSurfaceGeneral_rowParity rotSupport
  have hcard : ((Finset.univ : Finset (Fin d)).filter
      (fun j => x (i, j) = 1)).card =
      (((Finset.univ : Finset (RotData d)).filter
        (fun q => x q = 1)).filter (fun q => q.1 = i)).card := by
    refine Finset.card_bij (fun j _ => (i, j)) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp [hj]
    · intro a ha b hb h
      exact congrArg Prod.snd h
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      rcases q with ⟨a, b⟩
      simp only at hq
      refine ⟨b, ?_, ?_⟩
      · simpa [hq.2] using hq.1
      · apply Prod.ext
        · exact hq.2.symm
        · rfl
  rw [← hcard]
  rw [← Finset.sum_boole (p := fun j : Fin d => x (i, j) = 1) Finset.univ]
  apply Finset.sum_congr rfl
  intro j hj
  rcases zmod2_eq_zero_or_one (x (i, j)) with h | h <;> simp [h]

/-- Source contract for `QecReproduction.rowParity_rotZSupport` with the stated hypotheses. -/
lemma rowParity_rotZSupport {d : Nat} [NeZero d] (c : RotCheck d) (i : Fin d) :
    rotatedSurfaceGeneral_rowParity (rotZSupport c) i = 0 := by
  unfold rotatedSurfaceGeneral_rowParity
  rw [rotZSupport_eq_box, Finset.filter_product_left (fun x : Fin d => x = i), Finset.card_product]
  rw [ZMod.natCast_eq_zero_iff_even]
  exact Even.mul_left (rotZBox_snd_even c) _

/-- Source contract for `QecReproduction.rowParityVec_zero` with the stated hypotheses. -/
lemma rowParityVec_zero {d : Nat} (i : Fin d) :
    rowParityVec (0 : RotData d → ZMod 2) i = 0 := by
  simp [rowParityVec]

/-- Source contract for `QecReproduction.rowParityVec_add` with the stated hypotheses. -/
lemma rowParityVec_add {d : Nat} (x y : RotData d → ZMod 2) (i : Fin d) :
    rowParityVec (x + y) i = rowParityVec x i + rowParityVec y i := by
  simp [rowParityVec, Finset.sum_add_distrib]

/-- Source contract for `QecReproduction.rowParityVec_smul` with the stated hypotheses. -/
lemma rowParityVec_smul {d : Nat} (a : ZMod 2)
    (x : RotData d → ZMod 2) (i : Fin d) :
    rowParityVec (a • x) i = a * rowParityVec x i := by
  simp [rowParityVec, Finset.mul_sum]

/-- Source contract for `QecReproduction.rowParityVec_row_rotZ` with the stated hypotheses. -/
lemma rowParityVec_row_rotZ {d : Nat} [NeZero d] (c : RotCheck d) (i : Fin d) :
    rowParityVec (fun q => rotHz d c q) i = 0 := by
  rw [rowParityVec_eq_support]
  have hsupp : rotSupport (fun q => rotHz d c q) = rotZSupport c := by
    ext q
    simp [rotSupport, rotHz]
  rw [hsupp, rowParity_rotZSupport]

noncomputable def rowParityLin (d : Nat) [NeZero d] :
    (RotData d → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun x := rowParityVec x 0
  map_add' := by
    intro x y
    exact rowParityVec_add x y 0
  map_smul' := by
    intro a x
    simpa using rowParityVec_smul a x 0

/-- Source contract for `QecReproduction.rowParityVec_eq_zero_of_mem_rowspace` with the stated hypotheses. -/
lemma rowParityVec_eq_zero_of_mem_rowspace {d : Nat} [NeZero d]
    {x : RotData d → ZMod 2}
    (hx : x ∈ LinearMap.range (Matrix.mulVecLin (rotHz d)ᵀ)) (i : Fin d) :
    rowParityVec x i = 0 := by
  rcases hx with ⟨a, rfl⟩
  unfold rowParityVec
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, Matrix.transpose_apply, dotProduct]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro c hc
  have hmul : (∑ j : Fin d, rotHz d c (i, j)) * a c =
      ∑ j : Fin d, rotHz d c (i, j) * a c := by
    simpa using Finset.sum_mul (Finset.univ : Finset (Fin d))
      (fun j => rotHz d c (i, j)) (a c)
  have hrow : (∑ j : Fin d, rotHz d c (i, j)) = 0 := by
    simpa [rowParityVec] using rowParityVec_row_rotZ c i
  rw [← hmul, hrow, zero_mul]

/-- The vertical X-check sweep between rows `i` and `i+1`: all X faces
whose 2x2 support uses rows `i,i+1`, plus the X boundary pair on that row pair. -/
noncomputable def rotRowSweepChecks (d : Nat) [_neZerod : NeZero d]
    (i : Fin (d - 1)) : Finset (RotCheck d) :=
  (Finset.univ.filter (fun j : Fin (d - 1) =>
    (i.val + j.val) % 2 = 0)).image (fun j => Sum.inl (i, j)) ∪
    {Sum.inr i}

/-- Source contract for `QecReproduction.mem_rotRowSweepChecks` with the stated hypotheses. -/
lemma mem_rotRowSweepChecks {d : Nat} [NeZero d] (i : Fin (d - 1))
    (c : RotCheck d) :
    c ∈ rotRowSweepChecks d i ↔
      (∃ j : Fin (d - 1), c = Sum.inl (i, j) ∧
        (i.val + j.val) % 2 = 0) ∨ c = Sum.inr i := by
  unfold rotRowSweepChecks
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, Finset.mem_singleton, true_and]
  constructor
  · rintro (⟨j, hj, rfl⟩ | rfl)
    · exact Or.inl ⟨j, rfl, hj⟩
    · exact Or.inr rfl
  · rintro (⟨j, rfl, hj⟩ | rfl)
    · exact Or.inl ⟨j, hj, rfl⟩
    · exact Or.inr rfl

/-- Source contract for `QecReproduction.mem_rotXSupport_inl` with the stated hypotheses. -/
lemma mem_rotXSupport_inl {d : Nat} [NeZero d]
    (i j : Fin (d - 1)) (q : RotData d) :
    q ∈ rotXSupport (Sum.inl (i, j)) ↔
      rotParity (i, j) = 0 ∧ q.1 ∈ rotPair i ∧ q.2 ∈ rotPair j := by
  rw [rotXSupport_eq_box]
  by_cases h : rotParity (i, j) = 0 <;>
    simp [rotXBox, h, Finset.mem_product]

/-- Source contract for `QecReproduction.mem_rotXSupport_inr` with the stated hypotheses. -/
lemma mem_rotXSupport_inr {d : Nat} [NeZero d]
    (i : Fin (d - 1)) (q : RotData d) :
    q ∈ rotXSupport (Sum.inr i) ↔
      q.1 ∈ rotPair i ∧
        (if i.val % 2 = 0 then q.2 = rotLast d else q.2 = (0 : Fin d)) := by
  rw [rotXSupport_eq_box]
  rw [Finset.mem_product]
  by_cases h : i.val % 2 = 0 <;> simp [rotXBox, h]

/-- Source contract for `QecReproduction.rotXSupport_face_card` with the stated hypotheses. -/
lemma rotXSupport_face_card {d : Nat} [NeZero d] (i j : Fin (d - 1))
    (h : rotParity (i, j) = 0) :
    (rotXSupport (Sum.inl (i, j))).card = 4 := by
  rw [rotXSupport, ite_eq_left h, rotFaceSupport_card]

/-- Source contract for `QecReproduction.rotXSupport_boundary_card` with the stated hypotheses. -/
lemma rotXSupport_boundary_card {d : Nat} [NeZero d] (i : Fin (d - 1)) :
    (rotXSupport (Sum.inr i)).card = 2 := by
  rw [rotXSupport_eq_box]
  rw [Finset.card_product]
  by_cases h : i.val % 2 = 0 <;> simp [rotXBox, h, pair_card]

/-- Source contract for `QecReproduction.rotRowSweep_face_count` with the stated hypotheses. -/
lemma rotRowSweep_face_count {d : Nat} [NeZero d] (hd : d % 2 = 1)
    (i : Fin (d - 1)) :
    ((Finset.univ : Finset (Fin (d - 1))).filter
      (fun j => (i.val + j.val) % 2 = 0)).card = (d - 1) / 2 := by
  by_cases hi : i.val % 2 = 0
  · rw [show ((Finset.univ : Finset (Fin (d - 1))).filter
        (fun j => (i.val + j.val) % 2 = 0)) =
        ((Finset.univ : Finset (Fin (d - 1))).filter
          (fun j => j.val % 2 = 0)) from by
      apply Finset.filter_congr
      intro j hj
      omega]
    rw [card_fin_pred_even hd]
  · rw [show ((Finset.univ : Finset (Fin (d - 1))).filter
        (fun j => (i.val + j.val) % 2 = 0)) =
        ((Finset.univ : Finset (Fin (d - 1))).filter
          (fun j => j.val % 2 = 1)) from by
      apply Finset.filter_congr
      intro j hj
      omega]
    rw [card_fin_pred_odd hd]

/-- Source contract for `QecReproduction.rotRowSweep_support_subset` with the stated hypotheses. -/
lemma rotRowSweep_support_subset {d : Nat} [NeZero d]
    (i : Fin (d - 1)) {c : RotCheck d} (hc : c ∈ rotRowSweepChecks d i) :
    rotXSupport c ⊆ rotRow d (rotCast i) ∪ rotRow d (rotSucc i) := by
  intro q hq
  rw [mem_rotRowSweepChecks] at hc
  rcases hc with ⟨j, rfl, hj⟩ | rfl
  · have hq' := (mem_rotXSupport_inl i j q).mp hq
    rcases mem_rotPair_cols hq'.2.1 with h | h <;> simp [rotRow, h]
  · have hq' := (mem_rotXSupport_inr i q).mp hq
    rcases mem_rotPair_cols hq'.1 with h | h <;> simp [rotRow, h]

/-- Source contract for `QecReproduction.rotRowSweep_face_disjoint` with the stated hypotheses. -/
lemma rotRowSweep_face_disjoint {d : Nat} [NeZero d]
    (i : Fin (d - 1)) {j k : Fin (d - 1)} (hjk : j ≠ k) :
    Disjoint (rotXSupport (Sum.inl (i, j)))
      (rotXSupport (Sum.inl (i, k))) := by
  rw [Finset.disjoint_left]
  intro q hqj hqk
  have hpj := (mem_rotXSupport_inl i j q).mp hqj
  have hpk := (mem_rotXSupport_inl i k q).mp hqk
  have hjpar : (i.val + j.val) % 2 = 0 := by
    simpa [rotParity] using hpj.1
  have hkpar : (i.val + k.val) % 2 = 0 := by
    simpa [rotParity] using hpk.1
  have hjcol := mem_rotPair_iff.mp hpj.2.2
  have hkcol := mem_rotPair_iff.mp hpk.2.2
  apply hjk
  ext
  rcases hjcol with h | h <;> rcases hkcol with hk | hk <;> omega

/-- Source contract for `QecReproduction.rotRowSweep_boundary_face_disjoint` with the stated hypotheses. -/
lemma rotRowSweep_boundary_face_disjoint {d : Nat} [NeZero d]
    (hd : d % 2 = 1) (i : Fin (d - 1)) (j : Fin (d - 1))
    (hpar : (i.val + j.val) % 2 = 0) :
    Disjoint (rotXSupport (Sum.inr i)) (rotXSupport (Sum.inl (i, j))) := by
  rw [Finset.disjoint_left]
  intro q hb hf
  have hpb := (mem_rotXSupport_inr i q).mp hb
  have hpf := (mem_rotXSupport_inl i j q).mp hf
  have hqcol := mem_rotPair_iff.mp hpf.2.2
  by_cases hi : i.val % 2 = 0
  · have hlast : q.2 = rotLast d := by simpa [hi] using hpb.2
    have hlastv : q.2.val = d - 1 := by simpa [rotLast] using congrArg Fin.val hlast
    rcases hqcol with h | h <;> omega
  · have hzero : q.2 = (0 : Fin d) := by simpa [hi] using hpb.2
    have hzerov : q.2.val = 0 := congrArg Fin.val hzero
    rcases hqcol with h | h <;> omega

/-- Source contract for `QecReproduction.rotRowSweep_pairwiseDisjoint` with the stated hypotheses. -/
lemma rotRowSweep_pairwiseDisjoint {d : Nat} [NeZero d] (hd : d % 2 = 1)
    (i : Fin (d - 1)) :
    ((rotRowSweepChecks d i : Finset (RotCheck d)) : Set (RotCheck d)).PairwiseDisjoint
      (rotXSupport (d := d)) := by
  intro c hc c' hc' hne
  have hc_mem : c ∈ rotRowSweepChecks d i := by simpa using hc
  have hc'_mem : c' ∈ rotRowSweepChecks d i := by simpa using hc'
  rw [mem_rotRowSweepChecks] at hc_mem hc'_mem
  rcases hc_mem with ⟨j, rfl, hj⟩ | rfl
  · rcases hc'_mem with ⟨k, rfl, hk⟩ | rfl
    · by_cases hjk : j = k
      · subst k
        exact (hne rfl).elim
      · exact rotRowSweep_face_disjoint i hjk
    · exact (rotRowSweep_boundary_face_disjoint hd i j hj).symm
  · rcases hc'_mem with ⟨k, rfl, hk⟩ | rfl
    · exact rotRowSweep_boundary_face_disjoint hd i k hk
    · exact (hne rfl).elim

/-- Source contract for `QecReproduction.rotRowSweep_support_card_sum` with the stated hypotheses. -/
lemma rotRowSweep_support_card_sum {d : Nat} [NeZero d] (hd : d % 2 = 1)
    (i : Fin (d - 1)) :
    (∑ c ∈ rotRowSweepChecks d i, (rotXSupport c).card) = 2 * d := by
  let s : Finset (Fin (d - 1)) :=
    Finset.univ.filter (fun j => (i.val + j.val) % 2 = 0)
  have hdisj : Disjoint (s.image (fun j => (Sum.inl (i, j) : RotCheck d)))
      ({Sum.inr i} : Finset (RotCheck d)) := by
    rw [Finset.disjoint_left]
    intro c hc hc'
    rcases Finset.mem_image.mp hc with ⟨j, hj, rfl⟩
    simp at hc'
  have hinj : Set.InjOn (fun j : Fin (d - 1) => (Sum.inl (i, j) : RotCheck d)) (↑s) := by
    intro a ha b hb h
    exact (Prod.mk.inj (Sum.inl.inj h)).2
  rw [rotRowSweepChecks, Finset.sum_union hdisj]
  rw [Finset.sum_image hinj]
  have hface : (∑ j ∈ s, (rotXSupport (Sum.inl (i, j))).card) = 4 * s.card := by
    calc
      (∑ j ∈ s, (rotXSupport (Sum.inl (i, j))).card)
          = ∑ _j ∈ s, (4 : Nat) := by
            apply Finset.sum_congr rfl
            intro j hj
            exact rotXSupport_face_card i j (by simpa [s, rotParity] using hj)
      _ = s.card * 4 := by
            rw [Finset.sum_const, smul_eq_mul]
      _ = 4 * s.card := by ring
  rw [hface, Finset.sum_singleton, rotXSupport_boundary_card,
    show s.card = (d - 1) / 2 by simpa [s] using rotRowSweep_face_count hd i]
  omega

/-- Source contract for `QecReproduction.rotRowSweep_biUnion_card` with the stated hypotheses. -/
lemma rotRowSweep_biUnion_card {d : Nat} [NeZero d] (hd : d % 2 = 1)
    (i : Fin (d - 1)) :
    ((rotRowSweepChecks d i).biUnion (rotXSupport (d := d))).card = 2 * d := by
  rw [Finset.card_biUnion (rotRowSweep_pairwiseDisjoint hd i)]
  exact rotRowSweep_support_card_sum hd i

/-- Source contract for `QecReproduction.rotRow_disjoint` with the stated hypotheses. -/
lemma rotRow_disjoint {d : Nat} {i k : Fin d} (hik : i ≠ k) :
    Disjoint (rotRow d i) (rotRow d k) := by
  rw [Finset.disjoint_left]
  intro q hi hk
  have hi' : q.1 = i := by simpa [rotRow] using hi
  have hk' : q.1 = k := by simpa [rotRow] using hk
  exact hik (hi'.symm.trans hk')

/-- Source contract for `QecReproduction.rotRow_pair_card` with the stated hypotheses. -/
lemma rotRow_pair_card {d : Nat} [NeZero d] (i : Fin (d - 1)) :
    (rotRow d (rotCast i) ∪ rotRow d (rotSucc i)).card = 2 * d := by
  rw [Finset.card_union_of_disjoint (rotRow_disjoint (rotCast_ne_succ i))]
  rw [rotRow_card, rotRow_card]
  omega

/-- Source contract for `QecReproduction.rotRowSweep_biUnion_eq` with the stated hypotheses. -/
lemma rotRowSweep_biUnion_eq {d : Nat} [NeZero d] (hd : d % 2 = 1)
    (i : Fin (d - 1)) :
    (rotRowSweepChecks d i).biUnion (rotXSupport (d := d)) =
      rotRow d (rotCast i) ∪ rotRow d (rotSucc i) := by
  apply Finset.eq_of_subset_of_card_le
  · intro q hq
    rcases Finset.mem_biUnion.mp hq with ⟨c, hc, hqsup⟩
    exact rotRowSweep_support_subset i hc hqsup
  · rw [rotRowSweep_biUnion_card hd i, rotRow_pair_card i]

/-- Source contract for `QecReproduction.rotHx_mulVec_apply` with the stated hypotheses. -/
lemma rotHx_mulVec_apply {d : Nat} [NeZero d]
    (x : RotData d → ZMod 2) (c : RotCheck d) :
    ((rotHx d) *ᵥ x) c = ∑ q ∈ rotXSupport c, x q := by
  rw [Matrix.mulVec, dotProduct]
  simp only [rotHx]
  have hsupp : rotXSupport c = Finset.univ.filter (fun q => q ∈ rotXSupport c) := by
    ext q
    simp
  rw [hsupp, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro q hq
  by_cases h : q ∈ rotXSupport c <;> simp [h]

/-- Source contract for `QecReproduction.sum_rotRow` with the stated hypotheses. -/
lemma sum_rotRow {d : Nat} (x : RotData d → ZMod 2) (i : Fin d) :
    (∑ q ∈ rotRow d i, x q) = rowParityVec x i := by
  have hrow : rotRow d i = (Finset.univ : Finset (Fin d)).image (fun j => (i, j)) := by
    ext q
    rcases q with ⟨a, b⟩
    simp [rotRow, eq_comm]
  rw [hrow, Finset.sum_image]
  · rfl
  · intro a ha b hb h
    exact congrArg Prod.snd h

/-- Source contract for `QecReproduction.rowParityVec_adjacent_of_ker` with the stated hypotheses. -/
lemma rowParityVec_adjacent_of_ker {d : Nat} [NeZero d] (hd : d % 2 = 1)
    {x : RotData d → ZMod 2} (hx : (rotHx d) *ᵥ x = 0) (i : Fin (d - 1)) :
    rowParityVec x (rotCast i) + rowParityVec x (rotSucc i) = 0 := by
  have hzero : ∀ c ∈ rotRowSweepChecks d i,
      (∑ q ∈ rotXSupport c, x q) = 0 := by
    intro c hc
    have hc' := congrFun hx c
    rwa [rotHx_mulVec_apply] at hc'
  have hsum0 : (∑ c ∈ rotRowSweepChecks d i,
      ∑ q ∈ rotXSupport c, x q) = 0 := by
    apply Finset.sum_eq_zero
    intro c hc
    exact hzero c hc
  have hbi := Finset.sum_biUnion (s := rotRowSweepChecks d i)
    (t := rotXSupport (d := d)) (f := x) (rotRowSweep_pairwiseDisjoint hd i)
  rw [hsum0] at hbi
  rw [rotRowSweep_biUnion_eq hd i] at hbi
  have hdisjrow : Disjoint (rotRow d (rotCast i)) (rotRow d (rotSucc i)) :=
    rotRow_disjoint (rotCast_ne_succ i)
  have htarget : (∑ q ∈ rotRow d (rotCast i) ∪ rotRow d (rotSucc i), x q) =
      rowParityVec x (rotCast i) + rowParityVec x (rotSucc i) := by
    rw [Finset.sum_union hdisjrow, sum_rotRow, sum_rotRow]
  rwa [htarget] at hbi

/-- Source contract for `QecReproduction.rowParityVec_adjacent_of_mem_ker` with the stated hypotheses. -/
lemma rowParityVec_adjacent_of_mem_ker {d : Nat} [NeZero d]
    (hd : d % 2 = 1) {x : RotData d → ZMod 2}
    (hx : x ∈ LinearMap.ker (Matrix.mulVecLin (rotHx d))) (i : Fin (d - 1)) :
    rowParityVec x (rotCast i) + rowParityVec x (rotSucc i) = 0 := by
  apply rowParityVec_adjacent_of_ker hd _ i
  simpa [Matrix.mulVecLin_apply] using LinearMap.mem_ker.mp hx

/-- Source contract for `QecReproduction.rowParityVec_eq_const_of_mem_ker` with the stated hypotheses. -/
lemma rowParityVec_eq_const_of_mem_ker {d : Nat} [NeZero d]
    (hd : d % 2 = 1) {x : RotData d → ZMod 2}
    (hx : x ∈ LinearMap.ker (Matrix.mulVecLin (rotHx d))) (i : Fin d) :
    rowParityVec x i = rowParityVec x 0 := by
  suffices h : ∀ n (hn : n < d), rowParityVec x ⟨n, hn⟩ = rowParityVec x 0 by
    exact h i.val i.isLt
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn
      by_cases h0 : n = 0
      · subst n
        simp
      · let k : Fin (d - 1) := ⟨n - 1, by omega⟩
        have hprev : rowParityVec x (⟨n - 1, by omega⟩ : Fin d) =
            rowParityVec x 0 := by
          exact ih (n - 1) (by omega) (by omega)
        have hadj := rowParityVec_adjacent_of_mem_ker hd hx k
        have heq : rowParityVec x (rotCast k) = rowParityVec x (rotSucc k) := by
          have h' := eq_neg_of_add_eq_zero_left hadj
          simpa using h'
        have hsucc : (⟨n, hn⟩ : Fin d) = rotSucc k := by
          ext
          simp [k, rotSucc]
          omega
        have hcast : (⟨n - 1, by omega⟩ : Fin d) = rotCast k := by
          ext
          simp [k, rotCast]
        rw [hsucc, ← heq, ← hcast]
        exact hprev

/-- Source contract for `QecReproduction.card_ge_of_row_odd` with the stated hypotheses. -/
theorem card_ge_of_row_odd {d : Nat} (S : Finset (Fin d × Fin d))
    (h : ∀ i : Fin d, (S.filter (fun q => q.1 = i)).card % 2 = 1) :
    d ≤ S.card := by
  classical
  have hcard : S.card = ∑ i : Fin d, (S.filter (fun q => q.1 = i)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (s := S)
      (t := (Finset.univ : Finset (Fin d)))
      (f := fun q : Fin d × Fin d => q.1)]
    simp
  have hpos : ∀ i : Fin d, 1 ≤ (S.filter (fun q => q.1 = i)).card := by
    intro i
    have := h i
    omega
  calc
    d = ∑ _i : Fin d, (1 : Nat) := by simp
    _ ≤ ∑ i : Fin d, (S.filter (fun q => q.1 = i)).card := by
      apply Finset.sum_le_sum
      intro i hi
      exact hpos i
    _ = S.card := hcard.symm

noncomputable def rotLeftColVec (d : Nat) [NeZero d] : RotData d → ZMod 2 :=
  fun q => if q.2 = (0 : Fin d) then 1 else 0

/-- Source contract for `QecReproduction.rotXSupport_left_inter_even` with the stated hypotheses. -/
lemma rotXSupport_left_inter_even {d : Nat} [NeZero d] (c : RotCheck d) :
    Even ((rotXSupport c).filter (fun q => q.2 = (0 : Fin d))).card := by
  rw [rotXSupport_eq_box, Finset.filter_product_right (fun x : Fin d => x = (0 : Fin d)), Finset.card_product]
  exact Even.mul_right (rotXBox_fst_even c) _

/-- Source contract for `QecReproduction.rotLeftColVec_mem_ker` with the stated hypotheses. -/
lemma rotLeftColVec_mem_ker {d : Nat} [NeZero d] :
    rotLeftColVec d ∈ LinearMap.ker (Matrix.mulVecLin (rotHx d)) := by
  rw [LinearMap.mem_ker]
  funext c
  change ((rotHx d) *ᵥ rotLeftColVec d) c = 0
  rw [rotHx_mulVec_apply]
  have hsum : (∑ q ∈ rotXSupport c, rotLeftColVec d q) =
      ((rotXSupport c).filter (fun q => q.2 = (0 : Fin d))).card := by
    rw [← Finset.sum_boole (p := fun q : RotData d => q.2 = (0 : Fin d))
      (rotXSupport c)]
    apply Finset.sum_congr rfl
    intro q hq
    simp [rotLeftColVec]
  rw [hsum, ZMod.natCast_eq_zero_iff_even]
  exact rotXSupport_left_inter_even c

/-- Source contract for `QecReproduction.rowParityVec_left` with the stated hypotheses. -/
lemma rowParityVec_left {d : Nat} [NeZero d] (i : Fin d) :
    rowParityVec (rotLeftColVec d) i = 1 := by
  unfold rowParityVec rotLeftColVec
  rw [Finset.sum_ite_eq' (Finset.univ : Finset (Fin d)) (0 : Fin d)
    (fun _ => (1 : ZMod 2))]
  simp

/-- Source contract for `QecReproduction.rotLeftColVec_support_card` with the stated hypotheses. -/
lemma rotLeftColVec_support_card {d : Nat} [NeZero d] :
    (rotSupport (rotLeftColVec d)).card = d := by
  have hsupp : rotSupport (rotLeftColVec d) = rotColumn d 0 := by
    ext q
    by_cases h : q.2 = (0 : Fin d) <;> simp [rotSupport, rotLeftColVec, rotColumn, h]
  rw [hsupp, rotColumn_card]

/-- Source contract for `QecReproduction.rotLeftColVec_not_mem_rowspace` with the stated hypotheses. -/
lemma rotLeftColVec_not_mem_rowspace {d : Nat} [NeZero d] :
    rotLeftColVec d ∉ LinearMap.range (Matrix.mulVecLin (rotHz d)ᵀ) := by
  intro hx
  have hzero := rowParityVec_eq_zero_of_mem_rowspace (x := rotLeftColVec d) hx 0
  have hone := rowParityVec_left (d := d) 0
  rw [hzero] at hone
  exact zero_ne_one hone

/-- Source contract for `QecReproduction.rowspaceZ_mem_ker_rotHx` with the stated hypotheses. -/
lemma rowspaceZ_mem_ker_rotHx {d : Nat} [NeZero d] (hodd : Odd d)
    {x : RotData d → ZMod 2}
    (hx : x ∈ LinearMap.range (Matrix.mulVecLin (rotHz d)ᵀ)) :
    x ∈ LinearMap.ker (Matrix.mulVecLin (rotHx d)) := by
  have hcompat : rotHx d * (rotHz d)ᵀ = 0 := rotatedCompat_of_odd hodd
  rcases hx with ⟨a, rfl⟩
  rw [LinearMap.mem_ker]
  change (rotHx d) *ᵥ ((rotHz d)ᵀ *ᵥ a) = 0
  rw [Matrix.mulVec_mulVec, hcompat]
  simp

/-- Source contract for `QecReproduction.finrank_ker_rotHx` with the stated hypotheses. -/
lemma finrank_ker_rotHx {d : Nat} [NeZero d] (hd : d % 2 = 1) :
    Module.finrank (ZMod 2)
      (LinearMap.ker (Matrix.mulVecLin (rotHx d))) = (d * d + 1) / 2 := by
  have h := LinearMap.finrank_range_add_finrank_ker
    (Matrix.mulVecLin (rotHx d))
  have hrank : Module.finrank (ZMod 2)
      (LinearMap.range (Matrix.mulVecLin (rotHx d))) = (d * d - 1) / 2 := by
    rw [← Matrix.rank]
    exact rank_rotHx_eq_half hd
  rw [hrank, finrank_rotData_fun] at h
  have hsq : (d * d) % 2 = 1 := by
    rw [Nat.mul_mod, hd, Nat.mul_one]
  have hdiv := Nat.div_add_mod (d * d) 2
  omega

/-- Source contract for `QecReproduction.finrank_range_rotHz` with the stated hypotheses. -/
lemma finrank_range_rotHz {d : Nat} [NeZero d] (hd : d % 2 = 1) :
    Module.finrank (ZMod 2)
      (LinearMap.range (Matrix.mulVecLin (rotHz d)ᵀ)) = (d * d - 1) / 2 := by
  change (rotHz d)ᵀ.rank = (d * d - 1) / 2
  rw [Matrix.rank_transpose]
  exact rank_rotHz_eq_half hd

noncomputable def rotHxKer (d : Nat) [NeZero d] :
    Submodule (ZMod 2) (RotData d → ZMod 2) :=
  LinearMap.ker (Matrix.mulVecLin (rotHx d))

noncomputable def rowOnHx (d : Nat) [NeZero d] :
    (rotHxKer d) →ₗ[ZMod 2] ZMod 2 :=
  (rowParityLin d).comp (Submodule.subtype (rotHxKer d))

noncomputable def rowspaceZInHx (d : Nat) [NeZero d] :
    Submodule (ZMod 2) (rotHxKer d) :=
  Submodule.comap (Submodule.subtype (rotHxKer d))
    (LinearMap.range (Matrix.mulVecLin (rotHz d)ᵀ))

/-- Source contract for `QecReproduction.rowOnHx_ne_zero` with the stated hypotheses. -/
lemma rowOnHx_ne_zero {d : Nat} [NeZero d] : rowOnHx d ≠ 0 := by
  intro h
  let y : rotHxKer d := ⟨rotLeftColVec d, rotLeftColVec_mem_ker⟩
  have hy := congrArg (fun f : (rotHxKer d) →ₗ[ZMod 2] ZMod 2 => f y) h
  have hone : rowOnHx d y = 1 := by
    change rowParityVec (rotLeftColVec d) 0 = 1
    exact rowParityVec_left 0
  have hy' : (rowOnHx d) y = 0 := by simpa using hy
  rw [hone] at hy'
  exact one_ne_zero hy'

/-- Source contract for `QecReproduction.finrank_ker_rowOnHx` with the stated hypotheses. -/
lemma finrank_ker_rowOnHx {d : Nat} [NeZero d] (hd : d % 2 = 1) :
    Module.finrank (ZMod 2) (LinearMap.ker (rowOnHx d)) = (d * d - 1) / 2 := by
  have hdim := Module.Dual.finrank_ker_add_one_of_ne_zero
    (V₁ := rotHxKer d) (rowOnHx_ne_zero (d := d))
  have hker : Module.finrank (ZMod 2) (rotHxKer d) = (d * d + 1) / 2 := by
    simpa [rotHxKer] using finrank_ker_rotHx hd
  rw [hker] at hdim
  omega

/-- Source contract for `QecReproduction.finrank_rowspaceZInHx` with the stated hypotheses. -/
lemma finrank_rowspaceZInHx {d : Nat} [NeZero d] (hd : d % 2 = 1) :
    Module.finrank (ZMod 2) (rowspaceZInHx d) = (d * d - 1) / 2 := by
  have hodd : Odd d := Nat.odd_iff.mpr hd
  have hle : LinearMap.range (Matrix.mulVecLin (rotHz d)ᵀ) ≤ rotHxKer d := by
    intro x hx
    exact rowspaceZ_mem_ker_rotHx hodd hx
  have h := (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
  rw [finrank_range_rotHz hd] at h
  simpa [rowspaceZInHx] using h

/-- Source contract for `QecReproduction.rowspaceZInHx_le_ker_rowOnHx` with the stated hypotheses. -/
lemma rowspaceZInHx_le_ker_rowOnHx {d : Nat} [NeZero d] :
    rowspaceZInHx d ≤ LinearMap.ker (rowOnHx d) := by
  intro x hx
  rw [LinearMap.mem_ker]
  change rowParityVec x.val 0 = 0
  exact rowParityVec_eq_zero_of_mem_rowspace
    (x := x.val) (by simpa [rowspaceZInHx] using hx) 0

/-- Source contract for `QecReproduction.rowspaceZInHx_eq_ker_rowOnHx` with the stated hypotheses. -/
lemma rowspaceZInHx_eq_ker_rowOnHx {d : Nat} [NeZero d] (hd : d % 2 = 1) :
    rowspaceZInHx d = LinearMap.ker (rowOnHx d) := by
  apply Submodule.eq_of_le_of_finrank_eq (rowspaceZInHx_le_ker_rowOnHx (d := d))
  rw [finrank_rowspaceZInHx hd, finrank_ker_rowOnHx hd]

/-- Source contract for `QecReproduction.rowParityVec_zero_eq_zero_iff_mem_rowspace` with the stated hypotheses. -/
lemma rowParityVec_zero_eq_zero_iff_mem_rowspace {d : Nat} [NeZero d]
    (hd : d % 2 = 1) {x : RotData d → ZMod 2} (hx : x ∈ rotHxKer d) :
    rowParityVec x 0 = 0 ↔ x ∈ LinearMap.range (Matrix.mulVecLin (rotHz d)ᵀ) := by
  let y : rotHxKer d := ⟨x, hx⟩
  have hrow := rowspaceZInHx_eq_ker_rowOnHx hd
  constructor
  · intro h0
    have hyker : y ∈ LinearMap.ker (rowOnHx d) := by
      rw [LinearMap.mem_ker]
      change rowParityVec x 0 = 0
      exact h0
    rw [← hrow] at hyker
    simpa [rowspaceZInHx, y] using hyker
  · intro hxrow
    have hyrow : y ∈ rowspaceZInHx d := by
      simpa [rowspaceZInHx, y] using hxrow
    rw [hrow] at hyrow
    have hy := LinearMap.mem_ker.mp hyrow
    change rowParityVec x 0 = 0 at hy
    exact hy

/-- Source contract for `QecReproduction.pureZ_support_card_ge` with the stated hypotheses. -/
theorem pureZ_support_card_ge {d : Nat} [NeZero d] (hd : d % 2 = 1)
    {z : RotData d → ZMod 2} (hzker : z ∈ rotHxKer d)
    (hznot : z ∉ LinearMap.range (Matrix.mulVecLin (rotHz d)ᵀ)) :
    d ≤ (rotSupport z).card := by
  have h0ne : rowParityVec z 0 ≠ 0 := by
    intro h0
    exact hznot ((rowParityVec_zero_eq_zero_iff_mem_rowspace hd hzker).mp h0)
  have hrow : ∀ i : Fin d, rotatedSurfaceGeneral_rowParity (rotSupport z) i = 1 := by
    intro i
    have hconst := rowParityVec_eq_const_of_mem_ker hd
      (by simpa [rotHxKer] using hzker) i
    have h0one : rowParityVec z 0 = 1 := by
      rcases zmod2_eq_zero_or_one (rowParityVec z 0) with h | h
      · exact False.elim (h0ne h)
      · exact h
    have hi : rowParityVec z i = 1 := by simpa [h0one] using hconst
    exact (rowParityVec_eq_support z i).symm.trans hi
  apply card_ge_of_row_odd (rotSupport z)
  intro i
  exact (rowParity_eq_one_iff_odd (rotSupport z) i).mp (hrow i)

/-- Source contract for `QecReproduction.pureZ_distance_eq` with the stated hypotheses. -/
theorem pureZ_distance_eq {d : Nat} [NeZero d] (hd : d % 2 = 1) :
    (∃ z : RotData d → ZMod 2,
      z ∈ rotHxKer d ∧
      z ∉ LinearMap.range (Matrix.mulVecLin (rotHz d)ᵀ) ∧
      (rotSupport z).card = d) ∧
    (∀ z : RotData d → ZMod 2,
      z ∈ rotHxKer d →
      z ∉ LinearMap.range (Matrix.mulVecLin (rotHz d)ᵀ) →
      d ≤ (rotSupport z).card) := by
  constructor
  · refine ⟨rotLeftColVec d, ?_, rotLeftColVec_not_mem_rowspace, rotLeftColVec_support_card⟩
    simpa [rotHxKer] using rotLeftColVec_mem_ker
  · intro z hz hznot
    exact pureZ_support_card_ge hd hz hznot

noncomputable def rotatedCssData (d : Nat) [NeZero d] (hodd : Odd d) :
    Qatlib.Concepts.CodingDecoding.CssTesters.CssCode.CssData (RotData d) (RotCheck d) (RotCheck d) where
  hX := rotHx d
  hZ := rotHz d
  hcompat := rotatedCompat_of_odd hodd

/-- Source contract for `QecReproduction.bitWeight_eq_rotSupport_card` with the stated hypotheses. -/
lemma bitWeight_eq_rotSupport_card {d : Nat} (x : RotData d → ZMod 2) :
    Qatlib.Concepts.CodingDecoding.CssTesters.bitWeight x = (rotSupport x).card := by
  unfold Qatlib.Concepts.CodingDecoding.CssTesters.bitWeight rotSupport
  congr 1
  apply Finset.filter_congr
  intro q hq
  rcases zmod2_eq_zero_or_one (x q) with h | h <;> simp [h]

/-- Source contract for `QecReproduction.rotatedCssData_numQubits` with the stated hypotheses. -/
lemma rotatedCssData_numQubits {d : Nat} [NeZero d] (hodd : Odd d) :
    (rotatedCssData d hodd).numQubits = d * d := by
  unfold Qatlib.Concepts.CodingDecoding.CssTesters.CssCode.CssData.numQubits
  simp [RotData, Fintype.card_prod]

/-- Source contract for `QecReproduction.rotatedCssData_encodedQubits` with the stated hypotheses. -/
lemma rotatedCssData_encodedQubits {d : Nat} [NeZero d] (hd : d % 2 = 1) :
    (rotatedCssData d (Nat.odd_iff.mpr hd)).encodedQubits = 1 := by
  unfold Qatlib.Concepts.CodingDecoding.CssTesters.CssCode.CssData.encodedQubits
  change Fintype.card (RotData d) - (rotHx d).rank - (rotHz d).rank = 1
  rw [show Fintype.card (RotData d) = d * d by simp [RotData, Fintype.card_prod]]
  rw [rank_rotHx_eq_half hd, rank_rotHz_eq_half hd]
  have hsq : (d * d) % 2 = 1 := by
    rw [Nat.mul_mod, hd, Nat.mul_one]
  have hdiv := Nat.div_add_mod (d * d) 2
  omega

/-- Source contract for `QecReproduction.rotated_cssZ_sInf_eq` with the stated hypotheses. -/
lemma rotated_cssZ_sInf_eq {d : Nat} [NeZero d] (hd : d % 2 = 1) :
    sInf {w : ℕ∞ | ∃ z : RotData d → ZMod 2,
      rotHx d *ᵥ z = 0 ∧
      z ∉ LinearMap.range (Matrix.mulVecLin (rotHz d)ᵀ) ∧
      (Qatlib.Concepts.CodingDecoding.CssTesters.bitWeight z : ℕ∞) = w} = (d : ℕ∞) := by
  apply le_antisymm
  · apply sInf_le
    rcases (pureZ_distance_eq hd).1 with ⟨z, hzker, hznot, hweight⟩
    refine ⟨z, ?_, hznot, ?_⟩
    · simpa [rotHxKer, Matrix.mulVecLin_apply] using hzker
    · rw [bitWeight_eq_rotSupport_card, hweight]
  · apply le_sInf
    rintro w ⟨z, hzker, hznot, hw⟩
    rw [← hw, bitWeight_eq_rotSupport_card]
    have hzker' : z ∈ rotHxKer d := by
      simpa [rotHxKer, Matrix.mulVecLin_apply] using hzker
    exact_mod_cast (pureZ_support_card_ge hd hzker' hznot)

/-- Source contract for `QecReproduction.rotated_cssX_sInf_eq` with the stated hypotheses. -/
lemma rotated_cssX_sInf_eq {d : Nat} [NeZero d] (hd : d % 2 = 1) :
    sInf {w : ℕ∞ | ∃ x : RotData d → ZMod 2,
      rotHz d *ᵥ x = 0 ∧
      x ∉ LinearMap.range (Matrix.mulVecLin (rotHx d)ᵀ) ∧
      (Qatlib.Concepts.CodingDecoding.CssTesters.bitWeight x : ℕ∞) = w} = (d : ℕ∞) := by
  apply le_antisymm
  · apply sInf_le
    rcases (pureX_distance_eq hd).1 with ⟨x, hxker, hxnot, hweight⟩
    refine ⟨x, ?_, hxnot, ?_⟩
    · simpa [rotHzKer, Matrix.mulVecLin_apply] using hxker
    · rw [bitWeight_eq_rotSupport_card, hweight]
  · apply le_sInf
    rintro w ⟨x, hxker, hxnot, hw⟩
    rw [← hw, bitWeight_eq_rotSupport_card]
    have hxker' : x ∈ rotHzKer d := by
      simpa [rotHzKer, Matrix.mulVecLin_apply] using hxker
    exact_mod_cast (pureX_support_card_ge hd hxker' hxnot)

/-- Source contract for `QecReproduction.rotatedCssData_cssDistance_eq` with the stated hypotheses. -/
theorem rotatedCssData_cssDistance_eq {d : Nat} [NeZero d] (hd : d % 2 = 1) :
    Qatlib.Concepts.CodingDecoding.CssTesters.CssCode.cssDistance (rotatedCssData d (Nat.odd_iff.mpr hd)) =
      (d : ℕ∞) := by
  rw [Qatlib.Concepts.CodingDecoding.CssTesters.CssCode.cssDistance]
  simp only [rotatedCssData]
  rw [rotated_cssZ_sInf_eq hd, rotated_cssX_sInf_eq hd, min_self]

/-- Source contract for `QecReproduction.rotated_surface_parameters` with the stated hypotheses. -/
theorem rotated_surface_parameters {d : Nat} [NeZero d] (hd : d % 2 = 1) :
    (rotatedCssData d (Nat.odd_iff.mpr hd)).numQubits = d * d ∧
    (rotatedCssData d (Nat.odd_iff.mpr hd)).encodedQubits = 1 ∧
    Qatlib.Concepts.CodingDecoding.CssTesters.CssCode.cssDistance (rotatedCssData d (Nat.odd_iff.mpr hd)) =
      (d : ℕ∞) := by
  exact ⟨rotatedCssData_numQubits (Nat.odd_iff.mpr hd),
    rotatedCssData_encodedQubits hd, rotatedCssData_cssDistance_eq hd⟩

abbrev RotXNZ (d : Nat) [NeZero d] := {i : RotCheck d // (rotHx d).row i ≠ 0}
abbrev RotZNZ (d : Nat) [NeZero d] := {i : RotCheck d // (rotHz d).row i ≠ 0}

/-- Source contract for `QecReproduction.rank_eq_rank_rowSubtype` with the stated hypotheses. -/
lemma rank_eq_rank_rowSubtype {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β (ZMod 2)) :
    M.rank = (M.submatrix (fun i : {i : α // M.row i ≠ 0} => i.1) id).rank := by
  rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
  apply le_antisymm
  · apply Submodule.finrank_mono
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    by_cases h : M.row i = 0
    · simp [h]
    · exact Submodule.subset_span ⟨⟨i, h⟩, rfl⟩
  · apply Submodule.finrank_mono
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨i.1, rfl⟩

def xRows3 : Fin 4 → RotCheck 3 := ![
  Sum.inl (0, 0),
  Sum.inl (1, 1),
  Sum.inr 0,
  Sum.inr 1
]

def xCols3 : Fin 4 → RotData 3 := ![
  (0, 1),
  (1, 1),
  (0, 2),
  (1, 0)
]

def xRows3NZ : Fin 4 → RotXNZ 3 :=
  fun i => ⟨xRows3 i, by fin_cases i <;> decide⟩

def xNZ3 : Matrix (RotXNZ 3) (RotData 3) (ZMod 2) :=
  (rotHx 3).submatrix (fun i : RotXNZ 3 => i.1) id

def xMinor3 : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  fun i j => xNZ3 (xRows3NZ i) (xCols3 j)

/-- Source contract for `QecReproduction.xMinor3_zero` with the stated hypotheses. -/
lemma xMinor3_zero : ∀ i j : Fin 4, j < i → xMinor3 i j = 0 := by decide
/-- Source contract for `QecReproduction.xMinor3_diag` with the stated hypotheses. -/
lemma xMinor3_diag : ∀ i : Fin 4, xMinor3 i i = 1 := by decide
/-- Source contract for `QecReproduction.xMinor3_block` with the stated hypotheses. -/
lemma xMinor3_block : xMinor3.BlockTriangular id := by
  intro i j hij
  exact xMinor3_zero i j hij
/-- Source contract for `QecReproduction.xMinor3_det` with the stated hypotheses. -/
lemma xMinor3_det : xMinor3.det ≠ 0 := by
  rw [Matrix.det_of_isUpperTriangular xMinor3_block]
  simp [xMinor3_diag]
/-- Source contract for `QecReproduction.xMinor3_rank` with the stated hypotheses. -/
lemma xMinor3_rank : xMinor3.rank = 4 := by
  have hunit : IsUnit xMinor3 := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr xMinor3_det
  calc
    xMinor3.rank = Fintype.card (Fin 4) := Matrix.rank_of_isUnit _ hunit
    _ = 4 := by norm_num
/-- Source contract for `QecReproduction.rank_rotHx3` with the stated hypotheses. -/
lemma rank_rotHx3 : (rotHx 3).rank = 4 := by
  have heq : (rotHx 3).rank = xNZ3.rank := by
    simpa [xNZ3] using (rank_eq_rank_rowSubtype (M := rotHx 3))
  have hcard : Fintype.card (RotXNZ 3) = 4 := by decide
  have hupper : xNZ3.rank ≤ 4 := by
    let er := Fintype.equivFin (RotXNZ 3)
    let ec := Fintype.equivFin (RotData 3)
    have h := Matrix.rank_le_height (xNZ3.reindex er ec)
    rw [Matrix.rank_reindex] at h
    simpa [hcard] using h
  have hlower : 4 ≤ xNZ3.rank := by
    have hle : xMinor3.rank ≤ xNZ3.rank := by
      have heq : xMinor3 = xNZ3.submatrix xRows3NZ xCols3 := by
        funext i j
        rfl
      rw [heq]
      exact Matrix.rank_submatrix_le xNZ3 xRows3NZ xCols3
    rwa [xMinor3_rank] at hle
  exact heq.trans (le_antisymm hupper hlower)

def zRows3 : Fin 4 → RotCheck 3 := ![
  Sum.inl (1, 0),
  Sum.inl (0, 1),
  Sum.inr 0,
  Sum.inr 1
]

def zCols3 : Fin 4 → RotData 3 := ![
  (1, 0),
  (1, 1),
  (0, 0),
  (2, 1)
]

def zRows3NZ : Fin 4 → RotZNZ 3 :=
  fun i => ⟨zRows3 i, by fin_cases i <;> decide⟩

def zNZ3 : Matrix (RotZNZ 3) (RotData 3) (ZMod 2) :=
  (rotHz 3).submatrix (fun i : RotZNZ 3 => i.1) id

def zMinor3 : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  fun i j => zNZ3 (zRows3NZ i) (zCols3 j)

/-- Source contract for `QecReproduction.zMinor3_zero` with the stated hypotheses. -/
lemma zMinor3_zero : ∀ i j : Fin 4, j < i → zMinor3 i j = 0 := by decide
/-- Source contract for `QecReproduction.zMinor3_diag` with the stated hypotheses. -/
lemma zMinor3_diag : ∀ i : Fin 4, zMinor3 i i = 1 := by decide
/-- Source contract for `QecReproduction.zMinor3_block` with the stated hypotheses. -/
lemma zMinor3_block : zMinor3.BlockTriangular id := by
  intro i j hij
  exact zMinor3_zero i j hij
/-- Source contract for `QecReproduction.zMinor3_det` with the stated hypotheses. -/
lemma zMinor3_det : zMinor3.det ≠ 0 := by
  rw [Matrix.det_of_isUpperTriangular zMinor3_block]
  simp [zMinor3_diag]
/-- Source contract for `QecReproduction.zMinor3_rank` with the stated hypotheses. -/
lemma zMinor3_rank : zMinor3.rank = 4 := by
  have hunit : IsUnit zMinor3 := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr zMinor3_det
  calc
    zMinor3.rank = Fintype.card (Fin 4) := Matrix.rank_of_isUnit _ hunit
    _ = 4 := by norm_num
/-- Source contract for `QecReproduction.rank_rotHz3` with the stated hypotheses. -/
lemma rank_rotHz3 : (rotHz 3).rank = 4 := by
  have heq : (rotHz 3).rank = zNZ3.rank := by
    simpa [zNZ3] using (rank_eq_rank_rowSubtype (M := rotHz 3))
  have hcard : Fintype.card (RotZNZ 3) = 4 := by decide
  have hupper : zNZ3.rank ≤ 4 := by
    let er := Fintype.equivFin (RotZNZ 3)
    let ec := Fintype.equivFin (RotData 3)
    have h := Matrix.rank_le_height (zNZ3.reindex er ec)
    rw [Matrix.rank_reindex] at h
    simpa [hcard] using h
  have hlower : 4 ≤ zNZ3.rank := by
    have hle : zMinor3.rank ≤ zNZ3.rank := by
      have heq : zMinor3 = zNZ3.submatrix zRows3NZ zCols3 := by
        funext i j
        rfl
      rw [heq]
      exact Matrix.rank_submatrix_le zNZ3 zRows3NZ zCols3
    rwa [zMinor3_rank] at hle
  exact heq.trans (le_antisymm hupper hlower)

def xRows5 : Fin 12 → RotCheck 5 := ![
  Sum.inl (0, 0),
  Sum.inl (0, 2),
  Sum.inl (1, 1),
  Sum.inl (1, 3),
  Sum.inl (2, 0),
  Sum.inl (2, 2),
  Sum.inl (3, 1),
  Sum.inl (3, 3),
  Sum.inr 0,
  Sum.inr 1,
  Sum.inr 2,
  Sum.inr 3
]

def xCols5 : Fin 12 → RotData 5 := ![
  (0, 1),
  (0, 2),
  (1, 1),
  (1, 3),
  (2, 1),
  (2, 2),
  (3, 1),
  (3, 3),
  (0, 4),
  (1, 0),
  (2, 4),
  (3, 0)
]

def xRows5NZ : Fin 12 → RotXNZ 5 :=
  fun i => ⟨xRows5 i, by fin_cases i <;> decide⟩

def xNZ5 : Matrix (RotXNZ 5) (RotData 5) (ZMod 2) :=
  (rotHx 5).submatrix (fun i : RotXNZ 5 => i.1) id

def xMinor5 : Matrix (Fin 12) (Fin 12) (ZMod 2) :=
  fun i j => xNZ5 (xRows5NZ i) (xCols5 j)

/-- Source contract for `QecReproduction.xMinor5_zero` with the stated hypotheses. -/
lemma xMinor5_zero : ∀ i j : Fin 12, j < i → xMinor5 i j = 0 := by decide
/-- Source contract for `QecReproduction.xMinor5_diag` with the stated hypotheses. -/
lemma xMinor5_diag : ∀ i : Fin 12, xMinor5 i i = 1 := by decide
/-- Source contract for `QecReproduction.xMinor5_block` with the stated hypotheses. -/
lemma xMinor5_block : xMinor5.BlockTriangular id := by
  intro i j hij
  exact xMinor5_zero i j hij
/-- Source contract for `QecReproduction.xMinor5_det` with the stated hypotheses. -/
lemma xMinor5_det : xMinor5.det ≠ 0 := by
  rw [Matrix.det_of_isUpperTriangular xMinor5_block]
  simp [xMinor5_diag]
/-- Source contract for `QecReproduction.xMinor5_rank` with the stated hypotheses. -/
lemma xMinor5_rank : xMinor5.rank = 12 := by
  have hunit : IsUnit xMinor5 := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr xMinor5_det
  calc
    xMinor5.rank = Fintype.card (Fin 12) := Matrix.rank_of_isUnit _ hunit
    _ = 12 := by norm_num
/-- Source contract for `QecReproduction.rank_rotHx5` with the stated hypotheses. -/
lemma rank_rotHx5 : (rotHx 5).rank = 12 := by
  have heq : (rotHx 5).rank = xNZ5.rank := by
    simpa [xNZ5] using (rank_eq_rank_rowSubtype (M := rotHx 5))
  have hcard : Fintype.card (RotXNZ 5) = 12 := by decide
  have hupper : xNZ5.rank ≤ 12 := by
    let er := Fintype.equivFin (RotXNZ 5)
    let ec := Fintype.equivFin (RotData 5)
    have h := Matrix.rank_le_height (xNZ5.reindex er ec)
    rw [Matrix.rank_reindex] at h
    simpa [hcard] using h
  have hlower : 12 ≤ xNZ5.rank := by
    have hle : xMinor5.rank ≤ xNZ5.rank := by
      have heq : xMinor5 = xNZ5.submatrix xRows5NZ xCols5 := by
        funext i j
        rfl
      rw [heq]
      exact Matrix.rank_submatrix_le xNZ5 xRows5NZ xCols5
    rwa [xMinor5_rank] at hle
  exact heq.trans (le_antisymm hupper hlower)

def zRows5 : Fin 12 → RotCheck 5 := ![
  Sum.inl (1, 0),
  Sum.inl (0, 1),
  Sum.inl (1, 2),
  Sum.inl (0, 3),
  Sum.inl (2, 1),
  Sum.inl (2, 3),
  Sum.inl (3, 0),
  Sum.inl (3, 2),
  Sum.inr 0,
  Sum.inr 2,
  Sum.inr 1,
  Sum.inr 3
]

def zCols5 : Fin 12 → RotData 5 := ![
  (1, 0),
  (1, 1),
  (1, 2),
  (1, 3),
  (2, 1),
  (2, 3),
  (3, 0),
  (3, 2),
  (0, 0),
  (0, 2),
  (4, 1),
  (4, 3)
]

def zRows5NZ : Fin 12 → RotZNZ 5 :=
  fun i => ⟨zRows5 i, by fin_cases i <;> decide⟩

def zNZ5 : Matrix (RotZNZ 5) (RotData 5) (ZMod 2) :=
  (rotHz 5).submatrix (fun i : RotZNZ 5 => i.1) id

def zMinor5 : Matrix (Fin 12) (Fin 12) (ZMod 2) :=
  fun i j => zNZ5 (zRows5NZ i) (zCols5 j)

/-- Source contract for `QecReproduction.zMinor5_zero` with the stated hypotheses. -/
lemma zMinor5_zero : ∀ i j : Fin 12, j < i → zMinor5 i j = 0 := by decide
/-- Source contract for `QecReproduction.zMinor5_diag` with the stated hypotheses. -/
lemma zMinor5_diag : ∀ i : Fin 12, zMinor5 i i = 1 := by decide
/-- Source contract for `QecReproduction.zMinor5_block` with the stated hypotheses. -/
lemma zMinor5_block : zMinor5.BlockTriangular id := by
  intro i j hij
  exact zMinor5_zero i j hij
/-- Source contract for `QecReproduction.zMinor5_det` with the stated hypotheses. -/
lemma zMinor5_det : zMinor5.det ≠ 0 := by
  rw [Matrix.det_of_isUpperTriangular zMinor5_block]
  simp [zMinor5_diag]
/-- Source contract for `QecReproduction.zMinor5_rank` with the stated hypotheses. -/
lemma zMinor5_rank : zMinor5.rank = 12 := by
  have hunit : IsUnit zMinor5 := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr zMinor5_det
  calc
    zMinor5.rank = Fintype.card (Fin 12) := Matrix.rank_of_isUnit _ hunit
    _ = 12 := by norm_num
/-- Source contract for `QecReproduction.rank_rotHz5` with the stated hypotheses. -/
lemma rank_rotHz5 : (rotHz 5).rank = 12 := by
  have heq : (rotHz 5).rank = zNZ5.rank := by
    simpa [zNZ5] using (rank_eq_rank_rowSubtype (M := rotHz 5))
  have hcard : Fintype.card (RotZNZ 5) = 12 := by decide
  have hupper : zNZ5.rank ≤ 12 := by
    let er := Fintype.equivFin (RotZNZ 5)
    let ec := Fintype.equivFin (RotData 5)
    have h := Matrix.rank_le_height (zNZ5.reindex er ec)
    rw [Matrix.rank_reindex] at h
    simpa [hcard] using h
  have hlower : 12 ≤ zNZ5.rank := by
    have hle : zMinor5.rank ≤ zNZ5.rank := by
      have heq : zMinor5 = zNZ5.submatrix zRows5NZ zCols5 := by
        funext i j
        rfl
      rw [heq]
      exact Matrix.rank_submatrix_le zNZ5 zRows5NZ zCols5
    rwa [zMinor5_rank] at hle
  exact heq.trans (le_antisymm hupper hlower)

def xRows7 : Fin 24 → RotCheck 7 := ![
  Sum.inl (0, 0),
  Sum.inl (0, 2),
  Sum.inl (0, 4),
  Sum.inl (1, 1),
  Sum.inl (1, 3),
  Sum.inl (1, 5),
  Sum.inl (2, 0),
  Sum.inl (2, 2),
  Sum.inl (2, 4),
  Sum.inl (3, 1),
  Sum.inl (3, 3),
  Sum.inl (3, 5),
  Sum.inl (4, 0),
  Sum.inl (4, 2),
  Sum.inl (4, 4),
  Sum.inl (5, 1),
  Sum.inl (5, 3),
  Sum.inl (5, 5),
  Sum.inr 0,
  Sum.inr 1,
  Sum.inr 2,
  Sum.inr 3,
  Sum.inr 4,
  Sum.inr 5
]

def xCols7 : Fin 24 → RotData 7 := ![
  (0, 1),
  (0, 2),
  (0, 4),
  (1, 1),
  (1, 3),
  (1, 5),
  (2, 1),
  (2, 2),
  (2, 4),
  (3, 1),
  (3, 3),
  (3, 5),
  (4, 1),
  (4, 2),
  (4, 4),
  (5, 1),
  (5, 3),
  (5, 5),
  (0, 6),
  (1, 0),
  (2, 6),
  (3, 0),
  (4, 6),
  (5, 0)
]

def xRows7NZ : Fin 24 → RotXNZ 7 :=
  fun i => ⟨xRows7 i, by fin_cases i <;> decide⟩

def xNZ7 : Matrix (RotXNZ 7) (RotData 7) (ZMod 2) :=
  (rotHx 7).submatrix (fun i : RotXNZ 7 => i.1) id

def xMinor7 : Matrix (Fin 24) (Fin 24) (ZMod 2) :=
  fun i j => xNZ7 (xRows7NZ i) (xCols7 j)

/-- Source contract for `QecReproduction.xMinor7_zero` with the stated hypotheses. -/
lemma xMinor7_zero : ∀ i j : Fin 24, j < i → xMinor7 i j = 0 := by decide
/-- Source contract for `QecReproduction.xMinor7_diag` with the stated hypotheses. -/
lemma xMinor7_diag : ∀ i : Fin 24, xMinor7 i i = 1 := by decide
/-- Source contract for `QecReproduction.xMinor7_block` with the stated hypotheses. -/
lemma xMinor7_block : xMinor7.BlockTriangular id := by
  intro i j hij
  exact xMinor7_zero i j hij
/-- Source contract for `QecReproduction.xMinor7_det` with the stated hypotheses. -/
lemma xMinor7_det : xMinor7.det ≠ 0 := by
  rw [Matrix.det_of_isUpperTriangular xMinor7_block]
  simp [xMinor7_diag]
/-- Source contract for `QecReproduction.xMinor7_rank` with the stated hypotheses. -/
lemma xMinor7_rank : xMinor7.rank = 24 := by
  have hunit : IsUnit xMinor7 := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr xMinor7_det
  calc
    xMinor7.rank = Fintype.card (Fin 24) := Matrix.rank_of_isUnit _ hunit
    _ = 24 := by norm_num
/-- Source contract for `QecReproduction.rank_rotHx7` with the stated hypotheses. -/
lemma rank_rotHx7 : (rotHx 7).rank = 24 := by
  have heq : (rotHx 7).rank = xNZ7.rank := by
    simpa [xNZ7] using (rank_eq_rank_rowSubtype (M := rotHx 7))
  have hcard : Fintype.card (RotXNZ 7) = 24 := by decide
  have hupper : xNZ7.rank ≤ 24 := by
    let er := Fintype.equivFin (RotXNZ 7)
    let ec := Fintype.equivFin (RotData 7)
    have h := Matrix.rank_le_height (xNZ7.reindex er ec)
    rw [Matrix.rank_reindex] at h
    simpa [hcard] using h
  have hlower : 24 ≤ xNZ7.rank := by
    have hle : xMinor7.rank ≤ xNZ7.rank := by
      have heq : xMinor7 = xNZ7.submatrix xRows7NZ xCols7 := by
        funext i j
        rfl
      rw [heq]
      exact Matrix.rank_submatrix_le xNZ7 xRows7NZ xCols7
    rwa [xMinor7_rank] at hle
  exact heq.trans (le_antisymm hupper hlower)

def zRows7 : Fin 24 → RotCheck 7 := ![
  Sum.inl (1, 0),
  Sum.inl (0, 1),
  Sum.inl (1, 2),
  Sum.inl (0, 3),
  Sum.inl (1, 4),
  Sum.inl (0, 5),
  Sum.inl (2, 1),
  Sum.inl (2, 3),
  Sum.inl (2, 5),
  Sum.inl (3, 0),
  Sum.inl (3, 2),
  Sum.inl (3, 4),
  Sum.inl (4, 1),
  Sum.inl (4, 3),
  Sum.inl (4, 5),
  Sum.inl (5, 0),
  Sum.inl (5, 2),
  Sum.inl (5, 4),
  Sum.inr 0,
  Sum.inr 2,
  Sum.inr 4,
  Sum.inr 1,
  Sum.inr 3,
  Sum.inr 5
]

def zCols7 : Fin 24 → RotData 7 := ![
  (1, 0),
  (1, 1),
  (1, 2),
  (1, 3),
  (1, 4),
  (1, 5),
  (2, 1),
  (2, 3),
  (2, 5),
  (3, 0),
  (3, 2),
  (3, 4),
  (4, 1),
  (4, 3),
  (4, 5),
  (5, 0),
  (5, 2),
  (5, 4),
  (0, 0),
  (0, 2),
  (0, 4),
  (6, 1),
  (6, 3),
  (6, 5)
]

def zRows7NZ : Fin 24 → RotZNZ 7 :=
  fun i => ⟨zRows7 i, by fin_cases i <;> decide⟩

def zNZ7 : Matrix (RotZNZ 7) (RotData 7) (ZMod 2) :=
  (rotHz 7).submatrix (fun i : RotZNZ 7 => i.1) id

def zMinor7 : Matrix (Fin 24) (Fin 24) (ZMod 2) :=
  fun i j => zNZ7 (zRows7NZ i) (zCols7 j)

/-- Source contract for `QecReproduction.zMinor7_zero` with the stated hypotheses. -/
lemma zMinor7_zero : ∀ i j : Fin 24, j < i → zMinor7 i j = 0 := by decide
/-- Source contract for `QecReproduction.zMinor7_diag` with the stated hypotheses. -/
lemma zMinor7_diag : ∀ i : Fin 24, zMinor7 i i = 1 := by decide
/-- Source contract for `QecReproduction.zMinor7_block` with the stated hypotheses. -/
lemma zMinor7_block : zMinor7.BlockTriangular id := by
  intro i j hij
  exact zMinor7_zero i j hij
/-- Source contract for `QecReproduction.zMinor7_det` with the stated hypotheses. -/
lemma zMinor7_det : zMinor7.det ≠ 0 := by
  rw [Matrix.det_of_isUpperTriangular zMinor7_block]
  simp [zMinor7_diag]
/-- Source contract for `QecReproduction.zMinor7_rank` with the stated hypotheses. -/
lemma zMinor7_rank : zMinor7.rank = 24 := by
  have hunit : IsUnit zMinor7 := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr zMinor7_det
  calc
    zMinor7.rank = Fintype.card (Fin 24) := Matrix.rank_of_isUnit _ hunit
    _ = 24 := by norm_num
/-- Source contract for `QecReproduction.rank_rotHz7` with the stated hypotheses. -/
lemma rank_rotHz7 : (rotHz 7).rank = 24 := by
  have heq : (rotHz 7).rank = zNZ7.rank := by
    simpa [zNZ7] using (rank_eq_rank_rowSubtype (M := rotHz 7))
  have hcard : Fintype.card (RotZNZ 7) = 24 := by decide
  have hupper : zNZ7.rank ≤ 24 := by
    let er := Fintype.equivFin (RotZNZ 7)
    let ec := Fintype.equivFin (RotData 7)
    have h := Matrix.rank_le_height (zNZ7.reindex er ec)
    rw [Matrix.rank_reindex] at h
    simpa [hcard] using h
  have hlower : 24 ≤ zNZ7.rank := by
    have hle : zMinor7.rank ≤ zNZ7.rank := by
      have heq : zMinor7 = zNZ7.submatrix zRows7NZ zCols7 := by
        funext i j
        rfl
      rw [heq]
      exact Matrix.rank_submatrix_le zNZ7 zRows7NZ zCols7
    rwa [zMinor7_rank] at hle
  exact heq.trans (le_antisymm hupper hlower)

def xRows9 : Fin 40 → RotCheck 9 := ![
  Sum.inl (0, 0),
  Sum.inl (0, 2),
  Sum.inl (0, 4),
  Sum.inl (0, 6),
  Sum.inr 0,
  Sum.inr 1,
  Sum.inl (1, 1),
  Sum.inl (1, 3),
  Sum.inl (1, 5),
  Sum.inl (1, 7),
  Sum.inl (2, 0),
  Sum.inl (2, 2),
  Sum.inl (2, 4),
  Sum.inl (2, 6),
  Sum.inr 2,
  Sum.inr 3,
  Sum.inl (3, 1),
  Sum.inl (3, 3),
  Sum.inl (3, 5),
  Sum.inl (3, 7),
  Sum.inl (4, 0),
  Sum.inl (4, 2),
  Sum.inl (4, 4),
  Sum.inl (4, 6),
  Sum.inr 4,
  Sum.inr 5,
  Sum.inl (5, 1),
  Sum.inl (5, 3),
  Sum.inl (5, 5),
  Sum.inl (5, 7),
  Sum.inl (6, 0),
  Sum.inl (6, 2),
  Sum.inl (6, 4),
  Sum.inl (6, 6),
  Sum.inr 6,
  Sum.inr 7,
  Sum.inl (7, 1),
  Sum.inl (7, 3),
  Sum.inl (7, 5),
  Sum.inl (7, 7)
]

def xCols9 : Fin 40 → RotData 9 := ![
  (0, 0),
  (0, 2),
  (0, 4),
  (0, 6),
  (0, 8),
  (1, 0),
  (1, 1),
  (1, 3),
  (1, 5),
  (1, 7),
  (2, 0),
  (2, 2),
  (2, 4),
  (2, 6),
  (2, 8),
  (3, 0),
  (3, 1),
  (3, 3),
  (3, 5),
  (3, 7),
  (4, 0),
  (4, 2),
  (4, 4),
  (4, 6),
  (4, 8),
  (5, 0),
  (5, 1),
  (5, 3),
  (5, 5),
  (5, 7),
  (6, 0),
  (6, 2),
  (6, 4),
  (6, 6),
  (6, 8),
  (7, 0),
  (7, 1),
  (7, 3),
  (7, 5),
  (7, 7)
]

def xRows9NZ : Fin 40 → RotXNZ 9 :=
  fun i => ⟨xRows9 i, by fin_cases i <;> decide⟩

def xNZ9 : Matrix (RotXNZ 9) (RotData 9) (ZMod 2) :=
  (rotHx 9).submatrix (fun i : RotXNZ 9 => i.1) id

def xMinor9 : Matrix (Fin 40) (Fin 40) (ZMod 2) :=
  fun i j => xNZ9 (xRows9NZ i) (xCols9 j)

/-- Source contract for `QecReproduction.xMinor9_zero` with the stated hypotheses. -/
lemma xMinor9_zero : ∀ i j : Fin 40, j < i → xMinor9 i j = 0 := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide
/-- Source contract for `QecReproduction.xMinor9_diag` with the stated hypotheses. -/
lemma xMinor9_diag : ∀ i : Fin 40, xMinor9 i i = 1 := by
  intro i
  fin_cases i <;> decide
/-- Source contract for `QecReproduction.xMinor9_block` with the stated hypotheses. -/
lemma xMinor9_block : xMinor9.BlockTriangular id := by
  intro i j hij
  exact xMinor9_zero i j hij
/-- Source contract for `QecReproduction.xMinor9_det` with the stated hypotheses. -/
lemma xMinor9_det : xMinor9.det ≠ 0 := by
  rw [Matrix.det_of_isUpperTriangular xMinor9_block]
  simp [xMinor9_diag]
/-- Source contract for `QecReproduction.xMinor9_rank` with the stated hypotheses. -/
lemma xMinor9_rank : xMinor9.rank = 40 := by
  have hunit : IsUnit xMinor9 := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr xMinor9_det
  calc
    xMinor9.rank = Fintype.card (Fin 40) := Matrix.rank_of_isUnit _ hunit
    _ = 40 := by norm_num
/-- Source contract for `QecReproduction.rank_rotHx9` with the stated hypotheses. -/
lemma rank_rotHx9 : (rotHx 9).rank = 40 := by
  have heq : (rotHx 9).rank = xNZ9.rank := by
    simpa [xNZ9] using (rank_eq_rank_rowSubtype (M := rotHx 9))
  have hcard : Fintype.card (RotXNZ 9) = 40 := by decide
  have hupper : xNZ9.rank ≤ 40 := by
    let er := Fintype.equivFin (RotXNZ 9)
    let ec := Fintype.equivFin (RotData 9)
    have h := Matrix.rank_le_height (xNZ9.reindex er ec)
    rw [Matrix.rank_reindex] at h
    simpa [hcard] using h
  have hlower : 40 ≤ xNZ9.rank := by
    have hle : xMinor9.rank ≤ xNZ9.rank := by
      have heq : xMinor9 = xNZ9.submatrix xRows9NZ xCols9 := by
        funext i j
        rfl
      rw [heq]
      exact Matrix.rank_submatrix_le xNZ9 xRows9NZ xCols9
    rwa [xMinor9_rank] at hle
  exact heq.trans (le_antisymm hupper hlower)

def zRows9 : Fin 40 → RotCheck 9 := ![
  Sum.inr 0,
  Sum.inl (0, 1),
  Sum.inr 2,
  Sum.inl (0, 3),
  Sum.inr 4,
  Sum.inl (0, 5),
  Sum.inr 6,
  Sum.inl (0, 7),
  Sum.inl (1, 0),
  Sum.inl (1, 2),
  Sum.inl (1, 4),
  Sum.inl (1, 6),
  Sum.inl (2, 1),
  Sum.inl (2, 3),
  Sum.inl (2, 5),
  Sum.inl (2, 7),
  Sum.inl (3, 0),
  Sum.inl (3, 2),
  Sum.inl (3, 4),
  Sum.inl (3, 6),
  Sum.inl (4, 1),
  Sum.inl (4, 3),
  Sum.inl (4, 5),
  Sum.inl (4, 7),
  Sum.inl (5, 0),
  Sum.inl (5, 2),
  Sum.inl (5, 4),
  Sum.inl (5, 6),
  Sum.inl (6, 1),
  Sum.inl (6, 3),
  Sum.inl (6, 5),
  Sum.inl (6, 7),
  Sum.inl (7, 0),
  Sum.inl (7, 2),
  Sum.inl (7, 4),
  Sum.inl (7, 6),
  Sum.inr 1,
  Sum.inr 3,
  Sum.inr 5,
  Sum.inr 7
]

def zCols9 : Fin 40 → RotData 9 := ![
  (0, 0),
  (0, 1),
  (0, 2),
  (0, 3),
  (0, 4),
  (0, 5),
  (0, 6),
  (0, 7),
  (1, 0),
  (1, 2),
  (1, 4),
  (1, 6),
  (2, 1),
  (2, 3),
  (2, 5),
  (2, 7),
  (3, 0),
  (3, 2),
  (3, 4),
  (3, 6),
  (4, 1),
  (4, 3),
  (4, 5),
  (4, 7),
  (5, 0),
  (5, 2),
  (5, 4),
  (5, 6),
  (6, 1),
  (6, 3),
  (6, 5),
  (6, 7),
  (7, 0),
  (7, 2),
  (7, 4),
  (7, 6),
  (8, 1),
  (8, 3),
  (8, 5),
  (8, 7)
]

def zRows9NZ : Fin 40 → RotZNZ 9 :=
  fun i => ⟨zRows9 i, by fin_cases i <;> decide⟩

def zNZ9 : Matrix (RotZNZ 9) (RotData 9) (ZMod 2) :=
  (rotHz 9).submatrix (fun i : RotZNZ 9 => i.1) id

def zMinor9 : Matrix (Fin 40) (Fin 40) (ZMod 2) :=
  fun i j => zNZ9 (zRows9NZ i) (zCols9 j)

/-- Source contract for `QecReproduction.zMinor9_zero` with the stated hypotheses. -/
lemma zMinor9_zero : ∀ i j : Fin 40, j < i → zMinor9 i j = 0 := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide
/-- Source contract for `QecReproduction.zMinor9_diag` with the stated hypotheses. -/
lemma zMinor9_diag : ∀ i : Fin 40, zMinor9 i i = 1 := by
  intro i
  fin_cases i <;> decide
/-- Source contract for `QecReproduction.zMinor9_block` with the stated hypotheses. -/
lemma zMinor9_block : zMinor9.BlockTriangular id := by
  intro i j hij
  exact zMinor9_zero i j hij
/-- Source contract for `QecReproduction.zMinor9_det` with the stated hypotheses. -/
lemma zMinor9_det : zMinor9.det ≠ 0 := by
  rw [Matrix.det_of_isUpperTriangular zMinor9_block]
  simp [zMinor9_diag]
/-- Source contract for `QecReproduction.zMinor9_rank` with the stated hypotheses. -/
lemma zMinor9_rank : zMinor9.rank = 40 := by
  have hunit : IsUnit zMinor9 := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr zMinor9_det
  calc
    zMinor9.rank = Fintype.card (Fin 40) := Matrix.rank_of_isUnit _ hunit
    _ = 40 := by norm_num
/-- Source contract for `QecReproduction.rank_rotHz9` with the stated hypotheses. -/
lemma rank_rotHz9 : (rotHz 9).rank = 40 := by
  have heq : (rotHz 9).rank = zNZ9.rank := by
    simpa [zNZ9] using (rank_eq_rank_rowSubtype (M := rotHz 9))
  have hcard : Fintype.card (RotZNZ 9) = 40 := by decide
  have hupper : zNZ9.rank ≤ 40 := by
    let er := Fintype.equivFin (RotZNZ 9)
    let ec := Fintype.equivFin (RotData 9)
    have h := Matrix.rank_le_height (zNZ9.reindex er ec)
    rw [Matrix.rank_reindex] at h
    simpa [hcard] using h
  have hlower : 40 ≤ zNZ9.rank := by
    have hle : zMinor9.rank ≤ zNZ9.rank := by
      have heq : zMinor9 = zNZ9.submatrix zRows9NZ zCols9 := by
        funext i j
        rfl
      rw [heq]
      exact Matrix.rank_submatrix_le zNZ9 zRows9NZ zCols9
    rwa [zMinor9_rank] at hle
  exact heq.trans (le_antisymm hupper hlower)

/-! ### Why the pure private-pivot route is insufficient

At `d = 5`, the X face row `(1,1)` already has no private data column: every
cell in its support also occurs in another X check.  The finite theorem below
records this obstruction; the rank certificates above therefore use
triangular minors, not the private-pivot lemma.
-/
/-- Source contract for `QecReproduction.no_private_pivot_five_face` with the stated hypotheses. -/
lemma no_private_pivot_five_face :
    ∀ q : RotData 5, q ∈ rotXSupport (Sum.inl (1, 1) : RotCheck 5) →
      ∃ i : RotCheck 5, i ≠ (Sum.inl (1, 1) : RotCheck 5) ∧ q ∈ rotXSupport i := by
  decide

/-! ### Finite consistency and rank checks at `d = 3,5,7`

The finite compatibility checks are consistency regressions for the support
formulas.  The rank minors below are explicit triangular certificates; they
are finite certificates only, not a general-`d` rank proof. -/

/-- Source contract for `QecReproduction.rotCompat_three` with the stated hypotheses. -/
lemma rotCompat_three : RotatedCompat 3 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Source contract for `QecReproduction.rotCompat_five` with the stated hypotheses. -/
lemma rotCompat_five : RotatedCompat 5 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Source contract for `QecReproduction.rotCompat_seven` with the stated hypotheses. -/
lemma rotCompat_seven : RotatedCompat 7 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- The general odd-`d` rotated surface code, whose distance is proved to be
`d`, corrects every Pauli error of weight at most `d / 2` under the
minimum-weight decoding definition.  This is a finite-weight guarantee, not an
efficient decoder implementation. -/
theorem rotated_minWeightDecoder_correctsUpTo {d : Nat} [NeZero d]
    (hd : d % 2 = 1) :
    CorrectsUpTo (clause1Prog (rotatedCssData d (Nat.odd_iff.mpr hd))) (d / 2) := by
  apply clause1Prog_correctsUpTo
  rw [rotatedCssData_cssDistance_eq hd]
  have hdm := Nat.div_add_mod d 2
  rw [hd] at hdm
  have hdiv : 2 * (d / 2) + 1 = d := by omega
  rw [hdiv]

end QecReproduction
