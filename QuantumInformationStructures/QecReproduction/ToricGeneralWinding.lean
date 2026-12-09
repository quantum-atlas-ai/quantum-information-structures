module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic
public import Qatlib.Concepts.CodingDecoding.CssRecovery.CodingDecoding

/-!
# General-`L` toric edge/face model and winding slice

This file compiles the general periodic `L × L` edge/face incidence model,
defines the horizontal/vertical weight-`L` loops and the two winding classes,
and proves for every positive `L`:

* `hLoop`/`vLoop` satisfy the local cycle equation;
* the column/row parities are invariant around a cycle;
* the explicit loops have winding `(1,0)`/`(0,1)` and weight `L`;
* nonzero winding forces total weight at least `L`;
* `rank tB = L^2 - 1`, using the row-sum upper bound and the comb-tree
  triangular minor for the lower bound;
* `rank tF = L^2 - 1` for the genuine plaquette boundary on the periodic
  torus, using the dual comb-tree triangular minor;
* `rank tW = 2` and `finrank (ker tB) = L^2 + 1`;
* `ker tB ⊓ ker tW = rowspan tF`, hence every zero-winding cycle lies in the
  face-boundary row span.

The matrix-to-local cycle bridge and the face-span identity are proved here;
the final synthesis also defines `toricData L` and proves
`cssDistance (toricData L) = L` for every positive `L`.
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
open scoped BigOperators

namespace QecReproduction

abbrev TEdge (L : Nat) := Fin L × Fin L × Bool
abbrev TVertex (L : Nat) := Fin L × Fin L

def H {L : Nat} (r c : Fin L) : TEdge L := (r, c, false)
def V {L : Nat} (r c : Fin L) : TEdge L := (r, c, true)

/-- Cyclic successor on `Fin L`; the `[NeZero L]` assumption supplies the
finite cyclic group structure used by the toric model. -/
def tNext {L : Nat} [NeZero L] (i : Fin L) : Fin L := i + 1

/-- Cyclic predecessor. -/
def tPrev {L : Nat} [NeZero L] (i : Fin L) : Fin L := i - 1

/-- Vertex-edge incidence over `ZMod 2`; a self-loop contributes twice and
therefore vanishes, as it should over characteristic two. -/
def tB (L : Nat) [NeZero L] : Matrix (TVertex L) (TEdge L) (ZMod 2) :=
  fun v e =>
    match e with
    | (r, c, false) =>
        (if v = (r, c) then 1 else 0) + (if v = (r, tNext c) then 1 else 0)
    | (r, c, true) =>
        (if v = (r, c) then 1 else 0) + (if v = (tNext r, c) then 1 else 0)

/-- Face-edge boundary on the periodic torus.  The plaquette at `(r,c)` has
top edge `H r c`, bottom edge `H (r+1) c`, left edge `V r c`, and right edge
`V r (c+1)`. -/
def tF (L : Nat) [NeZero L] : Matrix (TVertex L) (TEdge L) (ZMod 2) :=
  fun f e =>
    (if e = H f.1 f.2 then 1 else 0) +
    (if e = H (tNext f.1) f.2 then 1 else 0) +
    (if e = V f.1 f.2 then 1 else 0) +
    (if e = V f.1 (tNext f.2) then 1 else 0)

/-- Representative rows for the two winding classes: horizontal column `0`
and vertical row `0`.  `winding` below uses the same representatives, while
`colParity_eq_zero`/`rowParity_eq_zero` prove that the classes do not depend on
the chosen representative on a cycle. -/
def tW (L : Nat) [NeZero L] : Matrix (Fin 2) (TEdge L) (ZMod 2) :=
  fun i e =>
    if i = 0 then
      (if ∃ r : Fin L, e = H r (0 : Fin L) then 1 else 0)
    else
      (if ∃ c : Fin L, e = V (0 : Fin L) c then 1 else 0)

/-- Column parity of horizontal edges. -/
def toricGeneralWinding_colParity {L : Nat} (Z : TEdge L → ZMod 2) (c : Fin L) : ZMod 2 :=
  ∑ r : Fin L, Z (H r c)

/-- Row parity of vertical edges. -/
def toricGeneralWinding_rowParity {L : Nat} (Z : TEdge L → ZMod 2) (r : Fin L) : ZMod 2 :=
  ∑ c : Fin L, Z (V r c)

/-- The two winding classes, represented by column `0` and row `0`. -/
def winding {L : Nat} [NeZero L] (Z : TEdge L → ZMod 2) : ZMod 2 × ZMod 2 :=
  (toricGeneralWinding_colParity Z 0, toricGeneralWinding_rowParity Z 0)

/-- Support and Hamming weight of a `ZMod 2` edge vector. -/
def tSupport {L : Nat} (Z : TEdge L → ZMod 2) : Finset (TEdge L) :=
  Finset.univ.filter (fun e => Z e ≠ 0)

def tWeight {L : Nat} (Z : TEdge L → ZMod 2) : Nat := (tSupport Z).card

/-- Horizontal weight-`L` loop on one row. -/
def hLoop (L : Nat) (r : Fin L) : TEdge L → ZMod 2 :=
  fun e => if ∃ c : Fin L, e = H r c then 1 else 0

/-- Vertical weight-`L` loop on one column. -/
def vLoop (L : Nat) (c : Fin L) : TEdge L → ZMod 2 :=
  fun e => if ∃ r : Fin L, e = V r c then 1 else 0

/-- Local vertex-evenness equation, the four incident edge values at a vertex. -/
def cycleEq {L : Nat} [NeZero L] (Z : TEdge L → ZMod 2) (r c : Fin L) : ZMod 2 :=
  Z (H r c) + Z (H r (c - 1)) + Z (V r c) + Z (V (r - 1) c)

/-- Cycle criterion used by the research model.  This is the local form of
`tB *ᵥ Z = 0`; the equivalence is recorded separately when the matrix-to-local
bridge is proved.  All winding/weight results below use this local form. -/
def IsXCycle {L : Nat} [NeZero L] (Z : TEdge L → ZMod 2) : Prop :=
  ∀ r c, cycleEq Z r c = 0

/-- Source contract for `QecReproduction.tNext_tPrev` with the stated hypotheses. -/
lemma tNext_tPrev {L : Nat} [NeZero L] (i : Fin L) : tNext (tPrev i) = i := by
  simp [tNext, tPrev]

/-- Source contract for `QecReproduction.tPrev_tNext` with the stated hypotheses. -/
lemma tPrev_tNext {L : Nat} [NeZero L] (i : Fin L) : tPrev (tNext i) = i := by
  simp [tNext, tPrev]

/-- Source contract for `QecReproduction.sum_shift_succ` with the stated hypotheses. -/
lemma sum_shift_succ {L : Nat} [NeZero L] (f : Fin L → ZMod 2) :
    (∑ i : Fin L, f (i + 1)) = ∑ i : Fin L, f i := by
  refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
  · simp
  · intro a _ b _ h
    simpa using h
  · intro b _
    refine ⟨b - 1, by simp, ?_⟩
    ext
    simp
  · intro a _
    rfl

/-- Source contract for `QecReproduction.sum_shift_pred` with the stated hypotheses. -/
lemma sum_shift_pred {L : Nat} [NeZero L] (f : Fin L → ZMod 2) :
    (∑ i : Fin L, f (i - 1)) = ∑ i : Fin L, f i := by
  refine Finset.sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
  · simp
  · intro a _ b _ h
    have := congrArg (fun x : Fin L => x + 1) h
    simpa using this
  · intro b _
    refine ⟨b + 1, by simp, ?_⟩
    ext
    simp
  · intro a _
    rfl

/-- Source contract for `QecReproduction.colParity_succ` with the stated hypotheses. -/
lemma colParity_succ {L : Nat} [NeZero L] {Z : TEdge L → ZMod 2}
    (hZ : IsXCycle Z) (c : Fin L) :
    toricGeneralWinding_colParity Z c = toricGeneralWinding_colParity Z (c + 1) := by
  have hsum : (∑ r : Fin L, cycleEq Z r (c + 1)) = 0 :=
    Finset.sum_eq_zero (fun r _ => hZ r (c + 1))
  simp only [cycleEq, toricGeneralWinding_colParity] at hsum ⊢
  have hshift : (∑ r : Fin L, Z (V (r - 1) (c + 1))) =
      ∑ r : Fin L, Z (V r (c + 1)) :=
    sum_shift_pred (fun r => Z (V r (c + 1)))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, hshift] at hsum
  -- hsum : A + A + B + B = 0
  have hAA : (∑ r : Fin L, Z (H r (c + 1))) +
      (∑ r : Fin L, Z (H r c)) +
      ((∑ r : Fin L, Z (V r (c + 1))) +
       (∑ r : Fin L, Z (V r (c + 1)))) = 0 := by
    simpa [add_assoc, add_left_comm, add_comm] using hsum
  have hVV : ((∑ r : Fin L, Z (V r (c + 1))) +
       (∑ r : Fin L, Z (V r (c + 1)))) = 0 := by
    exact CharTwo.add_self_eq_zero _
  rw [hVV, add_zero] at hAA
  -- hAA : A + B = 0
  have := congrArg (fun x => x + (∑ r : Fin L, Z (H r c))) hAA
  simpa [add_assoc, CharTwo.add_self_eq_zero] using this.symm


/-- Source contract for `QecReproduction.rowParity_succ` with the stated hypotheses. -/
lemma rowParity_succ {L : Nat} [NeZero L] {Z : TEdge L → ZMod 2}
    (hZ : IsXCycle Z) (r : Fin L) :
    toricGeneralWinding_rowParity Z r = toricGeneralWinding_rowParity Z (r + 1) := by
  have hsum : (∑ c : Fin L, cycleEq Z (r + 1) c) = 0 :=
    Finset.sum_eq_zero (fun c _ => hZ (r + 1) c)
  simp only [cycleEq, toricGeneralWinding_rowParity] at hsum ⊢
  have hshift : (∑ c : Fin L, Z (H (r + 1) (c - 1))) =
      ∑ c : Fin L, Z (H (r + 1) c) :=
    sum_shift_pred (fun c => Z (H (r + 1) c))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, hshift] at hsum
  have hHH : ((∑ c : Fin L, Z (H (r + 1) c)) +
       (∑ c : Fin L, Z (H (r + 1) c))) = 0 := by
    exact CharTwo.add_self_eq_zero _
  rw [hHH, zero_add] at hsum
  have hEq : (∑ c : Fin L, Z (V r c)) +
      (∑ c : Fin L, Z (V (r + 1) c)) = 0 := by
    simpa [add_comm] using hsum
  have := congrArg (fun x => x + (∑ c : Fin L, Z (V (r + 1) c))) hEq
  simpa [add_assoc, CharTwo.add_self_eq_zero] using this

/-- Source contract for `QecReproduction.colParity_eq_zero` with the stated hypotheses. -/
lemma colParity_eq_zero {L : Nat} [NeZero L] {Z : TEdge L → ZMod 2}
    (hZ : IsXCycle Z) (c : Fin L) :
    toricGeneralWinding_colParity Z c = toricGeneralWinding_colParity Z 0 := by
  cases L with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
      exact Fin.induction
        (motive := fun c : Fin (n + 1) => toricGeneralWinding_colParity Z c = toricGeneralWinding_colParity Z 0)
        rfl
        (fun i hi => by
          have step := colParity_succ (L := n + 1) hZ i.castSucc
          have hsucc : i.castSucc + 1 = i.succ := by
            ext
            simp
          rw [hsucc] at step
          exact step.symm.trans hi)
        c

/-- Source contract for `QecReproduction.rowParity_eq_zero` with the stated hypotheses. -/
lemma rowParity_eq_zero {L : Nat} [NeZero L] {Z : TEdge L → ZMod 2}
    (hZ : IsXCycle Z) (r : Fin L) :
    toricGeneralWinding_rowParity Z r = toricGeneralWinding_rowParity Z 0 := by
  cases L with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
      exact Fin.induction
        (motive := fun r : Fin (n + 1) => toricGeneralWinding_rowParity Z r = toricGeneralWinding_rowParity Z 0)
        rfl
        (fun i hi => by
          have step := rowParity_succ (L := n + 1) hZ i.castSucc
          have hsucc : i.castSucc + 1 = i.succ := by
            ext
            simp
          rw [hsucc] at step
          exact step.symm.trans hi)
        r


/-- Source contract for `QecReproduction.isXCycle_hLoop` with the stated hypotheses. -/
lemma isXCycle_hLoop (L : Nat) [NeZero L] (r : Fin L) :
    IsXCycle (hLoop L r) := by
  intro s c
  by_cases hsr : s = r
  · subst s
    simp [cycleEq, hLoop, H, V]
    exact CharTwo.add_self_eq_zero (1 : ZMod 2)
  · simp [cycleEq, hLoop, H, V, hsr]

/-- Source contract for `QecReproduction.isXCycle_vLoop` with the stated hypotheses. -/
lemma isXCycle_vLoop (L : Nat) [NeZero L] (c : Fin L) :
    IsXCycle (vLoop L c) := by
  intro s d
  by_cases hdc : d = c
  · subst d
    simp [cycleEq, vLoop, H, V]
    exact CharTwo.add_self_eq_zero (1 : ZMod 2)
  · simp [cycleEq, vLoop, H, V, hdc]

/-- Source contract for `QecReproduction.colParity_hLoop` with the stated hypotheses. -/
lemma colParity_hLoop (L : Nat) [NeZero L] (r c : Fin L) :
    toricGeneralWinding_colParity (hLoop L r) c = 1 := by
  rw [toricGeneralWinding_colParity, Finset.sum_eq_single r]
  · simp [hLoop, H]
  · intro b _ hb
    simp [hLoop, H, hb]
  · intro h
    exact (h (Finset.mem_univ r)).elim

/-- Source contract for `QecReproduction.rowParity_hLoop` with the stated hypotheses. -/
lemma rowParity_hLoop (L : Nat) [NeZero L] (r c : Fin L) :
    toricGeneralWinding_rowParity (hLoop L r) c = 0 := by
  simp [toricGeneralWinding_rowParity, hLoop, H, V]

/-- Source contract for `QecReproduction.colParity_vLoop` with the stated hypotheses. -/
lemma colParity_vLoop (L : Nat) [NeZero L] (c r : Fin L) :
    toricGeneralWinding_colParity (vLoop L c) r = 0 := by
  simp [toricGeneralWinding_colParity, vLoop, H, V]

/-- Source contract for `QecReproduction.rowParity_vLoop` with the stated hypotheses. -/
lemma rowParity_vLoop (L : Nat) [NeZero L] (c r : Fin L) :
    toricGeneralWinding_rowParity (vLoop L c) r = 1 := by
  rw [toricGeneralWinding_rowParity, Finset.sum_eq_single c]
  · simp [vLoop, V]
  · intro b _ hb
    simp [vLoop, V, hb]
  · intro h
    exact (h (Finset.mem_univ c)).elim

/-- Source contract for `QecReproduction.winding_hLoop` with the stated hypotheses. -/
lemma winding_hLoop (L : Nat) [NeZero L] (r : Fin L) :
    winding (hLoop L r) = ((1 : ZMod 2), 0) := by
  simp [winding, colParity_hLoop, rowParity_hLoop]

/-- Source contract for `QecReproduction.winding_vLoop` with the stated hypotheses. -/
lemma winding_vLoop (L : Nat) [NeZero L] (c : Fin L) :
    winding (vLoop L c) = (0, (1 : ZMod 2)) := by
  simp [winding, colParity_vLoop, rowParity_vLoop]


/-- Source contract for `QecReproduction.exists_h_edge_of_colParity_ne_zero` with the stated hypotheses. -/
lemma exists_h_edge_of_colParity_ne_zero {L : Nat} (Z : TEdge L → ZMod 2)
    (c : Fin L) (h : toricGeneralWinding_colParity Z c ≠ 0) :
    ∃ r : Fin L, Z (H r c) ≠ 0 := by
  simpa [toricGeneralWinding_colParity] using (Finset.exists_ne_zero_of_sum_ne_zero h)

/-- Source contract for `QecReproduction.exists_v_edge_of_rowParity_ne_zero` with the stated hypotheses. -/
lemma exists_v_edge_of_rowParity_ne_zero {L : Nat} (Z : TEdge L → ZMod 2)
    (r : Fin L) (h : toricGeneralWinding_rowParity Z r ≠ 0) :
    ∃ c : Fin L, Z (V r c) ≠ 0 := by
  simpa [toricGeneralWinding_rowParity] using (Finset.exists_ne_zero_of_sum_ne_zero h)

/-- Source contract for `QecReproduction.weight_ge_of_colParity_ne_zero` with the stated hypotheses. -/
lemma weight_ge_of_colParity_ne_zero {L : Nat} [NeZero L]
    (Z : TEdge L → ZMod 2) (hZ : IsXCycle Z)
    (h0 : toricGeneralWinding_colParity Z 0 ≠ 0) : L ≤ tWeight Z := by
  have hcols : ∀ c : Fin L, toricGeneralWinding_colParity Z c ≠ 0 := by
    intro c
    have hc := colParity_eq_zero hZ c
    simpa [hc] using h0
  let r (c : Fin L) := Classical.choose
    (exists_h_edge_of_colParity_ne_zero Z c (hcols c))
  let f : Fin L → TEdge L := fun c => H (r c) c
  have hc : ∀ c, Z (f c) ≠ 0 := by
    intro c
    exact Classical.choose_spec
      (exists_h_edge_of_colParity_ne_zero Z c (hcols c))
  have hsubset : Finset.univ.image f ⊆ tSupport Z := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨c, _, rfl⟩
    simpa [tSupport] using hc c
  have hinj : Function.Injective f := by
    intro c d hcd
    have hval := congrArg (fun e : TEdge L => e.2.1) hcd
    simpa [f, H] using hval
  have hcard : (Finset.univ.image f).card ≤ (tSupport Z).card :=
    Finset.card_le_card hsubset
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ,
    Fintype.card_fin] at hcard
  simpa [tWeight] using hcard

/-- Source contract for `QecReproduction.weight_ge_of_rowParity_ne_zero` with the stated hypotheses. -/
lemma weight_ge_of_rowParity_ne_zero {L : Nat} [NeZero L]
    (Z : TEdge L → ZMod 2) (hZ : IsXCycle Z)
    (h0 : toricGeneralWinding_rowParity Z 0 ≠ 0) : L ≤ tWeight Z := by
  have hrows : ∀ r : Fin L, toricGeneralWinding_rowParity Z r ≠ 0 := by
    intro r
    have hr := rowParity_eq_zero hZ r
    simpa [hr] using h0
  let c (r : Fin L) := Classical.choose
    (exists_v_edge_of_rowParity_ne_zero Z r (hrows r))
  let f : Fin L → TEdge L := fun r => V r (c r)
  have hc : ∀ r, Z (f r) ≠ 0 := by
    intro r
    exact Classical.choose_spec
      (exists_v_edge_of_rowParity_ne_zero Z r (hrows r))
  have hsubset : Finset.univ.image f ⊆ tSupport Z := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨r, _, rfl⟩
    simpa [tSupport] using hc r
  have hinj : Function.Injective f := by
    intro r s hrs
    have hval := congrArg (fun e : TEdge L => e.1) hrs
    simpa [f, V] using hval
  have hcard : (Finset.univ.image f).card ≤ (tSupport Z).card :=
    Finset.card_le_card hsubset
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ,
    Fintype.card_fin] at hcard
  simpa [tWeight] using hcard

/-- Nonzero winding forces weight at least `L`, for every positive `L`. -/
theorem weight_ge_of_winding_ne_zero {L : Nat} [NeZero L]
    (Z : TEdge L → ZMod 2) (hZ : IsXCycle Z)
    (h : winding Z ≠ (0, 0)) : L ≤ tWeight Z := by
  by_cases hfst : (winding Z).1 = 0
  · have hsnd : (winding Z).2 ≠ 0 := by
      intro hsnd
      apply h
      ext <;> simp [hfst, hsnd]
    exact weight_ge_of_rowParity_ne_zero Z hZ hsnd
  · exact weight_ge_of_colParity_ne_zero Z hZ hfst


/-- Source contract for `QecReproduction.colParity_eq` with the stated hypotheses. -/
theorem colParity_eq {L : Nat} [NeZero L] {Z : TEdge L → ZMod 2}
    (hZ : IsXCycle Z) (c d : Fin L) :
    toricGeneralWinding_colParity Z c = toricGeneralWinding_colParity Z d :=
  (colParity_eq_zero hZ c).trans (colParity_eq_zero hZ d).symm

/-- Source contract for `QecReproduction.rowParity_eq` with the stated hypotheses. -/
theorem rowParity_eq {L : Nat} [NeZero L] {Z : TEdge L → ZMod 2}
    (hZ : IsXCycle Z) (r s : Fin L) :
    toricGeneralWinding_rowParity Z r = toricGeneralWinding_rowParity Z s :=
  (rowParity_eq_zero hZ r).trans (rowParity_eq_zero hZ s).symm

/-- Source contract for `QecReproduction.tWeight_hLoop` with the stated hypotheses. -/
lemma tWeight_hLoop (L : Nat) [_neZeroL : NeZero L] (r : Fin L) :
    tWeight (hLoop L r) = L := by
  have hsupp : tSupport (hLoop L r) =
      Finset.univ.image (fun c : Fin L => H r c) := by
    ext e
    simp only [tSupport, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image]
    constructor
    · intro he
      by_contra h
      have hz : hLoop L r e = 0 := by
        rw [hLoop]
        split_ifs with hx
        · rcases hx with ⟨a, ha⟩
          exact (h ⟨a, ha.symm⟩).elim
        · rfl
      exact he hz
    · rintro ⟨c, _, rfl⟩
      simp [hLoop, H]
  rw [tWeight, hsupp, Finset.card_image_of_injective]
  · simp
  · intro c d hcd
    simpa [H] using hcd

/-- Source contract for `QecReproduction.tWeight_vLoop` with the stated hypotheses. -/
lemma tWeight_vLoop (L : Nat) [_neZeroL : NeZero L] (c : Fin L) :
    tWeight (vLoop L c) = L := by
  have hsupp : tSupport (vLoop L c) =
      Finset.univ.image (fun r : Fin L => V r c) := by
    ext e
    simp only [tSupport, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image]
    constructor
    · intro he
      by_contra h
      have hz : vLoop L c e = 0 := by
        rw [vLoop]
        split_ifs with hx
        · rcases hx with ⟨a, ha⟩
          exact (h ⟨a, ha.symm⟩).elim
        · rfl
      exact he hz
    · rintro ⟨r, _, rfl⟩
      simp [vLoop, V]
  rw [tWeight, hsupp, Finset.card_image_of_injective]
  · simp
  · intro r s hrs
    simpa [V] using hrs

/-! ## Rank of the vertex-edge incidence

The upper bound is the row-sum relation.  The lower bound uses the explicit
comb spanning tree: every vertex except `(0,0)` points to its parent by a
horizontal edge to its left, or, in column zero, by the vertical edge from the
previous row.  Subtype indices are ordered by the lexicographic order on
`Lex (TVertex L)`, so every parent occurs before its child.  The resulting
square incidence minor is upper triangular with diagonal one.
-/

/-- Source contract for `QecReproduction.tB_row_sum` with the stated hypotheses. -/
lemma tB_row_sum (L : Nat) [NeZero L] (e : TEdge L) :
    (∑ v : TVertex L, tB L v e) = 0 := by
  rcases e with ⟨r, c, b⟩
  cases b
  · simp [tB, Finset.sum_add_distrib, Finset.sum_ite_eq',
      CharTwo.add_self_eq_zero]
  · simp [tB, Finset.sum_add_distrib, Finset.sum_ite_eq',
      CharTwo.add_self_eq_zero]

/-- Source contract for `QecReproduction.tB_rows_dependent` with the stated hypotheses. -/
lemma tB_rows_dependent (L : Nat) [NeZero L] :
    ¬ LinearIndependent (ZMod 2) (tB L).row := by
  intro h
  have hrel : (∑ v : TVertex L, (1 : ZMod 2) • (tB L).row v) = 0 := by
    funext e
    simpa [Matrix.row] using tB_row_sum L e
  have hcoeff := (Fintype.linearIndependent_iff.mp h)
    (fun _ : TVertex L => (1 : ZMod 2)) hrel
  have h1 : (1 : ZMod 2) = 0 := hcoeff ((0, 0) : TVertex L)
  exact one_ne_zero h1

/-- Source contract for `QecReproduction.rank_tB_le` with the stated hypotheses. -/
theorem rank_tB_le (L : Nat) [NeZero L] :
    (tB L).rank ≤ L * L - 1 := by
  rw [Matrix.rank_eq_finrank_span_row]
  change Set.finrank (ZMod 2) (Set.range (tB L).row) ≤ L * L - 1
  have hnot : ¬ LinearIndependent (ZMod 2) (tB L).row := tB_rows_dependent L
  have hiff := linearIndependent_iff_card_eq_finrank_span
    (R := ZMod 2) (M := TEdge L → ZMod 2) (b := (tB L).row)
  have hneq : Set.finrank (ZMod 2) (Set.range (tB L).row) ≠
      Fintype.card (TVertex L) := by
    intro heq
    exact hnot (hiff.mpr heq.symm)
  have hle : Set.finrank (ZMod 2) (Set.range (tB L).row) ≤
      Fintype.card (TVertex L) := finrank_range_le_card _
  have hlt : Set.finrank (ZMod 2) (Set.range (tB L).row) <
      Fintype.card (TVertex L) := lt_of_le_of_ne hle hneq
  have hcard : Fintype.card (TVertex L) = L * L := by simp [TVertex]
  rw [hcard] at hlt
  omega

def tRoot {L : Nat} [NeZero L] : TVertex L :=
  ((0 : Fin L), (0 : Fin L))

def tRootLex {L : Nat} [NeZero L] : Lex (TVertex L) :=
  toLex (tRoot (L := L))

abbrev TNonroot (L : Nat) [NeZero L] :=
  {v : Lex (TVertex L) // v ≠ tRootLex (L := L)}

/-- Source contract for `QecReproduction.tNonroot_lt_iff` with the stated hypotheses. -/
lemma tNonroot_lt_iff (L : Nat) [NeZero L] (a b : TNonroot L) :
    a < b ↔ a.val < b.val := Iff.rfl

def tNonrootVertex {L : Nat} [NeZero L] (v : TNonroot L) : TVertex L :=
  ofLex v.val

def tParentOf {L : Nat} [NeZero L] (x : TVertex L) : TVertex L :=
  if x.2 = 0 then (x.1 - 1, (0 : Fin L)) else (x.1, x.2 - 1)

def tParent {L : Nat} [NeZero L] (v : TNonroot L) : TVertex L :=
  tParentOf (tNonrootVertex v)

def tParentLex {L : Nat} [NeZero L] (v : TNonroot L) : Lex (TVertex L) :=
  toLex (tParent v)

def tParentEdge {L : Nat} [NeZero L] (v : TNonroot L) : TEdge L :=
  let x := tNonrootVertex v
  if x.2 = 0 then V (x.1 - 1) (0 : Fin L) else H x.1 (x.2 - 1)

/-- Source contract for `QecReproduction.tParent_lt` with the stated hypotheses. -/
lemma tParent_lt (L : Nat) [NeZero L] (v : TNonroot L) :
    tParentLex v < v.val := by
  let x := tNonrootVertex v
  have hx : toLex x = v.val := by simp [x, tNonrootVertex]
  by_cases h : x.2 = 0
  · have hr : x.1 ≠ 0 := by
      intro hr
      apply v.property
      rw [← hx]
      have hxroot : x = tRoot := by
        ext <;> simp [tRoot, hr, h]
      simpa [tRootLex] using congrArg toLex hxroot
    simp [tParentLex, tParent, tParentOf, x, h]
    rw [← hx]
    rw [Prod.Lex.toLex_lt_toLex]
    left
    change (x.1 - 1).val < x.1.val
    have hpos : 0 < x.1.val := Fin.pos_iff_ne_zero.mpr hr
    rw [Fin.val_sub_one_of_ne_zero hr]
    omega
  · simp [tParentLex, tParent, tParentOf, x, h]
    rw [← hx]
    rw [Prod.Lex.toLex_lt_toLex]
    right
    constructor
    · rfl
    · change (x.2 - 1).val < x.2.val
      have hpos : 0 < x.2.val := Fin.pos_iff_ne_zero.mpr h
      rw [Fin.val_sub_one_of_ne_zero h]
      exact Nat.sub_one_lt_of_lt hpos

/-- Source contract for `QecReproduction.tParent_ne_self` with the stated hypotheses. -/
lemma tParent_ne_self (L : Nat) [NeZero L] (v : TNonroot L) :
    tParent v ≠ tNonrootVertex v := by
  intro heq
  have h := tParent_lt (L := L) v
  have hx : toLex (tNonrootVertex v) = v.val := by simp [tNonrootVertex]
  have h' : tParentLex v = v.val := by
    simp [tParentLex, heq, hx]
  rw [h'] at h
  exact (lt_irrefl _) h

/-- Source contract for `QecReproduction.tB_parentEdge_eq` with the stated hypotheses. -/
lemma tB_parentEdge_eq (L : Nat) [NeZero L] (v : TNonroot L) (i : TVertex L) :
    tB L i (tParentEdge v) =
      (if i = tParent v then 1 else 0) +
      (if i = tNonrootVertex v then 1 else 0) := by
  let x := tNonrootVertex v
  change tB L i (if x.2 = 0 then V (x.1 - 1) (0 : Fin L) else H x.1 (x.2 - 1)) =
    (if i = (if x.2 = 0 then (x.1 - 1, (0 : Fin L)) else (x.1, x.2 - 1)) then 1 else 0) +
      (if i = x then 1 else 0)
  by_cases hc : x.2 = 0
  · have hr : x.1 ≠ 0 := by
      intro hr
      apply v.property
      have hx : toLex x = v.val := by simp [x, tNonrootVertex]
      rw [← hx]
      have hxroot : x = tRoot := by
        ext <;> simp [tRoot, hr, hc]
      simpa [tRootLex] using congrArg toLex hxroot
    have hr1 : (x.1 - 1) + 1 = x.1 := by
      ext
      simp
    simp [tB, V, tNext, x, hc, hr1]
    change (if i = (x.1, (0 : Fin L)) then 1 else 0) = if i = x then 1 else 0
    have hx0 : x = (x.1, (0 : Fin L)) := by
      ext <;> simp [hc]
    rw [hx0]
  · have hc1 : (x.2 - 1) + 1 = x.2 := by
      ext
      simp
    simp [tB, H, tNext, x, hc, hc1]

def tCombMatrix (L : Nat) [NeZero L] :
    Matrix (TNonroot L) (TNonroot L) (ZMod 2) :=
  fun i j => tB L (tNonrootVertex i) (tParentEdge j)

/-- Source contract for `QecReproduction.tCombMatrix_diag` with the stated hypotheses. -/
lemma tCombMatrix_diag (L : Nat) [NeZero L] (v : TNonroot L) :
    tCombMatrix L v v = 1 := by
  rw [tCombMatrix, tB_parentEdge_eq]
  have hne : tNonrootVertex v ≠ tParent v := (tParent_ne_self (L := L) v).symm
  simp [hne]

/-- Source contract for `QecReproduction.tCombMatrix_of_lt` with the stated hypotheses. -/
lemma tCombMatrix_of_lt (L : Nat) [NeZero L] (i j : TNonroot L)
    (hji : j < i) : tCombMatrix L i j = 0 := by
  rw [tCombMatrix, tB_parentEdge_eq]
  have hnot1 : tNonrootVertex i ≠ tParent j := by
    intro h
    have h' : i.val = tParentLex j := by
      have := congrArg toLex h
      simpa [tNonrootVertex, tParentLex] using this
    have hltij : i < j := by
      rw [tNonroot_lt_iff, h']
      exact tParent_lt (L := L) j
    exact (not_lt_of_ge hji.le) hltij
  have hnot2 : tNonrootVertex i ≠ tNonrootVertex j := by
    intro h
    have hij : i = j := by
      apply Subtype.ext
      have := congrArg toLex h
      simpa [tNonrootVertex] using this
    subst i
    exact (lt_irrefl j) hji
  simp [hnot1, hnot2]

/-- Source contract for `QecReproduction.tCombMatrix_blockTriangular` with the stated hypotheses. -/
lemma tCombMatrix_blockTriangular (L : Nat) [NeZero L] :
    (tCombMatrix L).BlockTriangular id := by
  intro i j hji
  exact tCombMatrix_of_lt (L := L) i j hji

/-- Source contract for `QecReproduction.tCombMatrix_det` with the stated hypotheses. -/
lemma tCombMatrix_det (L : Nat) [NeZero L] :
    (tCombMatrix L).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [tCombMatrix_diag]
  · exact tCombMatrix_blockTriangular L

/-- Source contract for `QecReproduction.tCombMatrix_rank` with the stated hypotheses. -/
lemma tCombMatrix_rank (L : Nat) [NeZero L] :
    (tCombMatrix L).rank = Fintype.card (TNonroot L) := by
  have hdet : (tCombMatrix L).det ≠ 0 := by
    rw [tCombMatrix_det]
    exact one_ne_zero
  have hli : LinearIndependent (ZMod 2) (tCombMatrix L).row :=
    Matrix.linearIndependent_rows_of_det_ne_zero hdet
  rw [Matrix.rank_eq_finrank_span_row]
  rw [finrank_span_eq_card hli]

/-- Source contract for `QecReproduction.card_tNonroot` with the stated hypotheses. -/
lemma card_tNonroot (L : Nat) [NeZero L] :
    Fintype.card (TNonroot L) = L * L - 1 := by
  rw [Fintype.card_subtype_compl
    (fun v : Lex (TVertex L) => v = tRootLex (L := L))]
  rw [Fintype.card_subtype_eq]
  simp [TVertex]

/-- Source contract for `QecReproduction.rank_tB_ge` with the stated hypotheses. -/
theorem rank_tB_ge (L : Nat) [NeZero L] :
    L * L - 1 ≤ (tB L).rank := by
  have hle : (tCombMatrix L).rank ≤ (tB L).rank := by
    have heq : tCombMatrix L = (tB L).submatrix
        (tNonrootVertex (L := L)) (tParentEdge (L := L)) := by
      funext i j
      rfl
    rw [heq]
    exact Matrix.rank_submatrix_le (tB L)
      (tNonrootVertex (L := L)) (tParentEdge (L := L))
  rw [tCombMatrix_rank, card_tNonroot] at hle
  exact hle

/-- Source contract for `QecReproduction.rank_tB_eq` with the stated hypotheses. -/
theorem rank_tB_eq (L : Nat) [NeZero L] :
    (tB L).rank = L * L - 1 :=
  le_antisymm (rank_tB_le L) (rank_tB_ge L)

/-- Source contract for `QecReproduction.rank_tB_eq_sq` with the stated hypotheses. -/
theorem rank_tB_eq_sq (L : Nat) [NeZero L] :
    (tB L).rank = L ^ 2 - 1 := by
  simpa [pow_two] using rank_tB_eq L

/-! ## Winding rows and the kernel dimension -/

/-- Source contract for `QecReproduction.tW_rows_linearIndependent` with the stated hypotheses. -/
lemma tW_rows_linearIndependent (L : Nat) [NeZero L] :
    LinearIndependent (ZMod 2) (tW L).row := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hH := congr_fun hc (H (0 : Fin L) (0 : Fin L))
  have hV := congr_fun hc (V (0 : Fin L) (0 : Fin L))
  simp [Matrix.row, tW, H, V, Fin.sum_univ_two] at hH hV
  intro i
  fin_cases i
  · simpa using hH
  · simpa using hV

/-- Source contract for `QecReproduction.rank_tW_eq_two` with the stated hypotheses. -/
theorem rank_tW_eq_two (L : Nat) [NeZero L] :
    (tW L).rank = 2 := by
  rw [Matrix.rank_eq_finrank_span_row]
  rw [finrank_span_eq_card (tW_rows_linearIndependent L)]
  simp

/-- Kernel dimension of the vertex-edge incidence map, by rank-nullity. -/
theorem finrank_ker_tB (L : Nat) [NeZero L] :
    Module.finrank (ZMod 2) (LinearMap.ker (tB L).mulVecLin) = L * L + 1 := by
  have h := LinearMap.finrank_range_add_finrank_ker (tB L).mulVecLin
  have hrank : (tB L).rank = L * L - 1 := rank_tB_eq L
  have hdom : Module.finrank (ZMod 2) (TEdge L → ZMod 2) = 2 * (L * L) := by
    simp [TEdge]
    ring
  rw [hdom, ← Matrix.rank, hrank] at h
  set M : Nat := L * L
  change M - 1 + Module.finrank (ZMod 2) ↥(tB L).mulVecLin.ker = 2 * M at h
  change Module.finrank (ZMod 2) ↥(tB L).mulVecLin.ker = M + 1
  have hM : 1 ≤ M := by
    subst M
    have hL : 1 ≤ L := NeZero.one_le
    nlinarith
  omega


end QecReproduction

namespace QecReproduction

/-- Source contract for `QecReproduction.tNext_eq_iff` with the stated hypotheses. -/
lemma tNext_eq_iff (L : Nat) [NeZero L] (x y : Fin L) :
    tNext x = y ↔ x = tPrev y := by
  simpa [tNext, tPrev] using
    (show x + 1 = y ↔ x = y - 1 from by
      constructor
      · intro h
        calc
          x = (x + 1) - 1 := by ext; simp
          _ = y - 1 := by rw [h]
      · intro h
        calc
          x + 1 = (y - 1) + 1 := by rw [h]
          _ = y := by ext; simp)

/-- Source contract for `QecReproduction.eq_tNext_iff` with the stated hypotheses. -/
lemma eq_tNext_iff (L : Nat) [NeZero L] (x y : Fin L) :
    y = tNext x ↔ tPrev y = x := by
  simpa [tNext, tPrev] using
    (show y = x + 1 ↔ y - 1 = x from by
      constructor
      · intro h
        calc
          y - 1 = (x + 1) - 1 := by rw [h]
          _ = x := by ext; simp
      · intro h
        calc
          y = (y - 1) + 1 := by ext; simp
          _ = x + 1 := by rw [h])

/-- Source contract for `QecReproduction.tF_H_apply` with the stated hypotheses. -/
lemma tF_H_apply (L : Nat) [NeZero L] (f : TVertex L) (r c : Fin L) :
    tF L f (H r c) =
      (if f = (r, c) then 1 else 0) +
      (if f = (tPrev r, c) then 1 else 0) := by
  rcases f with ⟨x, y⟩
  have h1 : (r = x ∧ c = y) ↔ (x = r ∧ y = c) := by tauto
  have h2 : (tPrev r = x ∧ c = y) ↔ (x = tPrev r ∧ y = c) := by tauto
  simp [tF, H, V, eq_tNext_iff, h1, h2]

/-- Source contract for `QecReproduction.tF_V_apply` with the stated hypotheses. -/
lemma tF_V_apply (L : Nat) [NeZero L] (f : TVertex L) (r c : Fin L) :
    tF L f (V r c) =
      (if f = (r, c) then 1 else 0) +
      (if f = (r, tPrev c) then 1 else 0) := by
  rcases f with ⟨x, y⟩
  have h1 : (r = x ∧ c = y) ↔ (x = r ∧ y = c) := by tauto
  have h2 : (r = x ∧ tPrev c = y) ↔ (x = r ∧ y = tPrev c) := by tauto
  simp [tF, H, V, eq_tNext_iff, h1, h2]

end QecReproduction

namespace QecReproduction

/-- Source contract for `QecReproduction.sum_ite_one` with the stated hypotheses. -/
lemma sum_ite_one {L : Nat} (a : TVertex L) :
    (∑ f : TVertex L, (if f = a then (1 : ZMod 2) else 0)) = 1 := by
  rw [Finset.sum_ite_eq']
  simp

/-- Source contract for `QecReproduction.sum_fin_ite_one` with the stated hypotheses. -/
lemma sum_fin_ite_one {L : Nat} (a : Fin L) :
    (∑ r : Fin L, (if r = a then (1 : ZMod 2) else 0)) = 1 := by
  rw [Finset.sum_ite_eq']
  simp

/-- Source contract for `QecReproduction.tF_row_sum` with the stated hypotheses. -/
lemma tF_row_sum (L : Nat) [NeZero L] (e : TEdge L) :
    (∑ f : TVertex L, tF L f e) = 0 := by
  rcases e with ⟨r, c, b⟩
  cases b
  · change (∑ f : TVertex L, tF L f (H r c)) = 0
    simp only [tF_H_apply]
    rw [Finset.sum_add_distrib]
    rw [sum_ite_one (r, c), sum_ite_one (tPrev r, c)]
    exact CharTwo.add_self_eq_zero (1 : ZMod 2)
  · change (∑ f : TVertex L, tF L f (V r c)) = 0
    simp only [tF_V_apply]
    rw [Finset.sum_add_distrib]
    rw [sum_ite_one (r, c), sum_ite_one (r, tPrev c)]
    exact CharTwo.add_self_eq_zero (1 : ZMod 2)

end QecReproduction


namespace QecReproduction

/-- Source contract for `QecReproduction.tF_rows_dependent` with the stated hypotheses. -/
lemma tF_rows_dependent (L : Nat) [NeZero L] :
    ¬ LinearIndependent (ZMod 2) (tF L).row := by
  intro h
  have hrel : (∑ f : TVertex L, (1 : ZMod 2) • (tF L).row f) = 0 := by
    funext e
    simpa [Matrix.row] using tF_row_sum L e
  have hcoeff := (Fintype.linearIndependent_iff.mp h)
    (fun _ : TVertex L => (1 : ZMod 2)) hrel
  have h1 : (1 : ZMod 2) = 0 := hcoeff ((0, 0) : TVertex L)
  exact one_ne_zero h1

/-- Source contract for `QecReproduction.rank_tF_le` with the stated hypotheses. -/
theorem rank_tF_le (L : Nat) [NeZero L] :
    (tF L).rank ≤ L * L - 1 := by
  rw [Matrix.rank_eq_finrank_span_row]
  change Set.finrank (ZMod 2) (Set.range (tF L).row) ≤ L * L - 1
  have hnot : ¬ LinearIndependent (ZMod 2) (tF L).row := tF_rows_dependent L
  have hiff := linearIndependent_iff_card_eq_finrank_span
    (R := ZMod 2) (M := TEdge L → ZMod 2) (b := (tF L).row)
  have hneq : Set.finrank (ZMod 2) (Set.range (tF L).row) ≠
      Fintype.card (TVertex L) := by
    intro heq
    exact hnot (hiff.mpr heq.symm)
  have hle : Set.finrank (ZMod 2) (Set.range (tF L).row) ≤
      Fintype.card (TVertex L) := finrank_range_le_card _
  have hlt : Set.finrank (ZMod 2) (Set.range (tF L).row) <
      Fintype.card (TVertex L) := lt_of_le_of_ne hle hneq
  have hcard : Fintype.card (TVertex L) = L * L := by simp [TVertex]
  rw [hcard] at hlt
  omega

end QecReproduction

namespace QecReproduction

def tParentEdgeF {L : Nat} [NeZero L] (v : TNonroot L) : TEdge L :=
  let x := tNonrootVertex v
  if x.2 = 0 then H x.1 (0 : Fin L) else V x.1 x.2

/-- Source contract for `QecReproduction.tF_parentEdge_eq` with the stated hypotheses. -/
lemma tF_parentEdge_eq (L : Nat) [NeZero L] (v : TNonroot L) (i : TVertex L) :
    tF L i (tParentEdgeF v) =
      (if i = tParent v then 1 else 0) +
      (if i = tNonrootVertex v then 1 else 0) := by
  let x := tNonrootVertex v
  change tF L i (if x.2 = 0 then H x.1 (0 : Fin L) else V x.1 x.2) =
    (if i = (if x.2 = 0 then (x.1 - 1, (0 : Fin L)) else (x.1, x.2 - 1)) then 1 else 0) +
      (if i = x then 1 else 0)
  by_cases hc : x.2 = 0
  · simp [tF_H_apply, hc, tPrev, x]
    change ((if i = (x.1, (0 : Fin L)) then 1 else 0) +
        (if i = (x.1 - 1, (0 : Fin L)) then 1 else 0)) =
      ((if i = (x.1 - 1, (0 : Fin L)) then 1 else 0) +
        (if i = x then 1 else 0))
    have hx0 : x = (x.1, (0 : Fin L)) := by
      ext <;> simp [hc]
    rw [hx0]
    rw [add_comm]
  · simp [tF_V_apply, hc, tPrev, x]
    change ((if i = x then 1 else 0) +
        (if i = (x.1, x.2 - 1) then 1 else 0)) =
      ((if i = (x.1, x.2 - 1) then 1 else 0) +
        (if i = x then 1 else 0))
    rw [add_comm]

end QecReproduction

namespace QecReproduction

def tFaceCombMatrix (L : Nat) [NeZero L] :
    Matrix (TNonroot L) (TNonroot L) (ZMod 2) :=
  fun i j => tF L (tNonrootVertex i) (tParentEdgeF j)

/-- Source contract for `QecReproduction.tFaceCombMatrix_diag` with the stated hypotheses. -/
lemma tFaceCombMatrix_diag (L : Nat) [NeZero L] (v : TNonroot L) :
    tFaceCombMatrix L v v = 1 := by
  rw [tFaceCombMatrix, tF_parentEdge_eq]
  have hne : tNonrootVertex v ≠ tParent v := (tParent_ne_self (L := L) v).symm
  simp [hne]

/-- Source contract for `QecReproduction.tFaceCombMatrix_of_lt` with the stated hypotheses. -/
lemma tFaceCombMatrix_of_lt (L : Nat) [NeZero L] (i j : TNonroot L)
    (hji : j < i) : tFaceCombMatrix L i j = 0 := by
  rw [tFaceCombMatrix, tF_parentEdge_eq]
  have hnot1 : tNonrootVertex i ≠ tParent j := by
    intro h
    have h' : i.val = tParentLex j := by
      have := congrArg toLex h
      simpa [tNonrootVertex, tParentLex] using this
    have hltij : i < j := by
      rw [tNonroot_lt_iff, h']
      exact tParent_lt (L := L) j
    exact (not_lt_of_ge hji.le) hltij
  have hnot2 : tNonrootVertex i ≠ tNonrootVertex j := by
    intro h
    have hij : i = j := by
      apply Subtype.ext
      have := congrArg toLex h
      simpa [tNonrootVertex] using this
    subst i
    exact (lt_irrefl j) hji
  simp [hnot1, hnot2]

/-- Source contract for `QecReproduction.tFaceCombMatrix_blockTriangular` with the stated hypotheses. -/
lemma tFaceCombMatrix_blockTriangular (L : Nat) [NeZero L] :
    (tFaceCombMatrix L).BlockTriangular id := by
  intro i j hji
  exact tFaceCombMatrix_of_lt (L := L) i j hji

/-- Source contract for `QecReproduction.tFaceCombMatrix_det` with the stated hypotheses. -/
lemma tFaceCombMatrix_det (L : Nat) [NeZero L] :
    (tFaceCombMatrix L).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [tFaceCombMatrix_diag]
  · exact tFaceCombMatrix_blockTriangular L

/-- Source contract for `QecReproduction.tFaceCombMatrix_rank` with the stated hypotheses. -/
lemma tFaceCombMatrix_rank (L : Nat) [NeZero L] :
    (tFaceCombMatrix L).rank = Fintype.card (TNonroot L) := by
  have hdet : (tFaceCombMatrix L).det ≠ 0 := by
    rw [tFaceCombMatrix_det]
    exact one_ne_zero
  have hli : LinearIndependent (ZMod 2) (tFaceCombMatrix L).row :=
    Matrix.linearIndependent_rows_of_det_ne_zero hdet
  rw [Matrix.rank_eq_finrank_span_row]
  rw [finrank_span_eq_card hli]

/-- Source contract for `QecReproduction.rank_tF_ge` with the stated hypotheses. -/
theorem rank_tF_ge (L : Nat) [NeZero L] :
    L * L - 1 ≤ (tF L).rank := by
  have hle : (tFaceCombMatrix L).rank ≤ (tF L).rank := by
    have heq : tFaceCombMatrix L = (tF L).submatrix
        (tNonrootVertex (L := L)) (tParentEdgeF (L := L)) := by
      funext i j
      rfl
    rw [heq]
    exact Matrix.rank_submatrix_le (tF L)
      (tNonrootVertex (L := L)) (tParentEdgeF (L := L))
  rw [tFaceCombMatrix_rank, card_tNonroot] at hle
  exact hle

/-- Source contract for `QecReproduction.rank_tF_eq` with the stated hypotheses. -/
theorem rank_tF_eq (L : Nat) [NeZero L] :
    (tF L).rank = L * L - 1 :=
  le_antisymm (rank_tF_le L) (rank_tF_ge L)

end QecReproduction

namespace QecReproduction

/-- Source contract for `QecReproduction.tF_row_isCycle` with the stated hypotheses. -/
lemma tF_row_isCycle (L : Nat) [NeZero L] (f : TVertex L) :
    IsXCycle (tF L f) := by
  intro r c
  simp [cycleEq, tF_H_apply, tF_V_apply, tPrev]
  ring_nf
  have h2 : (2 : ZMod 2) = 0 := by
    decide
  simp [h2]

end QecReproduction

namespace QecReproduction

/-- Source contract for `QecReproduction.tPrev_eq_tNext` with the stated hypotheses. -/
lemma tPrev_eq_tNext (L : Nat) [NeZero L] (x y : Fin L) :
    y = tPrev x ↔ x = tNext y := by
  simpa [tPrev, tNext] using
    (show y = x - 1 ↔ x = y + 1 from by
      constructor
      · intro h
        calc
          x = (x - 1) + 1 := by ext; simp
          _ = y + 1 := by rw [← h]
      · intro h
        calc
          y = (y + 1) - 1 := by ext; simp
          _ = x - 1 := by rw [← h])

/-- Source contract for `QecReproduction.sum_if_pair_fst` with the stated hypotheses. -/
lemma sum_if_pair_fst (L : Nat) [_neZeroL : NeZero L] (a b c : Fin L) :
    (∑ r : Fin L, (if (a, b) = (r, c) then (1 : ZMod 2) else 0)) =
      if b = c then 1 else 0 := by
  by_cases hbc : b = c
  · subst c
    rw [show (∑ r : Fin L, (if (a, b) = (r, b) then (1 : ZMod 2) else 0)) =
        ∑ r : Fin L, (if r = a then (1 : ZMod 2) else 0) by
      apply Finset.sum_congr rfl
      intro r _
      simp [Prod.ext_iff, eq_comm]]
    rw [ite_eq_left rfl]
    exact sum_fin_ite_one a
  · have hzero : ∀ r : Fin L,
        (if (a, b) = (r, c) then (1 : ZMod 2) else 0) = 0 := by
      intro r
      simp [hbc]
    rw [Finset.sum_eq_zero (fun r _ => hzero r)]
    simp [hbc]

/-- Source contract for `QecReproduction.tF_colParity` with the stated hypotheses. -/
lemma tF_colParity (L : Nat) [NeZero L] (f : TVertex L) (c : Fin L) :
    toricGeneralWinding_colParity (tF L f) c = 0 := by
  rcases f with ⟨a, b⟩
  rw [toricGeneralWinding_colParity]
  simp only [tF_H_apply]
  rw [Finset.sum_add_distrib]
  have h1 : (∑ r : Fin L,
      (if (a, b) = (r, c) then (1 : ZMod 2) else 0)) =
      if b = c then 1 else 0 := sum_if_pair_fst L a b c
  have h2 : (∑ r : Fin L,
      (if (a, b) = (tPrev r, c) then (1 : ZMod 2) else 0)) =
      if b = c then 1 else 0 := by
    have hshift : (∑ r : Fin L,
        (if (a, b) = (tPrev r, c) then (1 : ZMod 2) else 0)) =
        ∑ r : Fin L, (if (a, b) = (r, c) then (1 : ZMod 2) else 0) := by
      simpa [tPrev] using
        (sum_shift_pred (L := L)
          (fun r => if (a, b) = (r, c) then (1 : ZMod 2) else 0))
    exact hshift.trans h1
  rw [h1, h2]
  by_cases hbc : b = c
  · simp [hbc]
    exact CharTwo.add_self_eq_zero (1 : ZMod 2)
  · simp [hbc]

end QecReproduction

namespace QecReproduction

/-- Source contract for `QecReproduction.sum_if_pair_snd` with the stated hypotheses. -/
lemma sum_if_pair_snd (L : Nat) [_neZeroL : NeZero L] (a b r : Fin L) :
    (∑ c : Fin L, (if (a, b) = (r, c) then (1 : ZMod 2) else 0)) =
      if a = r then 1 else 0 := by
  by_cases har : a = r
  · subst r
    rw [show (∑ c : Fin L, (if (a, b) = (a, c) then (1 : ZMod 2) else 0)) =
        ∑ c : Fin L, (if c = b then (1 : ZMod 2) else 0) by
      apply Finset.sum_congr rfl
      intro c _
      simp [Prod.ext_iff, eq_comm]]
    rw [ite_eq_left rfl]
    exact sum_fin_ite_one b
  · have hzero : ∀ c : Fin L,
        (if (a, b) = (r, c) then (1 : ZMod 2) else 0) = 0 := by
      intro c
      simp [har]
    rw [Finset.sum_eq_zero (fun c _ => hzero c)]
    simp [har]

/-- Source contract for `QecReproduction.tF_rowParity` with the stated hypotheses. -/
lemma tF_rowParity (L : Nat) [NeZero L] (f : TVertex L) (r : Fin L) :
    toricGeneralWinding_rowParity (tF L f) r = 0 := by
  rcases f with ⟨a, b⟩
  rw [toricGeneralWinding_rowParity]
  simp only [tF_V_apply]
  rw [Finset.sum_add_distrib]
  have h1 : (∑ c : Fin L,
      (if (a, b) = (r, c) then (1 : ZMod 2) else 0)) =
      if a = r then 1 else 0 := sum_if_pair_snd L a b r
  have h2 : (∑ c : Fin L,
      (if (a, b) = (r, tPrev c) then (1 : ZMod 2) else 0)) =
      if a = r then 1 else 0 := by
    have hshift : (∑ c : Fin L,
        (if (a, b) = (r, tPrev c) then (1 : ZMod 2) else 0)) =
        ∑ c : Fin L, (if (a, b) = (r, c) then (1 : ZMod 2) else 0) := by
      simpa [tPrev] using
        (sum_shift_pred (L := L)
          (fun c => if (a, b) = (r, c) then (1 : ZMod 2) else 0))
    exact hshift.trans h1
  rw [h1, h2]
  by_cases har : a = r
  · simp [har]
    exact CharTwo.add_self_eq_zero (1 : ZMod 2)
  · simp [har]

end QecReproduction

namespace QecReproduction

/-- Source contract for `QecReproduction.winding_tF` with the stated hypotheses. -/
lemma winding_tF (L : Nat) [NeZero L] (f : TVertex L) :
    winding (tF L f) = (0, 0) := by
  simp [winding, tF_colParity, tF_rowParity]

def tCycleLin (L : Nat) [NeZero L] :
    (TEdge L → ZMod 2) →ₗ[ZMod 2] (TVertex L → ZMod 2) where
  toFun Z v := cycleEq Z v.1 v.2
  map_add' := by
    intro x y
    funext v
    simp [cycleEq, add_comm, add_left_comm, add_assoc]
  map_smul' := by
    intro c x
    funext v
    simp [cycleEq, mul_add]

/-- Source contract for `QecReproduction.sub_one_eq_iff_add_one` with the stated hypotheses. -/
lemma sub_one_eq_iff_add_one (L : Nat) [NeZero L] (x y : Fin L) :
    x - 1 = y ↔ x = y + 1 := by
  constructor
  · intro h
    calc
      x = (x - 1) + 1 := by ext; simp
      _ = y + 1 := by rw [h]
  · intro h
    calc
      x - 1 = (y + 1) - 1 := by rw [h]
      _ = y := by ext; simp

/-- Source contract for `QecReproduction.tCycleLin_basis` with the stated hypotheses. -/
lemma tCycleLin_basis (L : Nat) [NeZero L] (e : TEdge L) :
    tCycleLin L (Pi.single e (1 : ZMod 2)) = (tB L).col e := by
  funext v
  rcases e with ⟨a, b, hb⟩
  rcases v with ⟨s, d⟩
  cases hb <;>
    simp [tCycleLin, cycleEq, tB, H, V, Pi.single_apply, tNext,
      sub_one_eq_iff_add_one, and_comm]

end QecReproduction

namespace QecReproduction

/-- Source contract for `QecReproduction.tCycleLin_eq_tB_mulVecLin` with the stated hypotheses. -/
lemma tCycleLin_eq_tB_mulVecLin (L : Nat) [NeZero L] :
    tCycleLin L = (tB L).mulVecLin := by
  apply (Pi.basisFun (ZMod 2) (TEdge L)).ext
  intro e
  rw [Pi.basisFun_apply, Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
  exact tCycleLin_basis L e

/-- Source contract for `QecReproduction.tB_mulVec_apply` with the stated hypotheses. -/
lemma tB_mulVec_apply (L : Nat) [NeZero L] (Z : TEdge L → ZMod 2)
    (v : TVertex L) :
    (tB L *ᵥ Z) v = cycleEq Z v.1 v.2 := by
  have h := congr_fun (congrArg DFunLike.coe (tCycleLin_eq_tB_mulVecLin L)) Z
  -- maybe
  simpa [tCycleLin, Matrix.mulVecLin_apply] using (congr_fun h v).symm

end QecReproduction

namespace QecReproduction



end QecReproduction

namespace QecReproduction

def tWindingLin (L : Nat) [NeZero L] :
    (TEdge L → ZMod 2) →ₗ[ZMod 2] (ZMod 2 × ZMod 2) where
  toFun Z := winding Z
  map_add' := by
    intro x y
    ext <;> simp [winding, toricGeneralWinding_colParity, toricGeneralWinding_rowParity, Finset.sum_add_distrib]
  map_smul' := by
    intro c x
    ext <;> simp [winding, toricGeneralWinding_colParity, toricGeneralWinding_rowParity, Finset.mul_sum]

end QecReproduction

namespace QecReproduction

def tBKernel (L : Nat) [NeZero L] : Submodule (ZMod 2) (TEdge L → ZMod 2) :=
  LinearMap.ker (tB L).mulVecLin

def tFaceSpan (L : Nat) [NeZero L] : Submodule (ZMod 2) (TEdge L → ZMod 2) :=
  Submodule.span (ZMod 2) (Set.range (tF L).row)

/-- Source contract for `QecReproduction.tF_row_mem_tBKernel` with the stated hypotheses. -/
lemma tF_row_mem_tBKernel (L : Nat) [NeZero L] (f : TVertex L) :
    (tF L).row f ∈ tBKernel L := by
  rw [tBKernel, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  funext v
  rw [tB_mulVec_apply]
  exact tF_row_isCycle L f v.1 v.2

/-- Source contract for `QecReproduction.hLoop_mem_tBKernel` with the stated hypotheses. -/
lemma hLoop_mem_tBKernel (L : Nat) [NeZero L] (r : Fin L) :
    hLoop L r ∈ tBKernel L := by
  rw [tBKernel, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  funext v
  rw [tB_mulVec_apply]
  exact isXCycle_hLoop L r v.1 v.2

/-- Source contract for `QecReproduction.vLoop_mem_tBKernel` with the stated hypotheses. -/
lemma vLoop_mem_tBKernel (L : Nat) [NeZero L] (c : Fin L) :
    vLoop L c ∈ tBKernel L := by
  rw [tBKernel, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  funext v
  rw [tB_mulVec_apply]
  exact isXCycle_vLoop L c v.1 v.2

def tZeroWindingKernel (L : Nat) [NeZero L] :
    Submodule (ZMod 2) (TEdge L → ZMod 2) :=
  tBKernel L ⊓ LinearMap.ker (tWindingLin L)

/-- Source contract for `QecReproduction.tFaceSpan_le_tZeroWindingKernel` with the stated hypotheses. -/
lemma tFaceSpan_le_tZeroWindingKernel (L : Nat) [NeZero L] :
    tFaceSpan L ≤ tZeroWindingKernel L := by
  rw [tFaceSpan, Submodule.span_le]
  rintro Z ⟨f, rfl⟩
  constructor
  · exact tF_row_mem_tBKernel L f
  · change tWindingLin L ((tF L).row f) = 0
    exact winding_tF L f

end QecReproduction

namespace QecReproduction

def tWRestrict (L : Nat) [NeZero L] :
    (tBKernel L) →ₗ[ZMod 2] (ZMod 2 × ZMod 2) :=
  (tWindingLin L).domRestrict (tBKernel L)

/-- Source contract for `QecReproduction.tWindingLin_hLoop` with the stated hypotheses. -/
lemma tWindingLin_hLoop (L : Nat) [NeZero L] (r : Fin L) :
    tWindingLin L (hLoop L r) = (1, 0) := winding_hLoop L r

/-- Source contract for `QecReproduction.tWindingLin_vLoop` with the stated hypotheses. -/
lemma tWindingLin_vLoop (L : Nat) [NeZero L] (c : Fin L) :
    tWindingLin L (vLoop L c) = (0, 1) := winding_vLoop L c

/-- Source contract for `QecReproduction.tWRestrict_hLoop` with the stated hypotheses. -/
lemma tWRestrict_hLoop (L : Nat) [NeZero L] (r : Fin L) :
    tWRestrict L ⟨hLoop L r, hLoop_mem_tBKernel L r⟩ = (1, 0) := by
  change tWindingLin L (hLoop L r) = (1, 0)
  exact winding_hLoop L r

/-- Source contract for `QecReproduction.tWRestrict_vLoop` with the stated hypotheses. -/
lemma tWRestrict_vLoop (L : Nat) [NeZero L] (c : Fin L) :
    tWRestrict L ⟨vLoop L c, vLoop_mem_tBKernel L c⟩ = (0, 1) := by
  change tWindingLin L (vLoop L c) = (0, 1)
  exact winding_vLoop L c

/-- Source contract for `QecReproduction.tWRestrict_surjective` with the stated hypotheses. -/
lemma tWRestrict_surjective (L : Nat) [NeZero L] :
    Function.Surjective (tWRestrict L) := by
  intro p
  let z : TEdge L → ZMod 2 :=
    p.1 • hLoop L (0 : Fin L) + p.2 • vLoop L (0 : Fin L)
  have hz : z ∈ tBKernel L := by
    exact (tBKernel L).add_mem
      ((tBKernel L).smul_mem p.1 (hLoop_mem_tBKernel L 0))
      ((tBKernel L).smul_mem p.2 (vLoop_mem_tBKernel L 0))
  refine ⟨⟨z, hz⟩, ?_⟩
  change tWindingLin L z = p
  simp [z, map_add, map_smul, tWindingLin_hLoop, tWindingLin_vLoop]

end QecReproduction

namespace QecReproduction

def tKWEquiv (L : Nat) [NeZero L] :
    (tWRestrict L).ker ≃ₗ[ZMod 2] tZeroWindingKernel L where
  toFun x := ⟨x.1.1, x.1.2, by
    change tWindingLin L x.1.1 = 0
    exact x.2⟩
  invFun x := ⟨⟨x.1, x.2.1⟩, by
    change tWindingLin L x.1 = 0
    exact x.2.2⟩
  left_inv x := by
    ext; rfl
  right_inv x := by
    ext; rfl
  map_add' x y := by
    ext; rfl
  map_smul' c x := by
    ext; rfl

/-- Source contract for `QecReproduction.finrank_tZeroWindingKernel` with the stated hypotheses. -/
lemma finrank_tZeroWindingKernel (L : Nat) [NeZero L] :
    Module.finrank (ZMod 2) (tZeroWindingKernel L) = L * L - 1 := by
  rw [← (tKWEquiv L).finrank_eq]
  have hk : Module.finrank (ZMod 2) (tBKernel L) = L * L + 1 :=
    finrank_ker_tB L
  have hsurj : Function.Surjective (tWRestrict L) := tWRestrict_surjective L
  have hrange : (tWRestrict L).range = ⊤ :=
    LinearMap.range_eq_top_of_surjective _ hsurj
  have hrank : Module.finrank (ZMod 2) (tWRestrict L).range = 2 := by
    rw [hrange]
    simp
  have h := LinearMap.finrank_range_add_finrank_ker (tWRestrict L)
  rw [hrank, hk] at h
  -- h : 2 + ker = L*L+1
  omega

end QecReproduction

namespace QecReproduction

/-- Source contract for `QecReproduction.finrank_tFaceSpan` with the stated hypotheses. -/
lemma finrank_tFaceSpan (L : Nat) [NeZero L] :
    Module.finrank (ZMod 2) (tFaceSpan L) = L * L - 1 := by
  rw [tFaceSpan, ← Matrix.rank_eq_finrank_span_row]
  exact rank_tF_eq L

/-- Source contract for `QecReproduction.tZeroWindingKernel_eq_faceSpan` with the stated hypotheses. -/
theorem tZeroWindingKernel_eq_faceSpan (L : Nat) [NeZero L] :
    tZeroWindingKernel L = tFaceSpan L := by
  exact (Submodule.eq_of_le_of_finrank_eq
    (tFaceSpan_le_tZeroWindingKernel L) (by
      rw [finrank_tFaceSpan, finrank_tZeroWindingKernel])).symm

/-- Source contract for `QecReproduction.zero_winding_cycle_mem_faceSpan` with the stated hypotheses. -/
theorem zero_winding_cycle_mem_faceSpan (L : Nat) [NeZero L]
    (Z : TEdge L → ZMod 2) (hZ : IsXCycle Z) (hw : winding Z = 0) :
    Z ∈ tFaceSpan L := by
  have hmem : Z ∈ tZeroWindingKernel L := by
    constructor
    · change (tB L).mulVecLin Z = 0
      rw [Matrix.mulVecLin_apply]
      funext v
      rw [tB_mulVec_apply]
      exact hZ v.1 v.2
    · change tWindingLin L Z = 0
      exact hw
  rwa [tZeroWindingKernel_eq_faceSpan] at hmem

end QecReproduction

namespace QecReproduction

/-- Source contract for `QecReproduction.sum_h_col` with the stated hypotheses. -/
lemma sum_h_col (L : Nat) [_neZeroL : NeZero L] (Z : TEdge L → ZMod 2) (c : Fin L) :
    (∑ x : TEdge L, (if ∃ r : Fin L, x = H r c then Z x else 0)) =
      ∑ r : Fin L, Z (H r c) := by
  let S : Finset (TEdge L) := Finset.univ.image (fun r : Fin L => H r c)
  have hsubset : S ⊆ Finset.univ := by intro x _; simp
  have hzero : ∀ x ∈ (Finset.univ : Finset (TEdge L)), x ∉ S →
      (if ∃ r : Fin L, x = H r c then Z x else 0) = 0 := by
    intro x _ hx
    by_cases h : ∃ r : Fin L, x = H r c
    · rcases h with ⟨r, rfl⟩
      exact (hx (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩)).elim
    · simp [h]
  have hsum : (∑ x ∈ S, (if ∃ r : Fin L, x = H r c then Z x else 0)) =
      ∑ x : TEdge L, (if ∃ r : Fin L, x = H r c then Z x else 0) :=
    Finset.sum_subset hsubset hzero
  rw [← hsum]
  calc
    (∑ x ∈ S, (if ∃ r : Fin L, x = H r c then Z x else 0)) =
        ∑ r : Fin L, (if ∃ r' : Fin L, H r c = H r' c then Z (H r c) else 0) := by
      rw [show S = Finset.univ.image (fun r : Fin L => H r c) by rfl]
      rw [Finset.sum_image]
      intro r _ s _ hrs
      have h := congrArg (fun e : TEdge L => e.1) hrs
      simpa [H] using h
    _ = ∑ r : Fin L, Z (H r c) := by
      apply Finset.sum_congr rfl
      intro r _
      have h : ∃ r' : Fin L, H r c = H r' c := ⟨r, rfl⟩
      simp [h]

end QecReproduction

namespace QecReproduction

/-- Source contract for `QecReproduction.sum_v_row` with the stated hypotheses. -/
lemma sum_v_row (L : Nat) [_neZeroL : NeZero L] (Z : TEdge L → ZMod 2) (r : Fin L) :
    (∑ x : TEdge L, (if ∃ c : Fin L, x = V r c then Z x else 0)) =
      ∑ c : Fin L, Z (V r c) := by
  let S : Finset (TEdge L) := Finset.univ.image (fun c : Fin L => V r c)
  have hsubset : S ⊆ Finset.univ := by intro x _; simp
  have hzero : ∀ x ∈ (Finset.univ : Finset (TEdge L)), x ∉ S →
      (if ∃ c : Fin L, x = V r c then Z x else 0) = 0 := by
    intro x _ hx
    by_cases h : ∃ c : Fin L, x = V r c
    · rcases h with ⟨c, rfl⟩
      exact (hx (Finset.mem_image.mpr ⟨c, Finset.mem_univ c, rfl⟩)).elim
    · simp [h]
  have hsum : (∑ x ∈ S, (if ∃ c : Fin L, x = V r c then Z x else 0)) =
      ∑ x : TEdge L, (if ∃ c : Fin L, x = V r c then Z x else 0) :=
    Finset.sum_subset hsubset hzero
  rw [← hsum]
  calc
    (∑ x ∈ S, (if ∃ c : Fin L, x = V r c then Z x else 0)) =
        ∑ c : Fin L, (if ∃ c' : Fin L, V r c = V r c' then Z (V r c) else 0) := by
      rw [show S = Finset.univ.image (fun c : Fin L => V r c) by rfl]
      rw [Finset.sum_image]
      intro c _ d _ hcd
      have h := congrArg (fun e : TEdge L => e.2.1) hcd
      simpa [V] using h
    _ = ∑ c : Fin L, Z (V r c) := by
      apply Finset.sum_congr rfl
      intro c _
      have h : ∃ c' : Fin L, V r c = V r c' := ⟨c, rfl⟩
      simp [h]

/-- Source contract for `QecReproduction.tW_apply_zero` with the stated hypotheses. -/
lemma tW_apply_zero (L : Nat) [NeZero L] (Z : TEdge L → ZMod 2) :
    ((tW L).mulVecLin Z) 0 = toricGeneralWinding_colParity Z 0 := by
  simp [tW, toricGeneralWinding_colParity, Matrix.mulVec, dotProduct]
  exact sum_h_col L Z 0

/-- Source contract for `QecReproduction.tW_apply_one` with the stated hypotheses. -/
lemma tW_apply_one (L : Nat) [NeZero L] (Z : TEdge L → ZMod 2) :
    ((tW L).mulVecLin Z) 1 = toricGeneralWinding_rowParity Z 0 := by
  simp [tW, toricGeneralWinding_rowParity, Matrix.mulVec, dotProduct]
  exact sum_v_row L Z 0

end QecReproduction

namespace QecReproduction

/-- Source contract for `QecReproduction.tW_mulVec_eq_zero_iff_winding` with the stated hypotheses. -/
lemma tW_mulVec_eq_zero_iff_winding (L : Nat) [NeZero L]
    (Z : TEdge L → ZMod 2) :
    (tW L).mulVecLin Z = 0 ↔ winding Z = 0 := by
  constructor
  · intro h
    have h0 : toricGeneralWinding_colParity Z 0 = 0 := by
      have := congr_fun h 0
      simpa [tW_apply_zero] using this
    have h1 : toricGeneralWinding_rowParity Z 0 = 0 := by
      have := congr_fun h 1
      simpa [tW_apply_one] using this
    ext <;> simp [winding, h0, h1]
  · intro h
    funext i
    fin_cases i
    · change ((tW L).mulVecLin Z) (0 : Fin 2) = 0
      rw [tW_apply_zero]
      have := congrArg Prod.fst h
      simpa [winding] using this
    · change ((tW L).mulVecLin Z) (1 : Fin 2) = 0
      rw [tW_apply_one]
      have := congrArg Prod.snd h
      simpa [winding] using this

/-- Source contract for `QecReproduction.tZeroWindingKernel_eq_tW` with the stated hypotheses. -/
lemma tZeroWindingKernel_eq_tW (L : Nat) [NeZero L] :
    tZeroWindingKernel L =
      tBKernel L ⊓ LinearMap.ker (tW L).mulVecLin := by
  ext Z
  constructor
  · rintro ⟨hK, hW⟩
    exact ⟨hK, (tW_mulVec_eq_zero_iff_winding L Z).mpr hW⟩
  · rintro ⟨hK, hW⟩
    exact ⟨hK, (tW_mulVec_eq_zero_iff_winding L Z).mp hW⟩

/-- Source contract for `QecReproduction.tBKernel_inf_tW_eq_faceSpan` with the stated hypotheses. -/
theorem tBKernel_inf_tW_eq_faceSpan (L : Nat) [NeZero L] :
    tBKernel L ⊓ LinearMap.ker (tW L).mulVecLin = tFaceSpan L := by
  rw [← tZeroWindingKernel_eq_tW, tZeroWindingKernel_eq_faceSpan]

/-- Source contract for `QecReproduction.zero_winding_cycle_mem_faceSpan_tW` with the stated hypotheses. -/
theorem zero_winding_cycle_mem_faceSpan_tW (L : Nat) [NeZero L]
    (Z : TEdge L → ZMod 2) (hZ : IsXCycle Z) (hw : winding Z = 0) :
    Z ∈ tFaceSpan L := by
  have hmem : Z ∈ tZeroWindingKernel L := by
    constructor
    · change (tB L).mulVecLin Z = 0
      rw [Matrix.mulVecLin_apply]
      funext v
      rw [tB_mulVec_apply]
      exact hZ v.1 v.2
    · change tWindingLin L Z = 0
      exact hw
  rwa [tZeroWindingKernel_eq_faceSpan] at hmem

end QecReproduction

namespace QecReproduction

/-- Source contract for `QecReproduction.tB_mul_tF_transpose` with the stated hypotheses. -/
lemma tB_mul_tF_transpose (L : Nat) [NeZero L] :
    tB L * (tF L)ᵀ = 0 := by
  ext v f
  rw [Matrix.mul_apply]
  have hrow : (tB L *ᵥ (tF L).row f) v = 0 := by
    rw [tB_mulVec_apply]
    exact tF_row_isCycle L f v.1 v.2
  simpa [Matrix.mulVec, dotProduct, Matrix.row] using hrow

noncomputable def toricData (L : Nat) [NeZero L] :
    CssData (TEdge L) (TVertex L) (TVertex L) where
  hX := tB L
  hZ := tF L
  hcompat := tB_mul_tF_transpose L

end QecReproduction

namespace QecReproduction

/-- Source contract for `QecReproduction.bitWeight_eq_tWeight` with the stated hypotheses. -/
lemma bitWeight_eq_tWeight {L : Nat} (x : TEdge L → ZMod 2) :
    bitWeight x = tWeight x := rfl

/-- Source contract for `QecReproduction.low_weight_tB_cycle_mem_faceSpan` with the stated hypotheses. -/
lemma low_weight_tB_cycle_mem_faceSpan (L : Nat) [NeZero L]
    (x : TEdge L → ZMod 2) (hx : tB L *ᵥ x = 0) (hw : bitWeight x < L) :
    x ∈ tFaceSpan L := by
  by_contra hnot
  have hcyc : IsXCycle x := by
    intro r c
    have h := congr_fun hx (r, c)
    rw [tB_mulVec_apply] at h
    exact h
  have hwne : winding x ≠ 0 := by
    intro hw0
    exact hnot (zero_winding_cycle_mem_faceSpan_tW L x hcyc hw0)
  have hge := weight_ge_of_winding_ne_zero (L := L) x hcyc hwne
  have hbw : bitWeight x = tWeight x := bitWeight_eq_tWeight x
  omega

end QecReproduction

namespace QecReproduction

/-- Source contract for `QecReproduction.range_tF_transpose_eq_tFaceSpan` with the stated hypotheses. -/
lemma range_tF_transpose_eq_tFaceSpan (L : Nat) [NeZero L] :
    LinearMap.range (Matrix.mulVecLin (tF L)ᵀ) = tFaceSpan L := by
  rw [Matrix.mulVecLin_transpose, range_vecMulLinear]
  rfl

/-- Source contract for `QecReproduction.tFaceSpan_winding_zero` with the stated hypotheses. -/
lemma tFaceSpan_winding_zero (L : Nat) [NeZero L]
    {Z : TEdge L → ZMod 2} (hZ : Z ∈ tFaceSpan L) : winding Z = 0 := by
  have h := (tFaceSpan_le_tZeroWindingKernel L hZ).2
  change tWindingLin L Z = 0 at h
  exact h

/-- Source contract for `QecReproduction.hLoop_mem_range_tF` with the stated hypotheses. -/
lemma hLoop_mem_range_tF (L : Nat) [NeZero L] (r : Fin L) :
    hLoop L r ∉ LinearMap.range (Matrix.mulVecLin (tF L)ᵀ) := by
  intro h
  have hspan : hLoop L r ∈ tFaceSpan L := by
    rwa [range_tF_transpose_eq_tFaceSpan] at h
  have hw := tFaceSpan_winding_zero L hspan
  have h1 := winding_hLoop L r
  rw [h1] at hw
  have hne : ((1 : ZMod 2), (0 : ZMod 2)) ≠ (0, 0) := by
    intro hp
    have hfst := congrArg Prod.fst hp
    exact one_ne_zero hfst
  exact hne hw

end QecReproduction

namespace QecReproduction

/-- Source contract for `QecReproduction.x_side_cssDistance_ge` with the stated hypotheses. -/
lemma x_side_cssDistance_ge (L : Nat) [NeZero L] :
    (L : ℕ∞) ≤ sInf {w : ℕ∞ | ∃ z : TEdge L → ZMod 2,
      tB L *ᵥ z = 0 ∧
      z ∉ LinearMap.range (Matrix.mulVecLin (tF L)ᵀ) ∧
      (bitWeight z : ℕ∞) = w} := by
  apply le_sInf
  rintro w ⟨z, hz, hzout, hw⟩
  rw [← hw]
  by_contra h
  have hlt : bitWeight z < L := by
    have h' : ¬ (L : ℕ∞) ≤ (bitWeight z : ℕ∞) := h
    exact_mod_cast (not_le.mp h')
  have hmem : z ∈ LinearMap.range (Matrix.mulVecLin (tF L)ᵀ) := by
    rw [range_tF_transpose_eq_tFaceSpan]
    exact low_weight_tB_cycle_mem_faceSpan L z hz hlt
  exact hzout hmem

/-- Source contract for `QecReproduction.hLoop_css_cycle` with the stated hypotheses. -/
lemma hLoop_css_cycle (L : Nat) [NeZero L] (r : Fin L) :
    tB L *ᵥ hLoop L r = 0 := by
  funext v
  rw [tB_mulVec_apply]
  exact isXCycle_hLoop L r v.1 v.2

/-- Source contract for `QecReproduction.hLoop_bitWeight` with the stated hypotheses. -/
lemma hLoop_bitWeight (L : Nat) [NeZero L] (r : Fin L) :
    bitWeight (hLoop L r) = L := by
  rw [bitWeight_eq_tWeight, tWeight_hLoop]

/-- Source contract for `QecReproduction.x_side_cssDistance_le` with the stated hypotheses. -/
lemma x_side_cssDistance_le (L : Nat) [NeZero L] :
    sInf {w : ℕ∞ | ∃ z : TEdge L → ZMod 2,
      tB L *ᵥ z = 0 ∧
      z ∉ LinearMap.range (Matrix.mulVecLin (tF L)ᵀ) ∧
      (bitWeight z : ℕ∞) = w} ≤ (L : ℕ∞) := by
  apply sInf_le
  refine ⟨hLoop L (0 : Fin L), hLoop_css_cycle L 0,
    hLoop_mem_range_tF L 0, ?_⟩
  exact_mod_cast hLoop_bitWeight L 0

end QecReproduction

namespace QecReproduction

def edgeDual (L : Nat) [NeZero L] : TEdge L ≃ TEdge L where
  toFun e :=
    match e with
    | (r, c, false) => V (tPrev r) c
    | (r, c, true) => H r (tPrev c)
  invFun e :=
    match e with
    | (r, c, false) => V r (tNext c)
    | (r, c, true) => H (tNext r) c
  left_inv e := by
    rcases e with ⟨r, c, b⟩
    cases b <;> simp [H, V, tPrev, tNext]
  right_inv e := by
    rcases e with ⟨r, c, b⟩
    cases b <;> simp [H, V, tPrev, tNext]

/-- Source contract for `QecReproduction.add_one_eq_iff_sub_one` with the stated hypotheses. -/
lemma add_one_eq_iff_sub_one (L : Nat) [NeZero L] (x y : Fin L) :
    x = y + 1 ↔ y = x - 1 := by
  constructor
  · intro h
    rw [h]
    ext
    simp
  · intro h
    rw [h]
    ext
    simp

/-- Source contract for `QecReproduction.tF_eq_tB_submatrix` with the stated hypotheses. -/
lemma tF_eq_tB_submatrix (L : Nat) [NeZero L] :
    tF L = (tB L).submatrix id (edgeDual L) := by
  ext f e
  rcases f with ⟨r, c⟩
  rcases e with ⟨a, b, hb⟩
  cases hb
  · simp [tF, tB, edgeDual, Matrix.submatrix, H, V, tNext, tPrev]
    have hsub : a = r + 1 ↔ r = a - 1 := by
      constructor <;> intro h <;> (rw [h]; ext; simp)
    have hA : (a = r ∧ b = c) ↔ (r = a ∧ c = b) := by tauto
    have hB : (a = r + 1 ∧ b = c) ↔ (r = a - 1 ∧ c = b) := by
      rw [hsub]
      tauto
    simp only [hA, hB]
    rw [add_comm]
  · simp [tF, tB, edgeDual, Matrix.submatrix, H, V, tNext, tPrev]
    have hsub : b = c + 1 ↔ c = b - 1 := by
      constructor <;> intro h <;> (rw [h]; ext; simp)
    have hA : (a = r ∧ b = c) ↔ (r = a ∧ c = b) := by tauto
    have hB : (a = r ∧ b = c + 1) ↔ (r = a ∧ c = b - 1) := by
      rw [hsub]
      tauto
    simp only [hA, hB]
    rw [add_comm]

end QecReproduction

namespace QecReproduction

def edgePull (L : Nat) [_neZeroL : NeZero L] (e : TEdge L ≃ TEdge L)
    (x : TEdge L → ZMod 2) : TEdge L → ZMod 2 :=
  fun i => x (e i)

def edgePullEquiv (L : Nat) [NeZero L] (e : TEdge L ≃ TEdge L) :
    (TEdge L → ZMod 2) ≃ₗ[ZMod 2] (TEdge L → ZMod 2) where
  toFun x := edgePull L e x
  invFun x := edgePull L e.symm x
  left_inv x := by
    funext i
    simp [edgePull]
  right_inv x := by
    funext i
    simp [edgePull]
  map_add' x y := by
    funext i
    simp [edgePull]
  map_smul' c x := by
    funext i
    simp [edgePull]

/-- Source contract for `QecReproduction.tF_row_eq_edgePull` with the stated hypotheses. -/
lemma tF_row_eq_edgePull (L : Nat) [NeZero L] (f : TVertex L) :
    (tF L).row f = edgePull L (edgeDual L) ((tB L).row f) := by
  funext e
  rw [tF_eq_tB_submatrix]
  rfl

/-- Source contract for `QecReproduction.edgeDual_sq_apply` with the stated hypotheses. -/
lemma edgeDual_sq_apply (L : Nat) [NeZero L] (e : TEdge L) :
    (edgeDual L) ((edgeDual L) e) =
      match e with
      | (r, c, false) => H (tPrev r) (tPrev c)
      | (r, c, true) => V (tPrev r) (tPrev c) := by
  rcases e with ⟨r, c, b⟩
  cases b <;> simp [edgeDual, H, V, tPrev, tNext]

end QecReproduction

namespace QecReproduction

/-- Source contract for `QecReproduction.edgePull_shift_tB_row` with the stated hypotheses. -/
lemma edgePull_shift_tB_row (L : Nat) [NeZero L] (f : TVertex L) :
    edgePull L ((edgeDual L).trans (edgeDual L)) ((tB L).row f) =
      (tB L).row (tNext f.1, tNext f.2) := by
  funext e
  rcases f with ⟨r, c⟩
  rcases e with ⟨a, b, hb⟩
  have hr : (r = a - 1) ↔ (r + 1 = a) := by
    constructor
    · intro h
      rw [h]
      ext
      simp
    · intro h
      calc
        r = (r + 1) - 1 := by ext; simp
        _ = a - 1 := by rw [h]
  have hc : (c = b - 1) ↔ (c + 1 = b) := by
    constructor
    · intro h
      rw [h]
      ext
      simp
    · intro h
      calc
        c = (c + 1) - 1 := by ext; simp
        _ = b - 1 := by rw [h]
  cases hb
  · simp [edgePull, edgeDual, tB, H, V, tNext, tPrev]
    simp only [hr, hc]
  · simp [edgePull, edgeDual, tB, H, V, tNext, tPrev]
    simp only [hr, hc]

end QecReproduction

namespace QecReproduction

def tBspan (L : Nat) [NeZero L] : Submodule (ZMod 2) (TEdge L → ZMod 2) :=
  Submodule.span (ZMod 2) (Set.range (tB L).row)

/-- Source contract for `QecReproduction.edgePull_edgeDual_mem_tBspan` with the stated hypotheses. -/
lemma edgePull_edgeDual_mem_tBspan (L : Nat) [NeZero L]
    {y : TEdge L → ZMod 2} (hy : y ∈ tFaceSpan L) :
    edgePull L (edgeDual L) y ∈ tBspan L := by
  have hmap : Submodule.map (edgePullEquiv L (edgeDual L)).toLinearMap
      (tFaceSpan L) ≤ tBspan L := by
    rw [tFaceSpan, Submodule.map_span_le]
    intro z hz
    rcases hz with ⟨f, rfl⟩
    apply Submodule.subset_span
    refine ⟨(tNext f.1, tNext f.2), ?_⟩
    rw [tF_row_eq_edgePull]
    funext e
    have hrow := congr_fun (edgePull_shift_tB_row L f) e
    simpa [edgePull, edgePullEquiv, Matrix.row] using hrow.symm
  have hmem : edgePull L (edgeDual L) y ∈
      Submodule.map (edgePullEquiv L (edgeDual L)).toLinearMap (tFaceSpan L) :=
    Submodule.mem_map.mpr ⟨y, hy, rfl⟩
  exact hmap hmem

end QecReproduction

namespace QecReproduction

/-- Source contract for `QecReproduction.bitWeight_edgePull` with the stated hypotheses. -/
lemma bitWeight_edgePull (L : Nat) [NeZero L] (e : TEdge L ≃ TEdge L)
    (x : TEdge L → ZMod 2) :
    bitWeight (edgePull L e x) = bitWeight x := by
  unfold bitWeight
  refine Finset.card_bij' (fun i _ => e i) (fun i _ => e.symm i) ?_ ?_ ?_ ?_
  · intro i hi
    simpa [edgePull] using hi
  · intro i hi
    simpa [edgePull] using hi
  · intro i hi
    simp
  · intro i hi
    simp

/-- Source contract for `QecReproduction.tF_cycle_tB_pull` with the stated hypotheses. -/
lemma tF_cycle_tB_pull (L : Nat) [NeZero L] (x : TEdge L → ZMod 2)
    (hx : tF L *ᵥ x = 0) :
    tB L *ᵥ edgePull L (edgeDual L).symm x = 0 := by
  have h := hx
  rw [tF_eq_tB_submatrix] at h
  rw [Matrix.submatrix_mulVec_equiv] at h
  have heq : edgePull L (edgeDual L).symm x = x ∘ ⇑(edgeDual L).symm := by
    funext e
    rfl
  rw [heq]
  exact h

/-- Source contract for `QecReproduction.low_weight_tF_cycle_mem_tBspan` with the stated hypotheses. -/
lemma low_weight_tF_cycle_mem_tBspan (L : Nat) [NeZero L]
    (x : TEdge L → ZMod 2) (hx : tF L *ᵥ x = 0) (hw : bitWeight x < L) :
    x ∈ tBspan L := by
  let y := edgePull L (edgeDual L).symm x
  have hy : tB L *ᵥ y = 0 := tF_cycle_tB_pull L x hx
  have hyw : bitWeight y < L := by
    rw [show bitWeight y = bitWeight x by simpa [y] using bitWeight_edgePull L (edgeDual L).symm x]
    exact hw
  have hyspan : y ∈ tFaceSpan L :=
    low_weight_tB_cycle_mem_faceSpan L y hy hyw
  have hxeq : edgePull L (edgeDual L) y = x := by
    funext e
    simp [y, edgePull]
  have hspan : edgePull L (edgeDual L) y ∈ tBspan L :=
    edgePull_edgeDual_mem_tBspan L hyspan
  simpa [hxeq] using hspan

end QecReproduction

namespace QecReproduction

/-- Source contract for `QecReproduction.range_tB_transpose_eq_tBspan` with the stated hypotheses. -/
lemma range_tB_transpose_eq_tBspan (L : Nat) [NeZero L] :
    LinearMap.range (Matrix.mulVecLin (tB L)ᵀ) = tBspan L := by
  rw [Matrix.mulVecLin_transpose, range_vecMulLinear]
  rfl

/-- Source contract for `QecReproduction.z_side_cssDistance_ge` with the stated hypotheses. -/
lemma z_side_cssDistance_ge (L : Nat) [NeZero L] :
    (L : ℕ∞) ≤ sInf {w : ℕ∞ | ∃ x : TEdge L → ZMod 2,
      tF L *ᵥ x = 0 ∧
      x ∉ LinearMap.range (Matrix.mulVecLin (tB L)ᵀ) ∧
      (bitWeight x : ℕ∞) = w} := by
  apply le_sInf
  rintro w ⟨x, hx, hxout, hw⟩
  rw [← hw]
  by_contra h
  have hlt : bitWeight x < L := by
    have h' : ¬ (L : ℕ∞) ≤ (bitWeight x : ℕ∞) := h
    exact_mod_cast (not_le.mp h')
  have hmem : x ∈ LinearMap.range (Matrix.mulVecLin (tB L)ᵀ) := by
    rw [range_tB_transpose_eq_tBspan]
    exact low_weight_tF_cycle_mem_tBspan L x hx hlt
  exact hxout hmem

end QecReproduction

namespace QecReproduction

/-- Source contract for `QecReproduction.toric_cssDistance_ge` with the stated hypotheses. -/
theorem toric_cssDistance_ge (L : Nat) [NeZero L] :
    (L : ℕ∞) ≤ cssDistance (toricData L) := by
  unfold cssDistance
  apply le_min
  · exact x_side_cssDistance_ge L
  · exact z_side_cssDistance_ge L

/-- Source contract for `QecReproduction.toric_cssDistance_le` with the stated hypotheses. -/
theorem toric_cssDistance_le (L : Nat) [NeZero L] :
    cssDistance (toricData L) ≤ (L : ℕ∞) := by
  unfold cssDistance
  apply min_le_iff.mpr
  left
  apply sInf_le
  refine ⟨hLoop L (0 : Fin L), hLoop_css_cycle L 0,
    hLoop_mem_range_tF L 0, ?_⟩
  exact_mod_cast hLoop_bitWeight L 0

/-- Source contract for `QecReproduction.toric_cssDistance_eq` with the stated hypotheses. -/
theorem toric_cssDistance_eq (L : Nat) [NeZero L] :
    cssDistance (toricData L) = (L : ℕ∞) :=
  le_antisymm (toric_cssDistance_le L) (toric_cssDistance_ge L)

end QecReproduction
