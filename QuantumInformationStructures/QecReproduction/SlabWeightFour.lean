module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic
public import QuantumInformationStructures.QecReproduction.SlabFaceIntersection

/-!
# Cofacial edges in the `3 x 3 x 2` slab

This file records two reusable finite facts for the attempted weight-four
exclusion:

* `cofacial_EX_EX`, `cofacial_EY_EY`, `cofacial_EX_EY` give the exact
  coordinate conditions for two horizontal edges to share a face;
* `cand_card_le_twelve` bounds the number of distinct edges cofacial with any
  fixed edge by 12.

The classification lemma “four pairwise-cofacial edges are exactly one face
boundary” is **not** proved here.  The direct 148995-subset enumeration and a
candidate-subset `decide` attempt both exceeded the time box, so
`no_weight_four_ker332` and `slab_3_3_2_dX_ge_five` remain open.  The facts in
this file are finite `3 x 3 x 2` incidence statements, not a general distance
theorem.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option linter.unusedSimpArgs false

namespace QecReproduction
namespace SlabWeightFour

open SlabFaceDegree
open SlabFaceIntersection

abbrev E := OLEdge 3 3 2
abbrev F := OLFace 3 3 2

instance : DecidableEq E := by infer_instance
instance : DecidableEq F := by infer_instance

def cofacial (e e' : E) : Prop :=
  ∃ f : F, e ∈ olFaceBoundary f ∧ e' ∈ olFaceBoundary f

instance (e e' : E) : Decidable (cofacial e e') := by
  unfold cofacial
  infer_instance

def cand (e : E) : Finset E :=
  Finset.univ.filter (fun e' => e' ≠ e ∧ cofacial e e')

/-- Source contract for `QecReproduction.SlabWeightFour.cofacial_EX_EX` with the stated hypotheses. -/
lemma cofacial_EX_EX (x y : Fin 3) (z : Fin 2) (x' y' : Fin 3) (z' : Fin 2) :
    cofacial (olEX x y z) (olEX x' y' z') ↔
      x = x' ∧ (y = y' ∨ z = z') := by
  fin_cases x <;> fin_cases y <;> fin_cases z <;>
  fin_cases x' <;> fin_cases y' <;> fin_cases z' <;>
  decide

/-- Source contract for `QecReproduction.SlabWeightFour.cofacial_EY_EY` with the stated hypotheses. -/
lemma cofacial_EY_EY (x y : Fin 3) (z : Fin 2) (x' y' : Fin 3) (z' : Fin 2) :
    cofacial (olEY x y z) (olEY x' y' z') ↔
      y = y' ∧ (x = x' ∨ z = z') := by
  fin_cases x <;> fin_cases y <;> fin_cases z <;>
  fin_cases x' <;> fin_cases y' <;> fin_cases z' <;>
  decide

/-- Source contract for `QecReproduction.SlabWeightFour.cofacial_EX_EY` with the stated hypotheses. -/
lemma cofacial_EX_EY (x y : Fin 3) (z : Fin 2) (x' y' : Fin 3) (z' : Fin 2) :
    cofacial (olEX x y z) (olEY x' y' z') ↔
      z = z' ∧ (y' = y ∨ y' = olPrevY y) ∧
        (x' = x ∨ x' = olNextX x) := by
  fin_cases x <;> fin_cases y <;> fin_cases z <;>
  fin_cases x' <;> fin_cases y' <;> fin_cases z' <;>
  decide

/-- Source contract for `QecReproduction.SlabWeightFour.cand_card_le_twelve` with the stated hypotheses. -/
lemma cand_card_le_twelve (e : E) : (cand e).card ≤ 12 := by
  fin_cases e <;> decide

end SlabWeightFour
end QecReproduction
