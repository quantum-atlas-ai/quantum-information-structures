module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic

/-!
# Abstract three-edge face-counting lemma

This file isolates the counting step used for the slab weight-three argument.
It is deliberately independent of the concrete slab incidence definitions.

Let `Φ e` be the finite set of faces containing edge `e`.  If three distinct
edges `a,b,c` have even intersection with every face, then for `a` each face in
`Φ a` contains exactly one of `b,c` (it cannot contain neither, and cannot
contain both, since either gives an odd intersection with `{a,b,c}`).  If any
two distinct edges share at most one face, it follows that `Φ a` has at most two
faces.  Hence a lower bound `3 ≤ (Φ a).card` gives a contradiction.

The geometric facts for the actual slab (`c(e,e') ≤ 1` and each edge lies in at
least three faces) are checked in the accompanying documentation; they are not
formalized in this file.  Therefore this lemma is a counting skeleton, not a
Lean proof of `dX ≥ 4`.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace QecReproduction

namespace SlabThreeEdgeCounting

/-- If every face meets `{a,b,c}` evenly and distinct edges share at most one
face, then the face set of `a` has cardinal at most two. -/
theorem face_card_le_two_of_three_even
    {E F : Type*} [DecidableEq E] [DecidableEq F]
    (Φ : E → Finset F) {a b c : E}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (heven : ∀ f : F,
      Even ((({a, b, c} : Finset E).filter (fun e => f ∈ Φ e)).card))
    (hpair : ∀ x y : E, x ≠ y → (Φ x ∩ Φ y).card ≤ 1) :
    (Φ a).card ≤ 2 := by
  classical
  let A : Finset F := Φ a ∩ Φ b
  let B : Finset F := Φ a ∩ Φ c
  have hsub : Φ a ⊆ A ∪ B := by
    intro f hf
    by_cases hfb : f ∈ Φ b
    · have hfc : f ∉ Φ c := by
        intro hfc
        have hcard3 :
            (({a, b, c} : Finset E).filter (fun e => f ∈ Φ e)).card = 3 := by
          rw [show ({a, b, c} : Finset E) = insert a (insert b {c}) by rfl]
          simp [Finset.filter_insert, Finset.filter_singleton,
            hab, hac, hbc, hf, hfb, hfc]
        have he := heven f
        rw [hcard3] at he
        norm_num at he
      exact Finset.mem_union.mpr
        (Or.inl (Finset.mem_inter.mpr ⟨hf, hfb⟩))
    · have hfc : f ∈ Φ c := by
        by_contra hfc
        have hcard1 :
            (({a, b, c} : Finset E).filter (fun e => f ∈ Φ e)).card = 1 := by
          rw [show ({a, b, c} : Finset E) = insert a (insert b {c}) by rfl]
          simp [Finset.filter_insert, Finset.filter_singleton, hf, hfb, hfc]
        have he := heven f
        rw [hcard1] at he
        norm_num at he
      exact Finset.mem_union.mpr
        (Or.inr (Finset.mem_inter.mpr ⟨hf, hfc⟩))
  have hAB : (A ∪ B).card ≤ 2 := by
    calc
      (A ∪ B).card ≤ A.card + B.card := Finset.card_union_le A B
      _ ≤ 1 + 1 := by
        exact Nat.add_le_add (by simpa [A] using hpair a b hab)
          (by simpa [B] using hpair a c hac)
      _ = 2 := by norm_num
  exact le_trans (Finset.card_le_card hsub) hAB

/-- Contradiction form: three even edges cannot exist when each edge lies in
at least three faces and distinct edges share at most one face. -/
theorem no_three_even_edges_of_degree_three
    {E F : Type*} [DecidableEq E] [DecidableEq F]
    (Φ : E → Finset F) {a b c : E}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (heven : ∀ f : F,
      Even ((({a, b, c} : Finset E).filter (fun e => f ∈ Φ e)).card))
    (hpair : ∀ x y : E, x ≠ y → (Φ x ∩ Φ y).card ≤ 1)
    (hdeg : 3 ≤ (Φ a).card) : False := by
  have hle := face_card_le_two_of_three_even Φ hab hac hbc heven hpair
  omega

end SlabThreeEdgeCounting

end QecReproduction
