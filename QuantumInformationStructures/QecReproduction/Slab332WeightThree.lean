module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic
public import QuantumInformationStructures.QecReproduction.Open3DSlabXConstruction

/-!
# Weight-three exclusion for the `3 x 3 x 2` slab

This file instantiates the abstract face-counting lemma on the fixed
`3 x 3 x 2` slab.  The two finite incidence facts are checked by `decide`:
every edge lies in at least three faces, and two distinct edges share at most
one face.  The parity input comes from `olHz.mulVec v = 0`; the abstract
counting lemma then rules out a support of weight three.

This is only the single size `3 x 3 x 2`.  It is not a general `dX >= 4`
theorem; the general common-face bound `c(e1,e2) <= 1` remains open.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option linter.unusedSimpArgs false

open QecReproduction

namespace QecReproduction

namespace Slab332WeightThree

instance decMem332 (e : OLEdge 3 3 2) :
    DecidablePred (fun f : OLFace 3 3 2 => e ∈ olFaceBoundary f) := by
  intro f
  unfold olFaceBoundary
  infer_instance

/-- Computable face set for the fixed `3 x 3 x 2` slab. -/
def faceSet332 (e : OLEdge 3 3 2) : Finset (OLFace 3 3 2) :=
  Finset.univ.filter (fun f => e ∈ olFaceBoundary f)

/-- Source contract for `QecReproduction.Slab332WeightThree.mem_faceSet332` with the stated hypotheses. -/
lemma mem_faceSet332 {e : OLEdge 3 3 2} {f : OLFace 3 3 2} :
    f ∈ faceSet332 e ↔ e ∈ olFaceBoundary f := by
  simp [faceSet332]

instance decFaceSetMem332 (f : OLFace 3 3 2) :
    DecidablePred (fun e : OLEdge 3 3 2 => f ∈ faceSet332 e) :=
  fun e => by
    change Decidable (f ∈ faceSet332 e)
    exact decidable_of_iff' (e ∈ olFaceBoundary f)
      (mem_faceSet332 (e := e) (f := f))

/-- Fact A: every edge of the `3 x 3 x 2` slab lies in at least three faces. -/
theorem faceSet332_card_ge_three :
    ∀ e : OLEdge 3 3 2, 3 ≤ (faceSet332 e).card := by
  decide

/-- Fact B: two distinct edges share at most one face. -/
theorem faceSet332_inter_card_le_one :
    ∀ e1 e2 : OLEdge 3 3 2, e1 ≠ e2 →
      (faceSet332 e1 ∩ faceSet332 e2).card ≤ 1 := by
  intro e1 e2 hne
  fin_cases e1 <;> fin_cases e2 <;> simp at hne ⊢ <;> decide

/-- Source contract for `QecReproduction.Slab332WeightThree.hz_apply332` with the stated hypotheses. -/
lemma hz_apply332 (v : OLEdge 3 3 2 → ZMod 2) (f : OLFace 3 3 2) :
    (olHz (Lx:=3) (Ly:=3) (Lz:=2)).mulVec v f =
      ∑ e ∈ olFaceBoundary f, v e := by
  simp [Matrix.mulVec, dotProduct, olHz, Finset.sum_filter]

/-- Kernel membership makes every face meet the support evenly. -/
lemma face_even_of_hz_zero332 (v : OLEdge 3 3 2 → ZMod 2)
    (hx : (olHz (Lx:=3) (Ly:=3) (Lz:=2)).mulVec v = 0)
    (f : OLFace 3 3 2) :
    Even ((olFaceBoundary f).filter (fun e => v e ≠ 0)).card := by
  classical
  have hv : ∀ e : OLEdge 3 3 2, v e = 0 ∨ v e = 1 :=
    fun e => ol_zmod_eq_zero_or_one (v e)
  have h := congrFun hx f
  rw [hz_apply332] at h
  have hsum : (∑ e ∈ olFaceBoundary f, v e) =
      ((olFaceBoundary f).filter (fun e => v e ≠ 0)).card := by
    calc
      (∑ e ∈ olFaceBoundary f, v e)
          = ∑ e ∈ olFaceBoundary f, (if v e ≠ 0 then (1 : ZMod 2) else 0) := by
        apply Finset.sum_congr rfl
        intro e _
        rcases hv e with h0 | h1
        · simp [h0]
        · simp [h1]
      _ = ((olFaceBoundary f).filter (fun e => v e ≠ 0)).card :=
        Finset.sum_boole (R := ZMod 2) (fun e => v e ≠ 0) (olFaceBoundary f)
  rw [hsum] at h
  exact ZMod.natCast_eq_zero_iff_even.mp h

/-- Weight three is impossible in `ker(Hz)` for the fixed `3 x 3 x 2` slab. -/
theorem slab_3_3_2_no_weight_three (v : OLEdge 3 3 2 → ZMod 2)
    (hx : (olHz (Lx:=3) (Ly:=3) (Lz:=2)).mulVec v = 0)
    (hw : olBitWeight (Lx:=3) (Ly:=3) (Lz:=2) v = 3) : v = 0 := by
  let s : Finset (OLEdge 3 3 2) :=
    Finset.univ.filter (fun e => v e ≠ 0)
  have hcard : s.card = 3 := by
    simpa [s, olBitWeight] using hw
  obtain ⟨a, b, c, hab, hac, hbc, hs⟩ := Finset.card_eq_three.mp hcard
  have heven : ∀ f : OLFace 3 3 2,
      Even ((({a, b, c} : Finset (OLEdge 3 3 2)).filter
        (fun e => f ∈ faceSet332 e)).card) := by
    intro f
    have hset : (({a, b, c} : Finset (OLEdge 3 3 2)).filter
        (fun e => f ∈ faceSet332 e)) =
        ((olFaceBoundary f).filter (fun e => v e ≠ 0)) := by
      ext e
      simp only [Finset.mem_filter]
      constructor
      · intro ⟨hae, hfe⟩
        have hmem : e ∈ s := by
          rw [hs]
          exact hae
        have hvne : v e ≠ 0 := by
          simpa [s] using hmem
        have hb : e ∈ olFaceBoundary f := (mem_faceSet332).mp hfe
        exact ⟨hb, hvne⟩
      · intro ⟨hbe, hvne⟩
        have hmem : e ∈ s := by
          simp [s, hvne]
        have hae : e ∈ ({a, b, c} : Finset (OLEdge 3 3 2)) := by
          rw [← hs]
          exact hmem
        have hfe : f ∈ faceSet332 e := (mem_faceSet332).mpr hbe
        exact ⟨hae, hfe⟩
    simpa [hset] using face_even_of_hz_zero332 v hx f
  have hpair : ∀ x y : OLEdge 3 3 2, x ≠ y →
      (faceSet332 x ∩ faceSet332 y).card ≤ 1 :=
    faceSet332_inter_card_le_one
  have hdeg : 3 ≤ (faceSet332 a).card := faceSet332_card_ge_three a
  let A : Finset (OLFace 3 3 2) := faceSet332 a ∩ faceSet332 b
  let B : Finset (OLFace 3 3 2) := faceSet332 a ∩ faceSet332 c
  have hsub : faceSet332 a ⊆ A ∪ B := by
    intro f hf
    by_cases hfb : f ∈ faceSet332 b
    · have hfc : f ∉ faceSet332 c := by
        intro hfc
        have hcard3 :
            (({a, b, c} : Finset (OLEdge 3 3 2)).filter
              (fun e => f ∈ faceSet332 e)).card = 3 := by
          rw [show ({a, b, c} : Finset (OLEdge 3 3 2)) = insert a (insert b {c}) by rfl]
          simp [Finset.filter_insert, Finset.filter_singleton,
            hab, hac, hbc, hf, hfb, hfc]
        have he := heven f
        rw [hcard3] at he
        norm_num at he
      exact Finset.mem_union.mpr
        (Or.inl (Finset.mem_inter.mpr ⟨hf, hfb⟩))
    · have hfc : f ∈ faceSet332 c := by
        by_contra hfc
        have hcard1 :
            (({a, b, c} : Finset (OLEdge 3 3 2)).filter
              (fun e => f ∈ faceSet332 e)).card = 1 := by
          rw [show ({a, b, c} : Finset (OLEdge 3 3 2)) = insert a (insert b {c}) by rfl]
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
  have hle : (faceSet332 a).card ≤ 2 :=
    le_trans (Finset.card_le_card hsub) hAB
  omega

/-- Single-size lower bound: nonzero vectors in `ker(Hz)` have weight at least
four on the `3 x 3 x 2` slab.  This is not a general theorem. -/
theorem slab_3_3_2_dX_ge_four (v : OLEdge 3 3 2 → ZMod 2)
    (hx : (olHz (Lx:=3) (Ly:=3) (Lz:=2)).mulVec v = 0)
    (hne : v ≠ 0) :
    4 ≤ olBitWeight (Lx:=3) (Ly:=3) (Lz:=2) v := by
  have h3 := olXLogical_weight_ge_three (Lx:=3) (Ly:=3) (Lz:=2)
    (by decide) (by decide) (by decide) v hx hne
  by_contra hlt
  have hlt' : olBitWeight (Lx:=3) (Ly:=3) (Lz:=2) v ≤ 3 := by omega
  have hw : olBitWeight (Lx:=3) (Ly:=3) (Lz:=2) v = 3 := by omega
  exact hne (slab_3_3_2_no_weight_three v hx hw)

end Slab332WeightThree

end QecReproduction
