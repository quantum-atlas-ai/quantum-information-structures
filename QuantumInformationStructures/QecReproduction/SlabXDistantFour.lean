module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic
public import QuantumInformationStructures.QecReproduction.SlabFaceIntersection
public import QuantumInformationStructures.QecReproduction.SlabThreeEdgeCounting

/-!
# General slab X-distance lower bound four

This file upgrades the general slab weight-three obstruction from a
combinatorial skeleton to a theorem.  It proves that, for `Lx,Ly >= 3` and
`Lz >= 2`, every nonzero vector in `ker(olHz)` has Hamming weight at least
four.

The proof has three steps:

* `face_even_of_hz_zero`: a kernel vector meets every face boundary in an even
  number of nonzero edges;
* `exists_three_singleEdgeVec_of_weight_three`: a weight-three vector is the
  sum of three distinct single-edge indicators;
* `olXLogical_weight_ne_three`: three even edges are impossible because each
  edge lies in at least three faces and distinct edges share at most one face,
  using `SlabFaceIntersection.olFaceSet_inter_card_le_one`.

The final `slab_x_distance_lower_bound_four` is an X-side codeword-weight
statement in `ker(olHz)`.  It does not prove `dZ >= 4`: the existing weight-three
Z logical loop is a counterexample.  It also does not give exact C1 distances
or a decoder; those remain outside this file.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace QecReproduction

namespace SlabXDistantFour

open Matrix
open SlabFaceDegree

variable {Lx Ly Lz : Nat} [NeZero Lx] [NeZero Ly]

/-- Source contract for `QecReproduction.SlabXDistantFour.hz_apply` with the stated hypotheses. -/
lemma hz_apply (v : OLEdge Lx Ly Lz → ZMod 2) (f : OLFace Lx Ly Lz) :
    (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)).mulVec v f =
      ∑ e ∈ olFaceBoundary f, v e := by
  simp [Matrix.mulVec, dotProduct, olHz]

/-- Source contract for `QecReproduction.SlabXDistantFour.face_even_of_hz_zero` with the stated hypotheses. -/
lemma face_even_of_hz_zero (v : OLEdge Lx Ly Lz → ZMod 2)
    (h : (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)).mulVec v = 0)
    (f : OLFace Lx Ly Lz) :
    Even (((olFaceBoundary f).filter (fun e => v e = 1)).card) := by
  classical
  have hv : ∀ e : OLEdge Lx Ly Lz, v e = 0 ∨ v e = 1 :=
    fun e => ol_zmod_eq_zero_or_one (v e)
  have hrow := congrFun h f
  rw [hz_apply] at hrow
  have hsum : (∑ e ∈ olFaceBoundary f, v e) =
      ((olFaceBoundary f).filter (fun e => v e = 1)).card := by
    calc
      (∑ e ∈ olFaceBoundary f, v e)
          = ∑ e ∈ olFaceBoundary f, (if v e = 1 then (1 : ZMod 2) else 0) := by
        apply Finset.sum_congr rfl
        intro e _
        rcases hv e with h0 | h1
        · simp [h0]
        · simp [h1]
      _ = ((olFaceBoundary f).filter (fun e => v e = 1)).card :=
        Finset.sum_boole (R := ZMod 2) (fun e => v e = 1) (olFaceBoundary f)
  rw [hsum] at hrow
  exact ZMod.natCast_eq_zero_iff_even.mp hrow

end SlabXDistantFour

end QecReproduction

namespace QecReproduction
namespace SlabXDistantFour
open SlabFaceDegree
variable {Lx Ly Lz : Nat} [NeZero Lx] [NeZero Ly]

omit [NeZero Lx] [NeZero Ly] in
/-- Source contract for `QecReproduction.SlabXDistantFour.exists_three_singleEdgeVec_of_weight_three` with the stated hypotheses. -/
lemma exists_three_singleEdgeVec_of_weight_three
    (v : OLEdge Lx Ly Lz → ZMod 2)
    (hw : olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) v = 3) :
    ∃ a b c : OLEdge Lx Ly Lz,
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      v = olSingleEdgeVec (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) a +
          olSingleEdgeVec (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) b +
          olSingleEdgeVec (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) c := by
  classical
  let s : Finset (OLEdge Lx Ly Lz) :=
    Finset.univ.filter (fun e => v e ≠ 0)
  have hcard : s.card = 3 := by
    simpa [s, olBitWeight] using hw
  obtain ⟨a, b, c, hab, hac, hbc, hs⟩ := Finset.card_eq_three.mp hcard
  have hsupp : ∀ e : OLEdge Lx Ly Lz, e ∈ s ↔ v e ≠ 0 := by
    intro e; simp [s]
  have hva : v a = 1 := by
    have hmem : a ∈ s := by rw [hs]; simp
    have hne : v a ≠ 0 := (hsupp a).mp hmem
    rcases ol_zmod_eq_zero_or_one (v a) with h | h
    · exact False.elim (hne h)
    · exact h
  have hvb : v b = 1 := by
    have hmem : b ∈ s := by rw [hs]; simp
    have hne : v b ≠ 0 := (hsupp b).mp hmem
    rcases ol_zmod_eq_zero_or_one (v b) with h | h
    · exact False.elim (hne h)
    · exact h
  have hvc : v c = 1 := by
    have hmem : c ∈ s := by rw [hs]; simp
    have hne : v c ≠ 0 := (hsupp c).mp hmem
    rcases ol_zmod_eq_zero_or_one (v c) with h | h
    · exact False.elim (hne h)
    · exact h
  refine ⟨a, b, c, hab, hac, hbc, ?_⟩
  funext e
  by_cases hea : e = a
  · subst e
    simp [olSingleEdgeVec, hva, hab, hac]
  · by_cases heb : e = b
    · subst e
      simp [olSingleEdgeVec, hvb, hea, hbc]
    · by_cases hec : e = c
      · subst e
        simp [olSingleEdgeVec, hvc, hea, heb]
      · have hve : v e = 0 := by
          by_contra hne
          have hmem : e ∈ s := (hsupp e).mpr hne
          rw [hs] at hmem
          simp [hea, heb, hec] at hmem
        simp [olSingleEdgeVec, hve, hea, heb, hec]

end SlabXDistantFour
end QecReproduction

namespace QecReproduction
namespace SlabXDistantFour
open SlabFaceDegree
variable {Lx Ly Lz : Nat} [NeZero Lx] [NeZero Ly]

/-- Source contract for `QecReproduction.SlabXDistantFour.olXLogical_weight_ne_three` with the stated hypotheses. -/
theorem olXLogical_weight_ne_three
    (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly) (hLz : 2 ≤ Lz)
    {v : OLEdge Lx Ly Lz → ZMod 2}
    (hker : (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)).mulVec v = 0)
    (hw : olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) v = 3) : v = 0 := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc, hv⟩ :=
    exists_three_singleEdgeVec_of_weight_three (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) v hw
  have hsupp : ∀ e : OLEdge Lx Ly Lz,
      e ∈ ({a, b, c} : Finset (OLEdge Lx Ly Lz)) ↔ v e ≠ 0 := by
    intro e
    constructor
    · intro hmem
      have hcases : e = a ∨ e = b ∨ e = c := by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem
      rcases hcases with rfl | rfl | rfl
      · rw [hv]; simp [olSingleEdgeVec, hab, hac]
      · rw [hv]; simp [olSingleEdgeVec, hab.symm, hbc]
      · rw [hv]; simp [olSingleEdgeVec, hac.symm, hbc.symm]
    · intro hne
      by_contra hmem
      have hea : e ≠ a := by intro h; exact hmem (by rw [h]; simp)
      have heb : e ≠ b := by intro h; exact hmem (by rw [h]; simp)
      have hec : e ≠ c := by intro h; exact hmem (by rw [h]; simp)
      have hzero : v e = 0 := by
        rw [hv]; simp [olSingleEdgeVec, hea, heb, hec]
      exact hne hzero
  have heven : ∀ f : OLFace Lx Ly Lz,
      Even ((({a, b, c} : Finset (OLEdge Lx Ly Lz)).filter
        (fun e => f ∈ faceSet e)).card) := by
    intro f
    have hset : (({a, b, c} : Finset (OLEdge Lx Ly Lz)).filter
        (fun e => f ∈ faceSet e)) =
        ((olFaceBoundary f).filter (fun e => v e = 1)) := by
      ext e
      constructor
      · intro he
        rw [Finset.mem_filter] at he
        have hvne : v e ≠ 0 := (hsupp e).mp he.1
        have hv1 : v e = 1 := by
          rcases ol_zmod_eq_zero_or_one (v e) with h0 | h1
          · exact False.elim (hvne h0)
          · exact h1
        exact Finset.mem_filter.mpr ⟨(mem_faceSet.mp he.2), hv1⟩
      · intro he
        rw [Finset.mem_filter] at he
        have hvne : v e ≠ 0 := by rw [he.2]; norm_num
        exact Finset.mem_filter.mpr ⟨(hsupp e).mpr hvne,
          (mem_faceSet.mpr he.1)⟩
    simpa [hset] using face_even_of_hz_zero (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) v hker f
  have hpair : ∀ x y : OLEdge Lx Ly Lz, x ≠ y →
      (faceSet x ∩ faceSet y).card ≤ 1 := by
    intro x y hne
    exact SlabFaceIntersection.olFaceSet_inter_card_le_one
      (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) hLx hLy hne
  have hdeg : 3 ≤ (faceSet a).card :=
    faceSet_card_ge_three (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) hLx hLy hLz a
  have hbad := SlabThreeEdgeCounting.no_three_even_edges_of_degree_three
    (E := OLEdge Lx Ly Lz) (F := OLFace Lx Ly Lz)
    (Φ := fun e => faceSet e) (a := a) (b := b) (c := c)
    hab hac hbc (heven := fun f => by
      convert heven f using 1
      congr 2) hpair hdeg
  exact False.elim hbad

end SlabXDistantFour
end QecReproduction

namespace QecReproduction
namespace SlabXDistantFour
variable {Lx Ly Lz : Nat} [NeZero Lx] [NeZero Ly]

/-- Source contract for `QecReproduction.SlabXDistantFour.slab_x_distance_lower_bound_four` with the stated hypotheses. -/
theorem slab_x_distance_lower_bound_four
    (hLx : 3 ≤ Lx) (hLy : 3 ≤ Ly) (hLz : 2 ≤ Lz)
    {v : OLEdge Lx Ly Lz → ZMod 2}
    (hne : v ≠ 0)
    (hker : (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)).mulVec v = 0)
    (_hnot : v ∉ LinearMap.range (Matrix.mulVecLin (Matrix.transpose (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=Lz))))) :
    4 ≤ olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) v := by
  have h3 := olXLogical_weight_ge_three (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)
    hLx hLy hLz v hker hne
  by_contra hlt
  have hle : olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) v ≤ 3 := by omega
  have hw : olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) v = 3 := by omega
  exact hne (olXLogical_weight_ne_three (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)
    hLx hLy hLz hker hw)

end SlabXDistantFour
end QecReproduction
