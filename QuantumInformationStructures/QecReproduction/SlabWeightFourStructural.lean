module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic
public import QuantumInformationStructures.QecReproduction.SlabWeightFour
public import QuantumInformationStructures.QecReproduction.Slab332WeightThree

/-!
# Structural reduction for the weight-four `3 x 3 x 2` slab argument

This file proves the reusable structural part of the attempted `dX >= 5`
argument:

* `card_faceSet332_eq_three_iff_horizontal`: an edge lies in exactly three
  faces iff it is a horizontal `x`/`y` edge;
* `no_face_four`: a four-edge support in `ker(Hz)` cannot be the full boundary
  of a face (otherwise an adjacent face would meet it in only one edge);
* `weight_four_edges_degree_three`: every edge in a weight-four support has
  exactly three incident faces;
* `weight_four_support_horizontal`: every such edge is horizontal;
* `no_four_EX_pairwise` / `no_four_EY_pairwise`: four same-direction
  horizontal edges cannot be pairwise cofacial;
* `no_one_EX_three_EY` / `no_three_EX_one_EY`: the 1/3 mixed cases are
  impossible;
* `two_EX_two_EY_edges_face`: the 2/2 case is exactly one `xy` face boundary;
* `four_pairwise_cofacial_are_face`: the full four-edge classification;
* `weight_four_support_pairwise_cofacial`: the four support edges of a
  weight-four kernel vector are pairwise cofacial;
* `no_weight_four_ker332` and `slab_3_3_2_dX_ge_five`: the weight-four
  exclusion and the resulting `dX >= 5` lower bound.

All results in this file are finite `3 x 3 x 2` incidence facts, not a general
distance theorem.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option linter.unusedSimpArgs false

namespace QecReproduction
namespace SlabWeightFourStructural
open SlabFaceDegree SlabFaceIntersection Slab332WeightThree SlabWeightFour

def support (v : OLEdge 3 3 2 → ZMod 2) : Finset (OLEdge 3 3 2) :=
  Finset.univ.filter (fun e => v e ≠ 0)

/-- Source contract for `QecReproduction.SlabWeightFourStructural.support_card_eq_weight` with the stated hypotheses. -/
lemma support_card_eq_weight (v) (hw : olBitWeight (Lx:=3) (Ly:=3) (Lz:=2) v = 4) :
    (support v).card = 4 := by simpa [support, olBitWeight] using hw

/-- Source contract for `QecReproduction.SlabWeightFourStructural.support_filter_eq` with the stated hypotheses. -/
lemma support_filter_eq (v) (f : OLFace 3 3 2) :
    (support v).filter (fun e => f ∈ faceSet332 e) =
      (olFaceBoundary f).filter (fun e => v e ≠ 0) := by
  ext e
  simp only [support, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hv, hfe⟩
    exact ⟨(mem_faceSet332).mp hfe, hv⟩
  · rintro ⟨hbe, hv⟩
    exact ⟨hv, (mem_faceSet332).mpr hbe⟩

/-- Source contract for `QecReproduction.SlabWeightFourStructural.support_even` with the stated hypotheses. -/
lemma support_even (v) (hker : (olHz (Lx:=3) (Ly:=3) (Lz:=2)).mulVec v = 0) (f) :
    Even ((support v).filter (fun e => f ∈ faceSet332 e)).card := by
  rw [support_filter_eq]
  exact face_even_of_hz_zero332 v hker f

/-- Source contract for `QecReproduction.SlabWeightFourStructural.face_inter_bound` with the stated hypotheses. -/
lemma face_inter_bound (f g : OLFace 3 3 2) (hfg : f ≠ g) :
    (olFaceBoundary f ∩ olFaceBoundary g).card ≤ 1 :=
  olFaceBoundary_inter_card_le_one (Lx:=3) (Ly:=3) (Lz:=2) (by decide) (by decide) f g hfg

/-- Source contract for `QecReproduction.SlabWeightFourStructural.faceSet_card_ge_three` with the stated hypotheses. -/
lemma faceSet_card_ge_three (e : OLEdge 3 3 2) : 3 ≤ (faceSet332 e).card :=
  faceSet332_card_ge_three e


/-- Source contract for `QecReproduction.SlabWeightFourStructural.faceBoundary_card332` with the stated hypotheses. -/
lemma faceBoundary_card332 (f : OLFace 3 3 2) :
    (olFaceBoundary f).card = 4 := by
  fin_cases f <;> decide

/-- Source contract for `QecReproduction.SlabWeightFourStructural.no_face_four` with the stated hypotheses. -/
lemma no_face_four (v : OLEdge 3 3 2 → ZMod 2)
    (hker : (olHz (Lx:=3) (Ly:=3) (Lz:=2)).mulVec v = 0)
    (hS : (support v).card = 4) :
    ∀ f : OLFace 3 3 2,
      ((support v).filter (fun e => f ∈ faceSet332 e)).card ≠ 4 := by
  intro f hf4
  have hfilter_sub : (support v).filter (fun e => f ∈ faceSet332 e) ⊆ support v :=
    Finset.filter_subset _ _
  have hfilter_eq : (support v).filter (fun e => f ∈ faceSet332 e) = support v := by
    apply Finset.eq_of_subset_of_card_le hfilter_sub
    rw [hS, hf4]
  have hsub : support v ⊆ olFaceBoundary f := by
    intro e he
    have hfmem : e ∈ (support v).filter (fun e => f ∈ faceSet332 e) := by
      rw [hfilter_eq]; exact he
    exact (mem_faceSet332).mp (Finset.mem_filter.mp hfmem).2
  have hsupp_eq : support v = olFaceBoundary f := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [hS, faceBoundary_card332 f]
  have hnonempty : 0 < (support v).card := by omega
  obtain ⟨e, heS⟩ := Finset.card_pos.mp hnonempty
  have hfe : f ∈ faceSet332 e := (mem_faceSet332).mpr (hsub heS)
  have hcard3 : 3 ≤ (faceSet332 e).card := faceSet_card_ge_three e
  have hnotsub : ¬ faceSet332 e ⊆ ({f} : Finset (OLFace 3 3 2)) := by
    intro hsubsing
    have hle := Finset.card_le_card hsubsing
    simp at hle
    omega
  obtain ⟨g, hg, hgf⟩ := Finset.not_subset.mp hnotsub
  have hgne : g ≠ f := by simpa using hgf
  have hgeb : e ∈ olFaceBoundary g := (mem_faceSet332).mp hg
  have hfilter_eq2 :
      (support v).filter (fun e' => g ∈ faceSet332 e') =
        olFaceBoundary f ∩ olFaceBoundary g := by
    ext x
    rw [Finset.mem_filter, hsupp_eq, Finset.mem_inter]
    exact ⟨fun h => ⟨h.1, (mem_faceSet332).mp h.2⟩,
      fun h => ⟨h.1, (mem_faceSet332).mpr h.2⟩⟩
  have hmem_inter : e ∈ olFaceBoundary f ∩ olFaceBoundary g :=
    Finset.mem_inter.mpr ⟨(mem_faceSet332).mp hfe, hgeb⟩
  have hle1 : (olFaceBoundary f ∩ olFaceBoundary g).card ≤ 1 :=
    face_inter_bound f g (Ne.symm hgne)
  have hge1 : 1 ≤ (olFaceBoundary f ∩ olFaceBoundary g).card :=
    Finset.card_pos.mpr ⟨e, hmem_inter⟩
  have hcard1 : (olFaceBoundary f ∩ olFaceBoundary g).card = 1 := by omega
  have heven := support_even v hker g
  rw [hfilter_eq2, hcard1] at heven
  norm_num at heven


/-- Source contract for `QecReproduction.SlabWeightFourStructural.weight_four_edges_degree_three` with the stated hypotheses. -/
lemma weight_four_edges_degree_three (v : OLEdge 3 3 2 → ZMod 2)
    (hker : (olHz (Lx:=3) (Ly:=3) (Lz:=2)).mulVec v = 0)
    (hw : olBitWeight (Lx:=3) (Ly:=3) (Lz:=2) v = 4) :
    ∀ e : OLEdge 3 3 2, v e ≠ 0 → (faceSet332 e).card = 3 := by
  let S := support v
  have hS : S.card = 4 := by simpa [S] using support_card_eq_weight v hw
  have hEven : ∀ f : OLFace 3 3 2,
      Even ((S.filter (fun e => f ∈ faceSet332 e)).card) := by
    intro f
    simpa [S] using support_even v hker f
  have hno4 : ∀ f : OLFace 3 3 2,
      ((S.filter (fun e => f ∈ faceSet332 e)).card) ≠ 4 := by
    intro f
    simpa [S] using no_face_four v hker (by simpa [S] using hS) f
  intro e heS
  have heS' : e ∈ S := by simpa [S, support] using heS
  -- Each face containing e contains exactly one other support edge.
  have hcard_other : ∀ f ∈ faceSet332 e,
      ((S.filter (fun x => f ∈ faceSet332 x)).erase e).card = 1 := by
    intro f hf
    let T : Finset (OLEdge 3 3 2) := S.filter (fun x => f ∈ faceSet332 x)
    have heT : e ∈ T := by
      simp [T, heS', hf]
    have hle : T.card ≤ 4 := by
      have hsub : T ⊆ S := by
        intro x hx; exact (Finset.mem_filter.mp hx).1
      have := Finset.card_le_card hsub
      simpa [T, hS] using this
    have hpos : 0 < T.card := Finset.card_pos.mpr ⟨e, heT⟩
    have hev := hEven f
    have hne4 := hno4 f
    have hT2 : T.card = 2 := by
      have hmod : T.card % 2 = 0 := Nat.even_iff.mp hev
      have hle' : T.card ≤ 4 := hle
      interval_cases T.card
      · norm_num at hmod
      · rfl
      · norm_num at hmod
      · exact False.elim (hne4 rfl)
    rw [Finset.card_erase_of_mem heT, hT2]
  have hexists : ∀ f, f ∈ faceSet332 e →
      ∃ x, ((S.filter (fun x => f ∈ faceSet332 x)).erase e) = {x} := by
    intro f hf
    exact Finset.card_eq_one.mp (hcard_other f hf)
  let other : ∀ f, f ∈ faceSet332 e → OLEdge 3 3 2 :=
    fun f hf => Classical.choose (hexists f hf)
  have hother_spec : ∀ f hf,
      ((S.filter (fun x => f ∈ faceSet332 x)).erase e) = {other f hf} :=
    fun f hf => Classical.choose_spec (hexists f hf)
  have other_mem : ∀ f hf, other f hf ∈ S.erase e := by
    intro f hf
    have hset := hother_spec f hf
    have hmem : other f hf ∈ (S.filter (fun x => f ∈ faceSet332 x)).erase e := by
      rw [hset]; simp
    exact Finset.mem_erase.mpr
      ⟨(Finset.mem_erase.mp hmem).1,
        (Finset.mem_filter.mp (Finset.mem_erase.mp hmem).2).1⟩
  have other_face : ∀ f hf, f ∈ faceSet332 (other f hf) := by
    intro f hf
    have hset := hother_spec f hf
    have hmem : other f hf ∈ (S.filter (fun x => f ∈ faceSet332 x)).erase e := by
      rw [hset]; simp
    exact (Finset.mem_filter.mp (Finset.mem_erase.mp hmem).2).2
  -- The map from faces through e to the other support edge is injective.
  have hinj : Function.Injective
      (fun f : {f // f ∈ faceSet332 e} => other f.1 f.2) := by
    intro f g hfg
    by_contra hne
    have hf_e : e ∈ olFaceBoundary f.1 := (mem_faceSet332).mp f.2
    have hg_e : e ∈ olFaceBoundary g.1 := (mem_faceSet332).mp g.2
    have hf_x : other f.1 f.2 ∈ olFaceBoundary f.1 :=
      (mem_faceSet332).mp (other_face f.1 f.2)
    have hg_x : other g.1 g.2 ∈ olFaceBoundary g.1 :=
      (mem_faceSet332).mp (other_face g.1 g.2)
    have hxne : other f.1 f.2 ≠ e :=
      (Finset.mem_erase.mp (other_mem f.1 f.2)).1
    have hxsub : ({e, other f.1 f.2} : Finset (OLEdge 3 3 2)) ⊆
        olFaceBoundary f.1 ∩ olFaceBoundary g.1 := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hf_e, hg_e⟩
      · apply Finset.mem_inter.mpr
        constructor
        · exact hf_x
        · simpa [hfg] using hg_x
    have hcard2 : ({e, other f.1 f.2} : Finset (OLEdge 3 3 2)).card = 2 := by
      exact Finset.card_pair (Ne.symm hxne)
    have hge2 : 2 ≤ (olFaceBoundary f.1 ∩ olFaceBoundary g.1).card := by
      have := Finset.card_le_card hxsub
      simpa [hcard2] using this
    have hle1 := face_inter_bound f.1 g.1 (by simpa using hne)
    omega
  let Fs : Finset {f // f ∈ faceSet332 e} := (faceSet332 e).attach
  let I : Finset (OLEdge 3 3 2) := Fs.image (fun f => other f.1 f.2)
  have hIcard : I.card = Fs.card :=
    Finset.card_image_of_injective Fs hinj
  have hIsub : I ⊆ S.erase e := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨f, hf, rfl⟩
    exact other_mem f.1 f.2
  have hle3 : (faceSet332 e).card ≤ 3 := by
    calc
      (faceSet332 e).card = Fs.card := by simp [Fs]
      _ = I.card := hIcard.symm
      _ ≤ (S.erase e).card := Finset.card_le_card hIsub
      _ = 3 := by rw [Finset.card_erase_of_mem heS', hS]
  have hge3 : 3 ≤ (faceSet332 e).card := faceSet_card_ge_three e
  omega


/-- Source contract for `QecReproduction.SlabWeightFourStructural.card_faceSet332_eq_three_iff_horizontal` with the stated hypotheses. -/
theorem card_faceSet332_eq_three_iff_horizontal (e : OLEdge 3 3 2) :
    (faceSet332 e).card = 3 ↔
      (∃ x y : Fin 3, ∃ z : Fin 2, e = olEX x y z) ∨
      (∃ x y : Fin 3, ∃ z : Fin 2, e = olEY x y z) := by
  fin_cases e <;> decide

/-- Source contract for `QecReproduction.SlabWeightFourStructural.weight_four_support_horizontal` with the stated hypotheses. -/
theorem weight_four_support_horizontal (v : OLEdge 3 3 2 → ZMod 2)
    (hker : (olHz (Lx:=3) (Ly:=3) (Lz:=2)).mulVec v = 0)
    (hw : olBitWeight (Lx:=3) (Ly:=3) (Lz:=2) v = 4) :
    ∀ e : OLEdge 3 3 2, v e ≠ 0 →
      (∃ x y : Fin 3, ∃ z : Fin 2, e = olEX x y z) ∨
      (∃ x y : Fin 3, ∃ z : Fin 2, e = olEY x y z) := by
  intro e he
  exact (card_faceSet332_eq_three_iff_horizontal e).mp
    (weight_four_edges_degree_three v hker hw e he)


/-- Source contract for `QecReproduction.SlabWeightFourStructural.grid_no_four` with the stated hypotheses. -/
lemma grid_no_four :
    ∀ p1 p2 p3 p4 : Fin 3 × Fin 2,
      p1 ≠ p2 → p1 ≠ p3 → p1 ≠ p4 → p2 ≠ p3 → p2 ≠ p4 → p3 ≠ p4 →
      (p1.1 = p2.1 ∨ p1.2 = p2.2) →
      (p1.1 = p3.1 ∨ p1.2 = p3.2) →
      (p1.1 = p4.1 ∨ p1.2 = p4.2) →
      (p2.1 = p3.1 ∨ p2.2 = p3.2) →
      (p2.1 = p4.1 ∨ p2.2 = p4.2) →
      (p3.1 = p4.1 ∨ p3.2 = p4.2) → False := by
  intro p1 p2 p3 p4 h12 h13 h14 h23 h24 h34 c12 c13 c14 c23 c24 c34
  fin_cases p1 <;> fin_cases p2 <;> fin_cases p3 <;> fin_cases p4 <;> simp_all

/-- Source contract for `QecReproduction.SlabWeightFourStructural.no_four_EX_pairwise` with the stated hypotheses. -/
lemma no_four_EX_pairwise (x : Fin 3) (p1 p2 p3 p4 : Fin 3 × Fin 2)
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h14 : p1 ≠ p4)
    (h23 : p2 ≠ p3) (h24 : p2 ≠ p4) (h34 : p3 ≠ p4)
    (c12 : cofacial (olEX x p1.1 p1.2) (olEX x p2.1 p2.2))
    (c13 : cofacial (olEX x p1.1 p1.2) (olEX x p3.1 p3.2))
    (c14 : cofacial (olEX x p1.1 p1.2) (olEX x p4.1 p4.2))
    (c23 : cofacial (olEX x p2.1 p2.2) (olEX x p3.1 p3.2))
    (c24 : cofacial (olEX x p2.1 p2.2) (olEX x p4.1 p4.2))
    (c34 : cofacial (olEX x p3.1 p3.2) (olEX x p4.1 p4.2)) : False := by
  have r12 : p1.1 = p2.1 ∨ p1.2 = p2.2 :=
    ((cofacial_EX_EX x p1.1 p1.2 x p2.1 p2.2).mp c12).2
  have r13 : p1.1 = p3.1 ∨ p1.2 = p3.2 :=
    ((cofacial_EX_EX x p1.1 p1.2 x p3.1 p3.2).mp c13).2
  have r14 : p1.1 = p4.1 ∨ p1.2 = p4.2 :=
    ((cofacial_EX_EX x p1.1 p1.2 x p4.1 p4.2).mp c14).2
  have r23 : p2.1 = p3.1 ∨ p2.2 = p3.2 :=
    ((cofacial_EX_EX x p2.1 p2.2 x p3.1 p3.2).mp c23).2
  have r24 : p2.1 = p4.1 ∨ p2.2 = p4.2 :=
    ((cofacial_EX_EX x p2.1 p2.2 x p4.1 p4.2).mp c24).2
  have r34 : p3.1 = p4.1 ∨ p3.2 = p4.2 :=
    ((cofacial_EX_EX x p3.1 p3.2 x p4.1 p4.2).mp c34).2
  exact grid_no_four p1 p2 p3 p4 h12 h13 h14 h23 h24 h34 r12 r13 r14 r23 r24 r34

/-- Source contract for `QecReproduction.SlabWeightFourStructural.no_four_EY_pairwise` with the stated hypotheses. -/
lemma no_four_EY_pairwise (y : Fin 3) (p1 p2 p3 p4 : Fin 3 × Fin 2)
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h14 : p1 ≠ p4)
    (h23 : p2 ≠ p3) (h24 : p2 ≠ p4) (h34 : p3 ≠ p4)
    (c12 : cofacial (olEY p1.1 y p1.2) (olEY p2.1 y p2.2))
    (c13 : cofacial (olEY p1.1 y p1.2) (olEY p3.1 y p3.2))
    (c14 : cofacial (olEY p1.1 y p1.2) (olEY p4.1 y p4.2))
    (c23 : cofacial (olEY p2.1 y p2.2) (olEY p3.1 y p3.2))
    (c24 : cofacial (olEY p2.1 y p2.2) (olEY p4.1 y p4.2))
    (c34 : cofacial (olEY p3.1 y p3.2) (olEY p4.1 y p4.2)) : False := by
  have r12 : p1.1 = p2.1 ∨ p1.2 = p2.2 :=
    ((cofacial_EY_EY p1.1 y p1.2 p2.1 y p2.2).mp c12).2
  have r13 : p1.1 = p3.1 ∨ p1.2 = p3.2 :=
    ((cofacial_EY_EY p1.1 y p1.2 p3.1 y p3.2).mp c13).2
  have r14 : p1.1 = p4.1 ∨ p1.2 = p4.2 :=
    ((cofacial_EY_EY p1.1 y p1.2 p4.1 y p4.2).mp c14).2
  have r23 : p2.1 = p3.1 ∨ p2.2 = p3.2 :=
    ((cofacial_EY_EY p2.1 y p2.2 p3.1 y p3.2).mp c23).2
  have r24 : p2.1 = p4.1 ∨ p2.2 = p4.2 :=
    ((cofacial_EY_EY p2.1 y p2.2 p4.1 y p4.2).mp c24).2
  have r34 : p3.1 = p4.1 ∨ p3.2 = p4.2 :=
    ((cofacial_EY_EY p3.1 y p3.2 p4.1 y p4.2).mp c34).2
  exact grid_no_four p1 p2 p3 p4 h12 h13 h14 h23 h24 h34 r12 r13 r14 r23 r24 r34

/-- Source contract for `QecReproduction.SlabWeightFourStructural.three_values_from_two_next` with the stated hypotheses. -/
lemma three_values_from_two_next (x a1 a2 a3 : Fin 3)
    (h1 : a1 = x ∨ a1 = olNextX x)
    (h2 : a2 = x ∨ a2 = olNextX x)
    (h3 : a3 = x ∨ a3 = olNextX x)
    (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h23 : a2 ≠ a3) : False := by
  fin_cases x <;> fin_cases a1 <;> fin_cases a2 <;> fin_cases a3 <;>
    simp_all [olNextX]

/-- Source contract for `QecReproduction.SlabWeightFourStructural.three_values_from_two_prev` with the stated hypotheses. -/
lemma three_values_from_two_prev (y b1 b2 b3 : Fin 3)
    (h1 : y = b1 ∨ y = olPrevY b1)
    (h2 : y = b2 ∨ y = olPrevY b2)
    (h3 : y = b3 ∨ y = olPrevY b3)
    (h12 : b1 ≠ b2) (h13 : b1 ≠ b3) (h23 : b2 ≠ b3) : False := by
  fin_cases y <;> fin_cases b1 <;> fin_cases b2 <;> fin_cases b3 <;>
    simp_all [olPrevY]

/-- Source contract for `QecReproduction.SlabWeightFourStructural.no_one_EX_three_EY` with the stated hypotheses. -/
lemma no_one_EX_three_EY (x y : Fin 3) (z : Fin 2)
    (a1 b1 : Fin 3) (c1 : Fin 2) (a2 b2 : Fin 3) (c2 : Fin 2)
    (a3 b3 : Fin 3) (c3 : Fin 2)
    (hneA12 : a1 ≠ a2) (hneA13 : a1 ≠ a3) (hneA23 : a2 ≠ a3)
    (h1 : cofacial (olEX x y z) (olEY a1 b1 c1))
    (h2 : cofacial (olEX x y z) (olEY a2 b2 c2))
    (h3 : cofacial (olEX x y z) (olEY a3 b3 c3))
    (h12 : cofacial (olEY a1 b1 c1) (olEY a2 b2 c2))
    (h13 : cofacial (olEY a1 b1 c1) (olEY a3 b3 c3))
    (_h23 : cofacial (olEY a2 b2 c2) (olEY a3 b3 c3)) : False := by
  have hz1 : z = c1 := ((cofacial_EX_EY x y z a1 b1 c1).mp h1).1
  have hz2 : z = c2 := ((cofacial_EX_EY x y z a2 b2 c2).mp h2).1
  have hz3 : z = c3 := ((cofacial_EX_EY x y z a3 b3 c3).mp h3).1
  have hb12 : b1 = b2 := ((cofacial_EY_EY a1 b1 c1 a2 b2 c2).mp h12).1
  have hb13 : b1 = b3 := ((cofacial_EY_EY a1 b1 c1 a3 b3 c3).mp h13).1
  have ha1 : a1 = x ∨ a1 = olNextX x := ((cofacial_EX_EY x y z a1 b1 c1).mp h1).2.2
  have ha2 : a2 = x ∨ a2 = olNextX x := ((cofacial_EX_EY x y z a2 b2 c2).mp h2).2.2
  have ha3 : a3 = x ∨ a3 = olNextX x := ((cofacial_EX_EY x y z a3 b3 c3).mp h3).2.2
  exact three_values_from_two_next x a1 a2 a3 ha1 ha2 ha3 hneA12 hneA13 hneA23

end SlabWeightFourStructural
end QecReproduction

namespace QecReproduction
namespace SlabWeightFourStructural
open SlabFaceDegree SlabFaceIntersection Slab332WeightThree SlabWeightFour

/-- Source contract for `QecReproduction.SlabWeightFourStructural.no_three_EX_one_EY` with the stated hypotheses. -/
lemma no_three_EX_one_EY (x y : Fin 3) (z : Fin 2)
    (a1 b1 : Fin 3) (c1 : Fin 2) (a2 b2 : Fin 3) (c2 : Fin 2)
    (a3 b3 : Fin 3) (c3 : Fin 2)
    (hneB12 : b1 ≠ b2) (hneB13 : b1 ≠ b3) (hneB23 : b2 ≠ b3)
    (h1 : cofacial (olEX a1 b1 c1) (olEY x y z))
    (h2 : cofacial (olEX a2 b2 c2) (olEY x y z))
    (h3 : cofacial (olEX a3 b3 c3) (olEY x y z))
    (_h12 : cofacial (olEX a1 b1 c1) (olEX a2 b2 c2))
    (_h13 : cofacial (olEX a1 b1 c1) (olEX a3 b3 c3))
    (_h23 : cofacial (olEX a2 b2 c2) (olEX a3 b3 c3)) : False := by
  have hz1 : c1 = z := ((cofacial_EX_EY a1 b1 c1 x y z).mp h1).1
  have hz2 : c2 = z := ((cofacial_EX_EY a2 b2 c2 x y z).mp h2).1
  have hz3 : c3 = z := ((cofacial_EX_EY a3 b3 c3 x y z).mp h3).1
  have hb1 : y = b1 ∨ y = olPrevY b1 := ((cofacial_EX_EY a1 b1 c1 x y z).mp h1).2.1
  have hb2 : y = b2 ∨ y = olPrevY b2 := ((cofacial_EX_EY a2 b2 c2 x y z).mp h2).2.1
  have hb3 : y = b3 ∨ y = olPrevY b3 := ((cofacial_EX_EY a3 b3 c3 x y z).mp h3).2.1
  exact three_values_from_two_prev y b1 b2 b3 hb1 hb2 hb3 hneB12 hneB13 hneB23

end SlabWeightFourStructural
end QecReproduction

namespace QecReproduction
namespace SlabWeightFourStructural
open SlabFaceDegree SlabFaceIntersection Slab332WeightThree SlabWeightFour

/-- Source contract for `QecReproduction.SlabWeightFourStructural.k2_two_values_nextX_eq` with the stated hypotheses. -/
lemma k2_two_values_nextX_eq (x a b : Fin 3)
    (ha : a = x ∨ a = olNextX x)
    (hb : b = x ∨ b = olNextX x)
    (hne : a ≠ b) :
    (a = x ∧ b = olNextX x) ∨ (a = olNextX x ∧ b = x) := by
  fin_cases x <;> fin_cases a <;> fin_cases b <;> simp_all [olNextX]

/-- Source contract for `QecReproduction.SlabWeightFourStructural.k2_two_values_nextY_eq` with the stated hypotheses. -/
lemma k2_two_values_nextY_eq (y a b : Fin 3)
    (ha : a = y ∨ a = olNextY y)
    (hb : b = y ∨ b = olNextY y)
    (hne : a ≠ b) :
    (a = y ∧ b = olNextY y) ∨ (a = olNextY y ∧ b = y) := by
  fin_cases y <;> fin_cases a <;> fin_cases b <;> simp_all [olNextY]

/-- Source contract for `QecReproduction.SlabWeightFourStructural.k2_two_EX_two_EY_face` with the stated hypotheses. -/
lemma k2_two_EX_two_EY_face (u s : Fin 3) (z : Fin 2)
    (v1 v2 w1 w2 : Fin 3)
    (hneX : olEX u v1 z ≠ olEX u v2 z)
    (hneY : olEY w1 s z ≠ olEY w2 s z)
    (hx1y1 : cofacial (olEX u v1 z) (olEY w1 s z))
    (hx1y2 : cofacial (olEX u v1 z) (olEY w2 s z))
    (hx2y1 : cofacial (olEX u v2 z) (olEY w1 s z))
    (_hx2y2 : cofacial (olEX u v2 z) (olEY w2 s z)) :
    ∃ f, ({olEX u v1 z, olEX u v2 z, olEY w1 s z, olEY w2 s z} :
      Finset (OLEdge 3 3 2)) = olFaceBoundary f := by
  have hw1 : w1 = u ∨ w1 = olNextX u :=
    ((cofacial_EX_EY u v1 z w1 s z).mp hx1y1).2.2
  have hw2 : w2 = u ∨ w2 = olNextX u :=
    ((cofacial_EX_EY u v1 z w2 s z).mp hx1y2).2.2
  have hwne : w1 ≠ w2 := by
    intro hw
    apply hneY
    simp [hw]
  have hvc1 : s = v1 ∨ s = olPrevY v1 :=
    ((cofacial_EX_EY u v1 z w1 s z).mp hx1y1).2.1
  have hvc2 : s = v2 ∨ s = olPrevY v2 :=
    ((cofacial_EX_EY u v2 z w1 s z).mp hx2y1).2.1
  have hv1 : v1 = s ∨ v1 = olNextY s := by
    rcases hvc1 with h | h
    · exact Or.inl h.symm
    · refine Or.inr ?_
      calc
        v1 = olNextY (olPrevY v1) := (olNextY_prevY (Ly:=3) (by decide) v1).symm
        _ = olNextY s := by rw [h]
  have hv2 : v2 = s ∨ v2 = olNextY s := by
    rcases hvc2 with h | h
    · exact Or.inl h.symm
    · refine Or.inr ?_
      calc
        v2 = olNextY (olPrevY v2) := (olNextY_prevY (Ly:=3) (by decide) v2).symm
        _ = olNextY s := by rw [h]
  have hvne : v1 ≠ v2 := by
    intro hv
    apply hneX
    simp [hv]
  rcases k2_two_values_nextX_eq u w1 w2 hw1 hw2 hwne with ⟨hwu1, hwu2⟩ | ⟨hwu1, hwu2⟩ <;>
  rcases k2_two_values_nextY_eq s v1 v2 hv1 hv2 hvne with ⟨hvs1, hvs2⟩ | ⟨hvs1, hvs2⟩ <;>
  refine ⟨olFXY u s z, ?_⟩
  all_goals
    rw [hwu1, hwu2, hvs1, hvs2]
    ext e
    fin_cases e <;> fin_cases u <;> fin_cases s <;> fin_cases z <;> decide

-- k=0/4 wrappers

/-- Source contract for `QecReproduction.SlabWeightFourStructural.no_four_EX_edges` with the stated hypotheses. -/
lemma no_four_EX_edges (x1 y1 : Fin 3) (z1 : Fin 2) (x2 y2 : Fin 3) (z2 : Fin 2)
    (x3 y3 : Fin 3) (z3 : Fin 2) (x4 y4 : Fin 3) (z4 : Fin 2)
    (hne12 : olEX x1 y1 z1 ≠ olEX x2 y2 z2)
    (hne13 : olEX x1 y1 z1 ≠ olEX x3 y3 z3)
    (hne14 : olEX x1 y1 z1 ≠ olEX x4 y4 z4)
    (hne23 : olEX x2 y2 z2 ≠ olEX x3 y3 z3)
    (hne24 : olEX x2 y2 z2 ≠ olEX x4 y4 z4)
    (hne34 : olEX x3 y3 z3 ≠ olEX x4 y4 z4)
    (c12 : cofacial (olEX x1 y1 z1) (olEX x2 y2 z2))
    (c13 : cofacial (olEX x1 y1 z1) (olEX x3 y3 z3))
    (c14 : cofacial (olEX x1 y1 z1) (olEX x4 y4 z4))
    (c23 : cofacial (olEX x2 y2 z2) (olEX x3 y3 z3))
    (c24 : cofacial (olEX x2 y2 z2) (olEX x4 y4 z4))
    (c34 : cofacial (olEX x3 y3 z3) (olEX x4 y4 z4)) : False := by
  have hx12 : x1 = x2 := ((cofacial_EX_EX x1 y1 z1 x2 y2 z2).mp c12).1
  have hx13 : x1 = x3 := ((cofacial_EX_EX x1 y1 z1 x3 y3 z3).mp c13).1
  have hx14 : x1 = x4 := ((cofacial_EX_EX x1 y1 z1 x4 y4 z4).mp c14).1
  subst x2; subst x3; subst x4
  have hp12 : (y1, z1) ≠ (y2, z2) := by
    intro hp
    apply hne12
    simp only [Prod.mk.injEq] at hp
    simp [hp.1, hp.2]
  have hp13 : (y1, z1) ≠ (y3, z3) := by
    intro hp
    apply hne13
    simp only [Prod.mk.injEq] at hp
    simp [hp.1, hp.2]
  have hp14 : (y1, z1) ≠ (y4, z4) := by
    intro hp
    apply hne14
    simp only [Prod.mk.injEq] at hp
    simp [hp.1, hp.2]
  have hp23 : (y2, z2) ≠ (y3, z3) := by
    intro hp
    apply hne23
    simp only [Prod.mk.injEq] at hp
    simp [hp.1, hp.2]
  have hp24 : (y2, z2) ≠ (y4, z4) := by
    intro hp
    apply hne24
    simp only [Prod.mk.injEq] at hp
    simp [hp.1, hp.2]
  have hp34 : (y3, z3) ≠ (y4, z4) := by
    intro hp
    apply hne34
    simp only [Prod.mk.injEq] at hp
    simp [hp.1, hp.2]
  exact no_four_EX_pairwise x1 (y1,z1) (y2,z2) (y3,z3) (y4,z4)
    hp12 hp13 hp14 hp23 hp24 hp34
    (by simpa using c12) (by simpa using c13) (by simpa using c14)
    (by simpa using c23) (by simpa using c24) (by simpa using c34)

/-- Source contract for `QecReproduction.SlabWeightFourStructural.no_four_EY_edges` with the stated hypotheses. -/
lemma no_four_EY_edges (x1 y1 : Fin 3) (z1 : Fin 2) (x2 y2 : Fin 3) (z2 : Fin 2)
    (x3 y3 : Fin 3) (z3 : Fin 2) (x4 y4 : Fin 3) (z4 : Fin 2)
    (hne12 : olEY x1 y1 z1 ≠ olEY x2 y2 z2)
    (hne13 : olEY x1 y1 z1 ≠ olEY x3 y3 z3)
    (hne14 : olEY x1 y1 z1 ≠ olEY x4 y4 z4)
    (hne23 : olEY x2 y2 z2 ≠ olEY x3 y3 z3)
    (hne24 : olEY x2 y2 z2 ≠ olEY x4 y4 z4)
    (hne34 : olEY x3 y3 z3 ≠ olEY x4 y4 z4)
    (c12 : cofacial (olEY x1 y1 z1) (olEY x2 y2 z2))
    (c13 : cofacial (olEY x1 y1 z1) (olEY x3 y3 z3))
    (c14 : cofacial (olEY x1 y1 z1) (olEY x4 y4 z4))
    (c23 : cofacial (olEY x2 y2 z2) (olEY x3 y3 z3))
    (c24 : cofacial (olEY x2 y2 z2) (olEY x4 y4 z4))
    (c34 : cofacial (olEY x3 y3 z3) (olEY x4 y4 z4)) : False := by
  have hy12 : y1 = y2 := ((cofacial_EY_EY x1 y1 z1 x2 y2 z2).mp c12).1
  have hy13 : y1 = y3 := ((cofacial_EY_EY x1 y1 z1 x3 y3 z3).mp c13).1
  have hy14 : y1 = y4 := ((cofacial_EY_EY x1 y1 z1 x4 y4 z4).mp c14).1
  subst y2; subst y3; subst y4
  have hp12 : (x1, z1) ≠ (x2, z2) := by
    intro hp
    apply hne12
    simp only [Prod.mk.injEq] at hp
    simp [hp.1, hp.2]
  have hp13 : (x1, z1) ≠ (x3, z3) := by
    intro hp
    apply hne13
    simp only [Prod.mk.injEq] at hp
    simp [hp.1, hp.2]
  have hp14 : (x1, z1) ≠ (x4, z4) := by
    intro hp
    apply hne14
    simp only [Prod.mk.injEq] at hp
    simp [hp.1, hp.2]
  have hp23 : (x2, z2) ≠ (x3, z3) := by
    intro hp
    apply hne23
    simp only [Prod.mk.injEq] at hp
    simp [hp.1, hp.2]
  have hp24 : (x2, z2) ≠ (x4, z4) := by
    intro hp
    apply hne24
    simp only [Prod.mk.injEq] at hp
    simp [hp.1, hp.2]
  have hp34 : (x3, z3) ≠ (x4, z4) := by
    intro hp
    apply hne34
    simp only [Prod.mk.injEq] at hp
    simp [hp.1, hp.2]
  exact no_four_EY_pairwise y1 (x1,z1) (x2,z2) (x3,z3) (x4,z4)
    hp12 hp13 hp14 hp23 hp24 hp34
    (by simpa using c12) (by simpa using c13) (by simpa using c14)
    (by simpa using c23) (by simpa using c24) (by simpa using c34)

end SlabWeightFourStructural
end QecReproduction

namespace QecReproduction
namespace SlabWeightFourStructural
open SlabFaceDegree SlabFaceIntersection Slab332WeightThree SlabWeightFour

/-- Source contract for `QecReproduction.SlabWeightFourStructural.no_one_EX_three_EY_edges` with the stated hypotheses. -/
lemma no_one_EX_three_EY_edges (x y : Fin 3) (z : Fin 2)
    (a1 b1 : Fin 3) (c1 : Fin 2) (a2 b2 : Fin 3) (c2 : Fin 2)
    (a3 b3 : Fin 3) (c3 : Fin 2)
    (hneEY12 : olEY a1 b1 c1 ≠ olEY a2 b2 c2)
    (hneEY13 : olEY a1 b1 c1 ≠ olEY a3 b3 c3)
    (hneEY23 : olEY a2 b2 c2 ≠ olEY a3 b3 c3)
    (h1 : cofacial (olEX x y z) (olEY a1 b1 c1))
    (h2 : cofacial (olEX x y z) (olEY a2 b2 c2))
    (h3 : cofacial (olEX x y z) (olEY a3 b3 c3))
    (c12 : cofacial (olEY a1 b1 c1) (olEY a2 b2 c2))
    (c13 : cofacial (olEY a1 b1 c1) (olEY a3 b3 c3))
    (c23 : cofacial (olEY a2 b2 c2) (olEY a3 b3 c3)) : False := by
  have hz1 : z = c1 := ((cofacial_EX_EY x y z a1 b1 c1).mp h1).1
  have hz2 : z = c2 := ((cofacial_EX_EY x y z a2 b2 c2).mp h2).1
  have hz3 : z = c3 := ((cofacial_EX_EY x y z a3 b3 c3).mp h3).1
  have hb12 : b1 = b2 := ((cofacial_EY_EY a1 b1 c1 a2 b2 c2).mp c12).1
  have hb13 : b1 = b3 := ((cofacial_EY_EY a1 b1 c1 a3 b3 c3).mp c13).1
  have hc12 : c1 = c2 := hz1.symm.trans hz2
  have hc13 : c1 = c3 := hz1.symm.trans hz3
  have ha12 : a1 ≠ a2 := by
    intro ha
    apply hneEY12
    simp [ha, hb12, hc12]
  have ha13 : a1 ≠ a3 := by
    intro ha
    apply hneEY13
    simp [ha, hb13, hc13]
  have ha23 : a2 ≠ a3 := by
    intro ha
    apply hneEY23
    have hc23 : c2 = c3 := hc12.symm.trans hc13
    have hb23 : b2 = b3 := hb12.symm.trans hb13
    simp [ha, hb23, hc23]
  exact no_one_EX_three_EY x y z a1 b1 c1 a2 b2 c2 a3 b3 c3
    ha12 ha13 ha23 h1 h2 h3 c12 c13 c23

/-- Source contract for `QecReproduction.SlabWeightFourStructural.no_three_EX_one_EY_edges` with the stated hypotheses. -/
lemma no_three_EX_one_EY_edges (x y : Fin 3) (z : Fin 2)
    (a1 b1 : Fin 3) (c1 : Fin 2) (a2 b2 : Fin 3) (c2 : Fin 2)
    (a3 b3 : Fin 3) (c3 : Fin 2)
    (hneEX12 : olEX a1 b1 c1 ≠ olEX a2 b2 c2)
    (hneEX13 : olEX a1 b1 c1 ≠ olEX a3 b3 c3)
    (hneEX23 : olEX a2 b2 c2 ≠ olEX a3 b3 c3)
    (h1 : cofacial (olEX a1 b1 c1) (olEY x y z))
    (h2 : cofacial (olEX a2 b2 c2) (olEY x y z))
    (h3 : cofacial (olEX a3 b3 c3) (olEY x y z))
    (c12 : cofacial (olEX a1 b1 c1) (olEX a2 b2 c2))
    (c13 : cofacial (olEX a1 b1 c1) (olEX a3 b3 c3))
    (c23 : cofacial (olEX a2 b2 c2) (olEX a3 b3 c3)) : False := by
  have hz1 : c1 = z := ((cofacial_EX_EY a1 b1 c1 x y z).mp h1).1
  have hz2 : c2 = z := ((cofacial_EX_EY a2 b2 c2 x y z).mp h2).1
  have hz3 : c3 = z := ((cofacial_EX_EY a3 b3 c3 x y z).mp h3).1
  have ha12 : a1 = a2 := ((cofacial_EX_EX a1 b1 c1 a2 b2 c2).mp c12).1
  have ha13 : a1 = a3 := ((cofacial_EX_EX a1 b1 c1 a3 b3 c3).mp c13).1
  have hc12 : c1 = c2 := hz1.trans hz2.symm
  have hc13 : c1 = c3 := hz1.trans hz3.symm
  have hb12 : b1 ≠ b2 := by
    intro hb
    apply hneEX12
    simp [ha12, hb, hc12]
  have hb13 : b1 ≠ b3 := by
    intro hb
    apply hneEX13
    simp [ha13, hb, hc13]
  have hb23 : b2 ≠ b3 := by
    intro hb
    apply hneEX23
    have ha23 : a2 = a3 := ha12.symm.trans ha13
    have hc23 : c2 = c3 := hc12.symm.trans hc13
    simp [ha23, hb, hc23]
  exact no_three_EX_one_EY x y z a1 b1 c1 a2 b2 c2 a3 b3 c3
    hb12 hb13 hb23 h1 h2 h3 c12 c13 c23

end SlabWeightFourStructural
end QecReproduction

namespace QecReproduction
namespace SlabWeightFourStructural
open SlabFaceDegree SlabFaceIntersection Slab332WeightThree SlabWeightFour

/-- Source contract for `QecReproduction.SlabWeightFourStructural.two_EX_two_EY_edges_face` with the stated hypotheses. -/
lemma two_EX_two_EY_edges_face
    (x1 y1 : Fin 3) (z1 : Fin 2) (x2 y2 : Fin 3) (z2 : Fin 2)
    (a1 b1 : Fin 3) (c1 : Fin 2) (a2 b2 : Fin 3) (c2 : Fin 2)
    (hneEX : olEX x1 y1 z1 ≠ olEX x2 y2 z2)
    (hneEY : olEY a1 b1 c1 ≠ olEY a2 b2 c2)
    (hXX : cofacial (olEX x1 y1 z1) (olEX x2 y2 z2))
    (hYY : cofacial (olEY a1 b1 c1) (olEY a2 b2 c2))
    (h11 : cofacial (olEX x1 y1 z1) (olEY a1 b1 c1))
    (h12 : cofacial (olEX x1 y1 z1) (olEY a2 b2 c2))
    (h21 : cofacial (olEX x2 y2 z2) (olEY a1 b1 c1))
    (h22 : cofacial (olEX x2 y2 z2) (olEY a2 b2 c2)) :
    ∃ f, ({olEX x1 y1 z1, olEX x2 y2 z2,
      olEY a1 b1 c1, olEY a2 b2 c2} : Finset (OLEdge 3 3 2)) =
      olFaceBoundary f := by
  have hx12 : x1 = x2 := ((cofacial_EX_EX x1 y1 z1 x2 y2 z2).mp hXX).1
  have hy12 : b1 = b2 := ((cofacial_EY_EY a1 b1 c1 a2 b2 c2).mp hYY).1
  have hz11 : z1 = c1 := ((cofacial_EX_EY x1 y1 z1 a1 b1 c1).mp h11).1
  have hz12 : z1 = c2 := ((cofacial_EX_EY x1 y1 z1 a2 b2 c2).mp h12).1
  have hz21 : z2 = c1 := ((cofacial_EX_EY x2 y2 z2 a1 b1 c1).mp h21).1
  have hz22 : z2 = c2 := ((cofacial_EX_EY x2 y2 z2 a2 b2 c2).mp h22).1
  have hx21 : x2 = x1 := hx12.symm
  have hz21' : z2 = z1 := hz21.trans hz11.symm
  have hb21 : b2 = b1 := hy12.symm
  have hc11 : c1 = z1 := hz11.symm
  have hc22 : c2 = z1 := hz12.symm
  have hneEX' : olEX x1 y1 z1 ≠ olEX x1 y2 z1 := by
    intro h
    apply hneEX
    rw [hx21, hz21']
    exact h
  have hneEY' : olEY a1 b1 z1 ≠ olEY a2 b1 z1 := by
    intro h
    apply hneEY
    rw [hb21, hc11, hc22]
    exact h
  have h11' : cofacial (olEX x1 y1 z1) (olEY a1 b1 z1) := by
    simpa [hc11] using h11
  have h12' : cofacial (olEX x1 y1 z1) (olEY a2 b1 z1) := by
    simpa [hb21, hc22] using h12
  have h21' : cofacial (olEX x1 y2 z1) (olEY a1 b1 z1) := by
    simpa [hx21, hz21', hc11] using h21
  have h22' : cofacial (olEX x1 y2 z1) (olEY a2 b1 z1) := by
    simpa [hx21, hz21', hb21, hc22] using h22
  obtain ⟨f, hf⟩ := k2_two_EX_two_EY_face x1 b1 z1 y1 y2 a1 a2
    hneEX' hneEY' h11' h12' h21' h22'
  exact ⟨f, by simpa [hx21, hz21', hb21, hc11, hc22] using hf⟩

end SlabWeightFourStructural
end QecReproduction


namespace QecReproduction
namespace SlabWeightFourStructural
open SlabFaceDegree SlabFaceIntersection Slab332WeightThree SlabWeightFour

/-- Source contract for `QecReproduction.SlabWeightFourStructural.cofacial_symm` with the stated hypotheses. -/
lemma cofacial_symm {e e' : OLEdge 3 3 2} (h : cofacial e e') : cofacial e' e := by
  rcases h with ⟨f, he, he'⟩
  exact ⟨f, he', he⟩

/-- Source contract for `QecReproduction.SlabWeightFourStructural.four_pairwise_cofacial_are_face` with the stated hypotheses. -/
theorem four_pairwise_cofacial_are_face
    (e1 e2 e3 e4 : OLEdge 3 3 2)
    (hne12 : e1 ≠ e2) (hne13 : e1 ≠ e3) (hne14 : e1 ≠ e4)
    (hne23 : e2 ≠ e3) (hne24 : e2 ≠ e4) (hne34 : e3 ≠ e4)
    (hhor1 : (∃ x y : Fin 3, ∃ z : Fin 2, e1 = olEX x y z) ∨
      (∃ x y : Fin 3, ∃ z : Fin 2, e1 = olEY x y z))
    (hhor2 : (∃ x y : Fin 3, ∃ z : Fin 2, e2 = olEX x y z) ∨
      (∃ x y : Fin 3, ∃ z : Fin 2, e2 = olEY x y z))
    (hhor3 : (∃ x y : Fin 3, ∃ z : Fin 2, e3 = olEX x y z) ∨
      (∃ x y : Fin 3, ∃ z : Fin 2, e3 = olEY x y z))
    (hhor4 : (∃ x y : Fin 3, ∃ z : Fin 2, e4 = olEX x y z) ∨
      (∃ x y : Fin 3, ∃ z : Fin 2, e4 = olEY x y z))
    (c12 : cofacial e1 e2) (c13 : cofacial e1 e3) (c14 : cofacial e1 e4)
    (c23 : cofacial e2 e3) (c24 : cofacial e2 e4) (c34 : cofacial e3 e4) :
    ∃ f, ({e1,e2,e3,e4} : Finset (OLEdge 3 3 2)) = olFaceBoundary f := by
  rcases hhor1 with ⟨x1,y1,z1,rfl⟩ | ⟨a1,b1,c1,rfl⟩ <;>
  rcases hhor2 with ⟨x2,y2,z2,rfl⟩ | ⟨a2,b2,c2,rfl⟩ <;>
  rcases hhor3 with ⟨x3,y3,z3,rfl⟩ | ⟨a3,b3,c3,rfl⟩ <;>
  rcases hhor4 with ⟨x4,y4,z4,rfl⟩ | ⟨a4,b4,c4,rfl⟩
  ·
    exact False.elim (no_four_EX_edges x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 hne12 hne13 hne14 hne23 hne24 hne34 c12 c13 c14 c23 c24 c34)
  ·
    exact False.elim (no_three_EX_one_EY_edges a4 b4 c4 x1 y1 z1 x2 y2 z2 x3 y3 z3 hne12 hne13 hne23 c14 c24 c34 c12 c13 c23)
  ·
    exact False.elim (no_three_EX_one_EY_edges a3 b3 c3 x1 y1 z1 x2 y2 z2 x4 y4 z4 hne12 hne14 hne24 c13 c23 (cofacial_symm c34) c12 c14 c24)
  ·
    obtain ⟨f, hf⟩ := two_EX_two_EY_edges_face x1 y1 z1 x2 y2 z2 a3 b3 c3 a4 b4 c4 hne12 hne34 c12 c34 c13 c14 c23 c24
    exact ⟨f, hf⟩
  ·
    exact False.elim (no_three_EX_one_EY_edges a2 b2 c2 x1 y1 z1 x3 y3 z3 x4 y4 z4 hne13 hne14 hne34 c12 (cofacial_symm c23) (cofacial_symm c24) c13 c14 c34)
  ·
    obtain ⟨f, hf⟩ := two_EX_two_EY_edges_face x1 y1 z1 x3 y3 z3 a2 b2 c2 a4 b4 c4 hne13 hne24 c13 c24 c12 c14 (cofacial_symm c23) c34
    refine ⟨f, ?_⟩
    rw [← hf]
    all_goals
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
  ·
    obtain ⟨f, hf⟩ := two_EX_two_EY_edges_face x1 y1 z1 x4 y4 z4 a2 b2 c2 a3 b3 c3 hne14 hne23 c14 c23 c12 c13 (cofacial_symm c24) (cofacial_symm c34)
    refine ⟨f, ?_⟩
    rw [← hf]
    all_goals
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
  ·
    exact False.elim (no_one_EX_three_EY_edges x1 y1 z1 a2 b2 c2 a3 b3 c3 a4 b4 c4 hne23 hne24 hne34 c12 c13 c14 c23 c24 c34)
  ·
    exact False.elim (no_three_EX_one_EY_edges a1 b1 c1 x2 y2 z2 x3 y3 z3 x4 y4 z4 hne23 hne24 hne34 (cofacial_symm c12) (cofacial_symm c13) (cofacial_symm c14) c23 c24 c34)
  ·
    obtain ⟨f, hf⟩ := two_EX_two_EY_edges_face x2 y2 z2 x3 y3 z3 a1 b1 c1 a4 b4 c4 hne23 hne14 c23 c14 (cofacial_symm c12) c24 (cofacial_symm c13) c34
    refine ⟨f, ?_⟩
    rw [← hf]
    all_goals
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
  ·
    obtain ⟨f, hf⟩ := two_EX_two_EY_edges_face x2 y2 z2 x4 y4 z4 a1 b1 c1 a3 b3 c3 hne24 hne13 c24 c13 (cofacial_symm c12) c23 (cofacial_symm c14) (cofacial_symm c34)
    refine ⟨f, ?_⟩
    rw [← hf]
    all_goals
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
  ·
    exact False.elim (no_one_EX_three_EY_edges x2 y2 z2 a1 b1 c1 a3 b3 c3 a4 b4 c4 hne13 hne14 hne34 (cofacial_symm c12) c23 c24 c13 c14 c34)
  ·
    obtain ⟨f, hf⟩ := two_EX_two_EY_edges_face x3 y3 z3 x4 y4 z4 a1 b1 c1 a2 b2 c2 hne34 hne12 c34 c12 (cofacial_symm c13) (cofacial_symm c23) (cofacial_symm c14) (cofacial_symm c24)
    refine ⟨f, ?_⟩
    rw [← hf]
    all_goals
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
  ·
    exact False.elim (no_one_EX_three_EY_edges x3 y3 z3 a1 b1 c1 a2 b2 c2 a4 b4 c4 hne12 hne14 hne24 (cofacial_symm c13) (cofacial_symm c23) c34 c12 c14 c24)
  ·
    exact False.elim (no_one_EX_three_EY_edges x4 y4 z4 a1 b1 c1 a2 b2 c2 a3 b3 c3 hne12 hne13 hne23 (cofacial_symm c14) (cofacial_symm c24) (cofacial_symm c34) c12 c13 c23)
  ·
    exact False.elim (no_four_EY_edges a1 b1 c1 a2 b2 c2 a3 b3 c3 a4 b4 c4 hne12 hne13 hne14 hne23 hne24 hne34 c12 c13 c14 c23 c24 c34)

end SlabWeightFourStructural
end QecReproduction

namespace QecReproduction
namespace SlabWeightFourStructural
open SlabFaceDegree SlabFaceIntersection Slab332WeightThree SlabWeightFour

/-- Source contract for `QecReproduction.SlabWeightFourStructural.weight_four_support_pairwise_cofacial` with the stated hypotheses. -/
lemma weight_four_support_pairwise_cofacial (v : OLEdge 3 3 2 → ZMod 2)
    (hker : (olHz (Lx:=3) (Ly:=3) (Lz:=2)).mulVec v = 0)
    (hw : olBitWeight (Lx:=3) (Ly:=3) (Lz:=2) v = 4) :
    ∀ e e' : OLEdge 3 3 2, e ∈ support v → e' ∈ support v → e ≠ e' →
      cofacial e e' := by
  intro e e' he he' hne
  let S := support v
  have hS : S.card = 4 := by simpa [S] using support_card_eq_weight v hw
  have heS : e ∈ S := by simpa [S] using he
  have heS' : e' ∈ S := by simpa [S] using he'
  have hve : v e ≠ 0 := (Finset.mem_filter.mp heS).2
  have hdeg : (faceSet332 e).card = 3 :=
    weight_four_edges_degree_three v hker hw e hve
  by_contra hcof
  let T : OLFace 3 3 2 → Finset (OLEdge 3 3 2) :=
    fun f => S.filter (fun x => f ∈ faceSet332 x)
  have hT2 : ∀ f ∈ faceSet332 e, (T f).card = 2 := by
    intro f hf
    have hsub : T f ⊆ S := by
      intro x hx
      exact (Finset.mem_filter.mp hx).1
    have hle : (T f).card ≤ 4 := by
      have := Finset.card_le_card hsub
      simpa [S, hS] using this
    have heT : e ∈ T f := by
      simp [T, heS, hf]
    have hpos : 0 < (T f).card := Finset.card_pos.mpr ⟨e, heT⟩
    have hev : Even (T f).card := by
      have := support_even v hker f
      simpa [T, S] using this
    have hno4 : (T f).card ≠ 4 := by
      have := no_face_four v hker hS f
      simpa [T, S] using this
    let n := (T f).card
    have hnle : n ≤ 4 := by simpa [n] using hle
    have hnpos : 0 < n := by simpa [n] using hpos
    have hnmod : n % 2 = 0 := by simpa [n] using Nat.even_iff.mp hev
    have hno4n : n ≠ 4 := by simpa [n] using hno4
    have hn2 : n = 2 := by
      interval_cases n <;> simp_all
    simpa [n] using hn2
  have hotherCard : ∀ f (hf : f ∈ faceSet332 e), ((T f).erase e).card = 1 := by
    intro f hf
    have heT : e ∈ T f := by simp [T, heS, hf]
    rw [Finset.card_erase_of_mem heT, hT2 f hf]
  let other : ∀ f, f ∈ faceSet332 e → OLEdge 3 3 2 :=
    fun f hf => Classical.choose (Finset.card_eq_one.mp (hotherCard f hf))
  have other_spec : ∀ f hf, (T f).erase e = {other f hf} :=
    fun f hf => Classical.choose_spec (Finset.card_eq_one.mp (hotherCard f hf))
  have other_mem_T : ∀ f hf, other f hf ∈ T f := by
    intro f hf
    have hmem : other f hf ∈ (T f).erase e := by
      rw [other_spec f hf]; simp
    exact (Finset.mem_erase.mp hmem).2
  have other_ne_e : ∀ f hf, other f hf ≠ e := by
    intro f hf
    have hmem : other f hf ∈ (T f).erase e := by
      rw [other_spec f hf]; simp
    exact (Finset.mem_erase.mp hmem).1
  have other_ne_e' : ∀ f hf, other f hf ≠ e' := by
    intro f hf hEq
    have hmemT : e' ∈ T f := by simpa [hEq] using other_mem_T f hf
    have hfe' : f ∈ faceSet332 e' := (Finset.mem_filter.mp hmemT).2
    have hfe : e ∈ olFaceBoundary f := (mem_faceSet332).mp hf
    have hbe' : e' ∈ olFaceBoundary f := (mem_faceSet332).mp hfe'
    exact hcof ⟨f, hfe, hbe'⟩
  have hinj : Function.Injective
      (fun f : {f // f ∈ faceSet332 e} => other f.1 f.2) := by
    intro f g hfg
    by_contra hnefg
    have hfne : f.1 ≠ g.1 := by
      intro h; exact hnefg (Subtype.ext h)
    have hf_e : e ∈ olFaceBoundary f.1 := (mem_faceSet332).mp f.2
    have hg_e : e ∈ olFaceBoundary g.1 := (mem_faceSet332).mp g.2
    have hf_o : other f.1 f.2 ∈ olFaceBoundary f.1 :=
      (mem_faceSet332).mp ((Finset.mem_filter.mp (other_mem_T f.1 f.2)).2)
    have hg_o : other g.1 g.2 ∈ olFaceBoundary g.1 :=
      (mem_faceSet332).mp ((Finset.mem_filter.mp (other_mem_T g.1 g.2)).2)
    have ho_ne_e : other f.1 f.2 ≠ e := other_ne_e f.1 f.2
    have hsub : ({e, other f.1 f.2} : Finset (OLEdge 3 3 2)) ⊆
        olFaceBoundary f.1 ∩ olFaceBoundary g.1 := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hf_e, hg_e⟩
      · refine Finset.mem_inter.mpr ⟨hf_o, ?_⟩
        simpa [hfg] using hg_o
    have hcard2 : ({e, other f.1 f.2} : Finset (OLEdge 3 3 2)).card = 2 :=
      Finset.card_pair (Ne.symm ho_ne_e)
    have hge2 : 2 ≤ (olFaceBoundary f.1 ∩ olFaceBoundary g.1).card := by
      have := Finset.card_le_card hsub
      simpa [hcard2] using this
    have hle1 := face_inter_bound f.1 g.1 hfne
    omega
  let Fs : Finset {f // f ∈ faceSet332 e} := (faceSet332 e).attach
  let I : Finset (OLEdge 3 3 2) := Fs.image (fun f => other f.1 f.2)
  have hIcard : I.card = 3 := by
    calc
      I.card = Fs.card := Finset.card_image_of_injective Fs hinj
      _ = (faceSet332 e).card := by simp [Fs]
      _ = 3 := hdeg
  have hIsub : I ⊆ (S.erase e).erase e' := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨f, hf, rfl⟩
    have hxT := other_mem_T f.1 f.2
    have hxS : other f.1 f.2 ∈ S := (Finset.mem_filter.mp hxT).1
    have hxne_e : other f.1 f.2 ≠ e := other_ne_e f.1 f.2
    have hxne_e' : other f.1 f.2 ≠ e' := other_ne_e' f.1 f.2
    exact Finset.mem_erase.mpr ⟨hxne_e', Finset.mem_erase.mpr ⟨hxne_e, hxS⟩⟩
  have htarget : ((S.erase e).erase e').card = 2 := by
    have he'in : e' ∈ S.erase e := Finset.mem_erase.mpr ⟨Ne.symm hne, heS'⟩
    rw [Finset.card_erase_of_mem he'in, Finset.card_erase_of_mem heS, hS]
  have hle := Finset.card_le_card hIsub
  rw [hIcard, htarget] at hle
  omega

end SlabWeightFourStructural
end QecReproduction

namespace QecReproduction
namespace SlabWeightFourStructural
open SlabFaceDegree SlabFaceIntersection Slab332WeightThree SlabWeightFour

/-- Source contract for `QecReproduction.SlabWeightFourStructural.no_weight_four_ker332_aux` with the stated hypotheses. -/
lemma no_weight_four_ker332_aux (v : OLEdge 3 3 2 → ZMod 2)
    (hker : (olHz (Lx:=3) (Ly:=3) (Lz:=2)).mulVec v = 0)
    (hw : olBitWeight (Lx:=3) (Ly:=3) (Lz:=2) v = 4) : False := by
  have hS : (support v).card = 4 := support_card_eq_weight v hw
  obtain ⟨e1, e2, e3, e4, hne12, hne13, hne14, hne23, hne24, hne34, hs⟩ :=
    Finset.card_eq_four.mp hS
  have he1 : e1 ∈ support v := by rw [hs]; simp
  have he2 : e2 ∈ support v := by rw [hs]; simp
  have he3 : e3 ∈ support v := by rw [hs]; simp
  have he4 : e4 ∈ support v := by rw [hs]; simp
  have hv1 : v e1 ≠ 0 := by simpa [support] using he1
  have hv2 : v e2 ≠ 0 := by simpa [support] using he2
  have hv3 : v e3 ≠ 0 := by simpa [support] using he3
  have hv4 : v e4 ≠ 0 := by simpa [support] using he4
  have hhor1 := weight_four_support_horizontal v hker hw e1 hv1
  have hhor2 := weight_four_support_horizontal v hker hw e2 hv2
  have hhor3 := weight_four_support_horizontal v hker hw e3 hv3
  have hhor4 := weight_four_support_horizontal v hker hw e4 hv4
  have c12 := weight_four_support_pairwise_cofacial v hker hw e1 e2 he1 he2 hne12
  have c13 := weight_four_support_pairwise_cofacial v hker hw e1 e3 he1 he3 hne13
  have c14 := weight_four_support_pairwise_cofacial v hker hw e1 e4 he1 he4 hne14
  have c23 := weight_four_support_pairwise_cofacial v hker hw e2 e3 he2 he3 hne23
  have c24 := weight_four_support_pairwise_cofacial v hker hw e2 e4 he2 he4 hne24
  have c34 := weight_four_support_pairwise_cofacial v hker hw e3 e4 he3 he4 hne34
  obtain ⟨f, hf⟩ := four_pairwise_cofacial_are_face e1 e2 e3 e4
    hne12 hne13 hne14 hne23 hne24 hne34 hhor1 hhor2 hhor3 hhor4 c12 c13 c14 c23 c24 c34
  have hsupp : support v = olFaceBoundary f := by
    rw [hs, hf]
  have hfilter : (support v).filter (fun e => f ∈ faceSet332 e) = support v := by
    ext e
    constructor
    · intro h
      exact (Finset.mem_filter.mp h).1
    · intro he
      refine Finset.mem_filter.mpr ⟨he, ?_⟩
      have hbe : e ∈ olFaceBoundary f := by
        rw [← hsupp]
        exact he
      exact (mem_faceSet332).mpr hbe
  exact no_face_four v hker hS f (by rw [hfilter, hS])

/-- Source contract for `QecReproduction.SlabWeightFourStructural.no_weight_four_ker332` with the stated hypotheses. -/
theorem no_weight_four_ker332 (v : OLEdge 3 3 2 → ZMod 2)
    (hker : (olHz (Lx:=3) (Ly:=3) (Lz:=2)).mulVec v = 0) :
    olBitWeight (Lx:=3) (Ly:=3) (Lz:=2) v ≠ 4 := by
  intro hw
  exact no_weight_four_ker332_aux v hker hw

/-- Source contract for `QecReproduction.SlabWeightFourStructural.slab_3_3_2_dX_ge_five` with the stated hypotheses. -/
theorem slab_3_3_2_dX_ge_five (v : OLEdge 3 3 2 → ZMod 2)
    (hx : (olHz (Lx:=3) (Ly:=3) (Lz:=2)).mulVec v = 0)
    (hne : v ≠ 0) :
    5 ≤ olBitWeight (Lx:=3) (Ly:=3) (Lz:=2) v := by
  have h4 := slab_3_3_2_dX_ge_four v hx hne
  by_contra hlt
  have hle : olBitWeight (Lx:=3) (Ly:=3) (Lz:=2) v ≤ 4 := by omega
  have hw : olBitWeight (Lx:=3) (Ly:=3) (Lz:=2) v = 4 := by omega
  exact no_weight_four_ker332 v hx hw

end SlabWeightFourStructural
end QecReproduction
