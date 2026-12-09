module

/-
# General-`Lz` horizontal layer slicing for the slab X-distance lower bound

This file generalises the horizontal-layer construction of
`SlabLayerProjection.lean` from `Lz = 2` to arbitrary `Lz`.

For a slab edge vector `v` and a layer `z : Fin Lz`, `layerHoriz v z` keeps the
`EX`/`EY` coefficients in that layer and ignores `EZ` edges.  We prove that it
is a two-dimensional cocycle, that the sum of the layer weights is bounded by
the slab weight, and that the difference of two layers is a two-dimensional
coboundary.  The latter is proved by showing that all layer row/column
parities agree and invoking the rectangular-torus coboundary criterion.

The logical-to-nonzero-layer-class implication and the assembled general-`Lz`
lower bound are not yet proved here.  In particular, the remaining gap is the
construction of a vertex potential in `range(olHxᵀ)` from the layer potentials
and the vertical `EZ` coefficients.
-/

public import QuantumInformationStructures.QecReproduction.SlabLayerProjection
public import QuantumInformationStructures.QecReproduction.SlabUpperBound

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option linter.unusedSimpArgs false

namespace QecReproduction
namespace SlabLayerGeneral

open Matrix

variable {Lx Ly Lz : Nat} [NeZero Lx] [NeZero Ly]

def layerHoriz (v : OLEdge Lx Ly Lz → ZMod 2) (z : Fin Lz) :
    REdge Lx Ly → ZMod 2
  | (x, y, false) => v (olEY x y z)
  | (x, y, true) => v (olEX x y z)

def layerEdge (z : Fin Lz) : REdge Lx Ly → OLEdge Lx Ly Lz
  | (x, y, false) => olEY x y z
  | (x, y, true) => olEX x y z

omit [NeZero Lx] [NeZero Ly] in
lemma layerHoriz_eq_layerEdge (v : OLEdge Lx Ly Lz → ZMod 2) (z : Fin Lz)
    (e : REdge Lx Ly) :
    layerHoriz v z e = v (layerEdge z e) := by
  rcases e with ⟨x, y, b⟩
  cases b <;> rfl

omit [NeZero Lx] [NeZero Ly] in
lemma layerEdge_injective (z : Fin Lz) :
    Function.Injective (layerEdge (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) z) := by
  intro e1 e2 h
  rcases e1 with ⟨x1, y1, b1⟩
  rcases e2 with ⟨x2, y2, b2⟩
  cases b1 <;> cases b2 <;> simp [layerEdge, olEX, olEY] at h ⊢
  all_goals exact h

omit [NeZero Lx] [NeZero Ly] in
lemma layerEdge_z_eq {z z' : Fin Lz} {e e' : REdge Lx Ly}
    (h : layerEdge (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) z e =
      layerEdge (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) z' e') : z = z' := by
  rcases e with ⟨x, y, b⟩
  rcases e' with ⟨x', y', b'⟩
  cases b <;> cases b' <;> simp [layerEdge, olEX, olEY] at h
  · exact h.2.2
  · exact h.2.2

lemma rFace_layerHoriz_eq (v : OLEdge Lx Ly Lz → ZMod 2) (z : Fin Lz)
    (hx : 3 ≤ Lx) (hy : 3 ≤ Ly) (x : Fin Lx) (y : Fin Ly) :
    rFace (layerHoriz v z) x y =
      ∑ e ∈ olFaceBoundary (olFXY x y z), v e := by
  simp only [rFace, layerHoriz, rH, rV, olFXY, olFaceBoundary,
    olNextX_eq_add_one, olNextY_eq_add_one]
  have hxne : x + 1 ≠ x := by
    rw [← olNextX_eq_add_one]
    exact olNextX_ne hx x
  have hyne : y + 1 ≠ y := by
    rw [← olNextY_eq_add_one]
    exact olNextY_ne hy y
  rw [Finset.sum_insert (by simp [olEX, olEY]; omega)]
  rw [Finset.sum_insert (by simp [olEX, olEY]; omega)]
  rw [Finset.sum_insert (by simp [olEX, olEY])]
  simp only [Finset.sum_singleton]
  abel

lemma layerHoriz_isCocycle (v : OLEdge Lx Ly Lz → ZMod 2)
    (hx : 3 ≤ Lx) (hy : 3 ≤ Ly)
    (hker : (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)).mulVec v = 0)
    (z : Fin Lz) : IsCocycle (layerHoriz v z) := by
  intro x y
  rw [rFace_layerHoriz_eq v z hx hy x y]
  have h := congrFun hker (olFXY x y z)
  rw [SlabXDistantFour.hz_apply] at h
  exact h





omit [NeZero Lx] [NeZero Ly] in
lemma layerLift_subset (v : OLEdge Lx Ly Lz → ZMod 2) (z : Fin Lz) :
    (rSupport (layerHoriz v z)).image (layerEdge (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) z) ⊆
      olBitSupport (Lx:=Lx) (Ly:=Ly) v := by
  intro e he
  rcases Finset.mem_image.mp he with ⟨q, hq, rfl⟩
  have hq' : layerHoriz v z q ≠ 0 := (Finset.mem_filter.mp hq).2
  simpa [olBitSupport, layerHoriz_eq_layerEdge] using hq'

omit [NeZero Lx] [NeZero Ly] in
lemma layerLift_disjoint (v : OLEdge Lx Ly Lz → ZMod 2) {z z' : Fin Lz}
    (hzz : z ≠ z') :
    Disjoint
      ((rSupport (layerHoriz v z)).image
        (layerEdge (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) z))
      ((rSupport (layerHoriz v z')).image
        (layerEdge (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) z')) := by
  rw [Finset.disjoint_left]
  intro e hz hz'
  rcases Finset.mem_image.mp hz with ⟨q, _, hq⟩
  rcases Finset.mem_image.mp hz' with ⟨q', _, hq'⟩
  exact hzz (layerEdge_z_eq (hq.trans hq'.symm))

omit [NeZero Lx] [NeZero Ly] in
lemma layerHoriz_weight_sum_le (v : OLEdge Lx Ly Lz → ZMod 2) :
    (∑ z : Fin Lz, rWeight (layerHoriz v z)) ≤ olBitWeight v := by
  classical
  let S : Fin Lz → Finset (OLEdge Lx Ly Lz) := fun z =>
    (rSupport (layerHoriz v z)).image (layerEdge (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) z)
  have hdisj : ((Finset.univ : Finset (Fin Lz)) : Set (Fin Lz)).PairwiseDisjoint S := by
    rw [Finset.pairwiseDisjoint_iff]
    intro z _ z' _ hne
    have hzz : z = z' := by
      rcases hne with ⟨e, he⟩
      rcases Finset.mem_inter.mp he with ⟨hz, hz'⟩
      rcases Finset.mem_image.mp hz with ⟨q, _, hq⟩
      rcases Finset.mem_image.mp hz' with ⟨q', _, hq'⟩
      exact layerEdge_z_eq (z:=z) (z':=z') (e:=q) (e':=q')
        (hq.trans hq'.symm)
    exact hzz
  have hcardUnion : (Finset.univ.biUnion S).card = ∑ z : Fin Lz, (S z).card := by
    rw [Finset.card_biUnion hdisj]
  have hcardS : ∀ z : Fin Lz, (S z).card = rWeight (layerHoriz v z) := by
    intro z
    dsimp [S, rWeight]
    rw [Finset.card_image_of_injective _ (layerEdge_injective (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) z)]
  have hsub : Finset.univ.biUnion S ⊆ olBitSupport (Lx:=Lx) (Ly:=Ly) v := by
    intro e he
    rcases Finset.mem_biUnion.mp he with ⟨z, _, hz⟩
    exact layerLift_subset v z hz
  calc
    (∑ z : Fin Lz, rWeight (layerHoriz v z)) = ∑ z : Fin Lz, (S z).card := by
      apply Finset.sum_congr rfl
      intro z _
      exact (hcardS z).symm
    _ = (Finset.univ.biUnion S).card := hcardUnion.symm
    _ ≤ (olBitSupport (Lx:=Lx) (Ly:=Ly) v).card := Finset.card_le_card hsub
    _ = olBitWeight v := olBitSupport_card v





lemma layer_sum_FXZ_eq (hx : 3 ≤ Lx) {v : OLEdge Lx Ly Lz → ZMod 2}
    (hker : (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)).mulVec v = 0)
    (x : Fin Lx) (y : Fin Ly) (i : Fin (Lz - 1)) :
    v (olEX x y (olZ i)) + v (olEX x y (olZSucc i)) =
      v (olEZ (olNextX x) y i) + v (olEZ x y i) := by
  have hface := congrFun hker (olFXZ x y i)
  rw [SlabXDistantFour.hz_apply] at hface
  simp [olFXZ, olFaceBoundary, olZ, olZSucc] at hface
  rw [Finset.sum_insert (by simp [olEZ, olEX])] at hface
  rw [Finset.sum_insert (by simp [olEZ, olEX]; simpa using olNextX_ne hx x)] at hface
  rw [Finset.sum_insert (by simp [olEZ, olEX])] at hface
  simp only [Finset.sum_singleton] at hface
  have h' : (v (olEX x y (olZ i)) + v (olEX x y (olZSucc i))) +
      (v (olEZ (olNextX x) y i) + v (olEZ x y i)) = 0 := by
    rw [show (v (olEX x y (olZ i)) + v (olEX x y (olZSucc i))) +
        (v (olEZ (olNextX x) y i) + v (olEZ x y i)) =
        v (olEX x y (olZ i)) +
          (v (olEZ (olNextX x) y i) +
            (v (olEX x y (olZSucc i)) + v (olEZ x y i))) by abel]
    exact hface
  exact eq_of_add_eq_zero_zmod2 h'

lemma layer_sum_FYZ_eq (hy : 3 ≤ Ly) {v : OLEdge Lx Ly Lz → ZMod 2}
    (hker : (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)).mulVec v = 0)
    (x : Fin Lx) (y : Fin Ly) (i : Fin (Lz - 1)) :
    v (olEY x y (olZ i)) + v (olEY x y (olZSucc i)) =
      v (olEZ x (olNextY y) i) + v (olEZ x y i) := by
  have hface := congrFun hker (olFYZ x y i)
  rw [SlabXDistantFour.hz_apply] at hface
  simp [olFYZ, olFaceBoundary, olZ, olZSucc] at hface
  rw [Finset.sum_insert (by simp [olEZ, olEY])] at hface
  rw [Finset.sum_insert (by simp [olEZ, olEY]; simpa using olNextY_ne hy y)] at hface
  rw [Finset.sum_insert (by simp [olEZ, olEY])] at hface
  simp only [Finset.sum_singleton] at hface
  have h' : (v (olEY x y (olZ i)) + v (olEY x y (olZSucc i))) +
      (v (olEZ x (olNextY y) i) + v (olEZ x y i)) = 0 := by
    rw [show (v (olEY x y (olZ i)) + v (olEY x y (olZSucc i))) +
        (v (olEZ x (olNextY y) i) + v (olEZ x y i)) =
        v (olEY x y (olZ i)) +
          (v (olEZ x (olNextY y) i) +
            (v (olEY x y (olZSucc i)) + v (olEZ x y i))) by abel]
    exact hface
  exact eq_of_add_eq_zero_zmod2 h'

lemma layer_diff_eq_coboundary (hx : 3 ≤ Lx) (hy : 3 ≤ Ly)
    {v : OLEdge Lx Ly Lz → ZMod 2}
    (hker : (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)).mulVec v = 0)
    (i : Fin (Lz - 1)) :
    (fun e : REdge Lx Ly =>
      layerHoriz v (olZ i) e + layerHoriz v (olZSucc i) e) =
      rCoboundary (fun x y => v (olEZ x y i)) := by
  funext e
  rcases e with ⟨x, y, b⟩
  cases b
  · change v (olEY x y (olZ i)) + v (olEY x y (olZSucc i)) =
      (fun x y => v (olEZ x y i)) x y +
        (fun x y => v (olEZ x y i)) x (y + 1)
    rw [layer_sum_FYZ_eq hy hker x y i, olNextY_eq_add_one]
    abel
  · change v (olEX x y (olZ i)) + v (olEX x y (olZSucc i)) =
      (fun x y => v (olEZ x y i)) x y +
        (fun x y => v (olEZ x y i)) (x + 1) y
    rw [layer_sum_FXZ_eq hx hker x y i, olNextX_eq_add_one]
    abel





lemma hRowParity_coboundary (f : Fin Lx → Fin Ly → ZMod 2) (r : Fin Lx) :
    hRowParity (rCoboundary f) r = 0 := by
  simp only [hRowParity, rCoboundary, rH, rV, Finset.sum_add_distrib]
  rw [rect_sum_shift_succ (fun c => f r c)]
  simp [CharTwo.add_self_eq_zero]

lemma vColParity_coboundary (f : Fin Lx → Fin Ly → ZMod 2) (c : Fin Ly) :
    vColParity (rCoboundary f) c = 0 := by
  simp only [vColParity, rCoboundary, rH, rV, Finset.sum_add_distrib]
  rw [rect_sum_shift_succ (fun r => f r c)]
  simp [CharTwo.add_self_eq_zero]

lemma fin_eq_zero_of_adjacent [NeZero Lz] (P : Fin Lz → ZMod 2)
    (hstep : ∀ i : Fin (Lz - 1), P (olZ i) = P (olZSucc i))
    (z : Fin Lz) : P z = P 0 := by
  refine Fin.strong_induction_on (motive := fun z : Fin Lz => P z = P 0) ?_ z
  intro z ih
  by_cases hz : z = 0
  · simp [hz]
  · have hzpos : 0 < z.val := by
      have hv : z.val ≠ 0 := by
        intro hv
        apply hz
        exact Fin.ext (by simpa using hv)
      omega
    let i : Fin (Lz - 1) := ⟨z.val - 1, by omega⟩
    let p : Fin Lz := ⟨z.val - 1, by omega⟩
    have hp_lt : p < z := by
      rw [Fin.lt_def]
      simpa [p] using hzpos
    have hZi : olZ (Lz:=Lz) i = p := by
      ext
      simp [olZ, i, p]
    have hZsi : olZSucc (Lz:=Lz) i = z := by
      ext
      simp [olZSucc, i]
      rw [Nat.sub_add_cancel hzpos]
    have hstep' := hstep i
    rw [hZi, hZsi] at hstep'
    exact hstep'.symm.trans (ih p hp_lt)

lemma layer_hRowParity_eq [NeZero Lz] (hx : 3 ≤ Lx) (hy : 3 ≤ Ly)
    {v : OLEdge Lx Ly Lz → ZMod 2}
    (hker : (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)).mulVec v = 0)
    (z z' : Fin Lz) :
    hRowParity (layerHoriz v z) 0 = hRowParity (layerHoriz v z') 0 := by
  have hstep : ∀ i : Fin (Lz - 1),
      hRowParity (layerHoriz v (olZ i)) 0 =
        hRowParity (layerHoriz v (olZSucc i)) 0 := by
    intro i
    have hdiff := layer_diff_eq_coboundary hx hy hker i
    have hzero : hRowParity
        (fun e => layerHoriz v (olZ i) e + layerHoriz v (olZSucc i) e) 0 = 0 := by
      rw [hdiff]
      exact hRowParity_coboundary _ 0
    have hadd : hRowParity
        (fun e => layerHoriz v (olZ i) e + layerHoriz v (olZSucc i) e) 0 =
          hRowParity (layerHoriz v (olZ i)) 0 +
            hRowParity (layerHoriz v (olZSucc i)) 0 := by
      simp [hRowParity, Finset.sum_add_distrib]
    rw [hadd] at hzero
    exact eq_of_add_eq_zero_zmod2 hzero
  have h0 := fin_eq_zero_of_adjacent (fun z => hRowParity (layerHoriz v z) 0) hstep z
  have h1 := fin_eq_zero_of_adjacent (fun z => hRowParity (layerHoriz v z) 0) hstep z'
  exact h0.trans h1.symm

lemma layer_vColParity_eq [NeZero Lz] (hx : 3 ≤ Lx) (hy : 3 ≤ Ly)
    {v : OLEdge Lx Ly Lz → ZMod 2}
    (hker : (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)).mulVec v = 0)
    (z z' : Fin Lz) :
    vColParity (layerHoriz v z) 0 = vColParity (layerHoriz v z') 0 := by
  have hstep : ∀ i : Fin (Lz - 1),
      vColParity (layerHoriz v (olZ i)) 0 =
        vColParity (layerHoriz v (olZSucc i)) 0 := by
    intro i
    have hdiff := layer_diff_eq_coboundary hx hy hker i
    have hzero : vColParity
        (fun e => layerHoriz v (olZ i) e + layerHoriz v (olZSucc i) e) 0 = 0 := by
      rw [hdiff]
      exact vColParity_coboundary _ 0
    have hadd : vColParity
        (fun e => layerHoriz v (olZ i) e + layerHoriz v (olZSucc i) e) 0 =
          vColParity (layerHoriz v (olZ i)) 0 +
            vColParity (layerHoriz v (olZSucc i)) 0 := by
      simp [vColParity, Finset.sum_add_distrib]
    rw [hadd] at hzero
    exact eq_of_add_eq_zero_zmod2 hzero
  have h0 := fin_eq_zero_of_adjacent (fun z => vColParity (layerHoriz v z) 0) hstep z
  have h1 := fin_eq_zero_of_adjacent (fun z => vColParity (layerHoriz v z) 0) hstep z'
  exact h0.trans h1.symm

lemma layer_class_common [NeZero Lz] (hx : 3 ≤ Lx) (hy : 3 ≤ Ly)
    {v : OLEdge Lx Ly Lz → ZMod 2}
    (hker : (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)).mulVec v = 0)
    (z z' : Fin Lz) :
    IsCoboundary (fun e : REdge Lx Ly =>
      layerHoriz v z e + layerHoriz v z' e) := by
  have hcoc : IsCocycle (fun e : REdge Lx Ly =>
      layerHoriz v z e + layerHoriz v z' e) := by
    intro r c
    rw [rFace_add, layerHoriz_isCocycle v hx hy hker z r c,
      layerHoriz_isCocycle v hx hy hker z' r c]
    simp
  apply coboundary_of_parity_zero _ hcoc
  · have hadd : hRowParity (fun e : REdge Lx Ly =>
        layerHoriz v z e + layerHoriz v z' e) 0 =
        hRowParity (layerHoriz v z) 0 + hRowParity (layerHoriz v z') 0 := by
      simp [hRowParity, Finset.sum_add_distrib]
    rw [hadd, layer_hRowParity_eq hx hy hker z z']
    exact olZMod2_add_self _
  · have hadd : vColParity (fun e : REdge Lx Ly =>
        layerHoriz v z e + layerHoriz v z' e) 0 =
        vColParity (layerHoriz v z) 0 + vColParity (layerHoriz v z') 0 := by
      simp [vColParity, Finset.sum_add_distrib]
    rw [hadd, layer_vColParity_eq hx hy hker z z']
    exact olZMod2_add_self _

omit [NeZero Lx] [NeZero Ly] in
lemma layerHoriz_rH (v : OLEdge Lx Ly Lz → ZMod 2) (z : Fin Lz)
    (x : Fin Lx) (y : Fin Ly) :
    layerHoriz v z (rH x y) = v (olEY x y z) := rfl

omit [NeZero Lx] [NeZero Ly] in
lemma layerHoriz_rV (v : OLEdge Lx Ly Lz → ZMod 2) (z : Fin Lz)
    (x : Fin Lx) (y : Fin Ly) :
    layerHoriz v z (rV x y) = v (olEX x y z) := rfl

lemma olHx_transpose_EX_apply (hx : 3 ≤ Lx)
    (coeff : OLVertex Lx Ly Lz → ZMod 2)
    (x : Fin Lx) (y : Fin Ly) (z : Fin Lz) :
    ((Matrix.transpose (olHx (Lx:=Lx) (Ly:=Ly) (Lz:=Lz))).mulVecLin coeff)
        (olEX x y z) =
      coeff (x, y, z) + coeff (olNextX x, y, z) := by
  simp [Matrix.vecMul, dotProduct, olHx, olEdgeSupport, olEX]
  have hne : (x, y, z) ≠ (olNextX x, y, z) := by
    intro h
    have hxeq : x = olNextX x := by
      simpa using congrArg (fun v : OLVertex Lx Ly Lz => v.1) h
    exact (olNextX_ne hx x) hxeq.symm
  rw [olSum_ite_pair (x, y, z) (olNextX x, y, z) hne coeff]

lemma olHx_transpose_EY_apply (hy : 3 ≤ Ly)
    (coeff : OLVertex Lx Ly Lz → ZMod 2)
    (x : Fin Lx) (y : Fin Ly) (z : Fin Lz) :
    ((Matrix.transpose (olHx (Lx:=Lx) (Ly:=Ly) (Lz:=Lz))).mulVecLin coeff)
        (olEY x y z) =
      coeff (x, y, z) + coeff (x, olNextY y, z) := by
  simp [Matrix.vecMul, dotProduct, olHx, olEdgeSupport, olEY]
  have hne : (x, y, z) ≠ (x, olNextY y, z) := by
    intro h
    have hyeq : y = olNextY y := by
      simpa using congrArg (fun v : OLVertex Lx Ly Lz => v.2.1) h
    exact (olNextY_ne hy y) hyeq.symm
  rw [olSum_ite_pair (x, y, z) (x, olNextY y, z) hne coeff]

lemma olHx_transpose_EZ_apply
    (coeff : OLVertex Lx Ly Lz → ZMod 2)
    (x : Fin Lx) (y : Fin Ly) (i : Fin (Lz - 1)) :
    ((Matrix.transpose (olHx (Lx:=Lx) (Ly:=Ly) (Lz:=Lz))).mulVecLin coeff)
        (olEZ x y i) =
      coeff (x, y, olZ i) + coeff (x, y, olZSucc i) := by
  simp [Matrix.vecMul, dotProduct, olHx, olEdgeSupport, olEZ]
  rw [olSum_ite_pair (x, y, olZ i) (x, y, olZSucc i)
    (by
      intro h
      have hz : olZ i = olZSucc i := by
        simpa using congrArg (fun v : OLVertex Lx Ly Lz => v.2.2) h
      exact olZ_ne_succ i hz) coeff]

noncomputable def layerConst (n : Nat) (d : Fin n → ZMod 2) : Fin (n + 1) → ZMod 2 :=
  Fin.induction (motive := fun _ => ZMod 2) 0 (fun i ih => ih + d i)

lemma layerConst_zero (n : Nat) (d : Fin n → ZMod 2) :
    layerConst n d 0 = 0 := by
  simp [layerConst]

lemma layerConst_succ (n : Nat) (d : Fin n → ZMod 2) (i : Fin n) :
    layerConst n d i.succ = layerConst n d i.castSucc + d i := by
  simp [layerConst]





lemma layer_class_nonzero_of_logical_Lz [NeZero Lz]
    (hLz : 2 ≤ Lz) (hx : 3 ≤ Lx) (hy : 3 ≤ Ly)
    {v : OLEdge Lx Ly Lz → ZMod 2}
    (hker : (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)).mulVec v = 0)
    (hnot : v ∉ LinearMap.range
      (Matrix.mulVecLin (olHx (Lx:=Lx) (Ly:=Ly) (Lz:=Lz))ᵀ)) :
    ∃ z : Fin Lz, ¬ ∃ f : Fin Lx → Fin Ly → ZMod 2,
      layerHoriz v z = rCoboundary f := by
  classical
  by_contra h
  have hex : ∀ z : Fin Lz, ∃ f : Fin Lx → Fin Ly → ZMod 2,
      layerHoriz v z = rCoboundary f := by
    intro z
    by_contra hz
    exact h ⟨z, hz⟩
  let f : (z : Fin Lz) → Fin Lx → Fin Ly → ZMod 2 :=
    fun z => Classical.choose (hex z)
  have hf : ∀ z : Fin Lz, layerHoriz v z = rCoboundary (f z) :=
    fun z => Classical.choose_spec (hex z)
  cases Lz with
  | zero => omega
  | succ n =>
      let g : Fin n → Fin Lx → Fin Ly → ZMod 2 :=
        fun i x y => v (olEZ x y i)
      let d : Fin n → ZMod 2 := fun i =>
        v (olEZ 0 0 i) + f (olZ (Lz:=n+1) i) 0 0 +
          f (olZSucc (Lz:=n+1) i) 0 0
      have hconst : ∀ (i : Fin n) (x : Fin Lx) (y : Fin Ly),
          v (olEZ x y i) + f (olZ (Lz:=n+1) i) x y +
              f (olZSucc (Lz:=n+1) i) x y = d i := by
        intro i x y
        let F : Fin Lx → Fin Ly → ZMod 2 := fun x y =>
          v (olEZ x y i) + f (olZ (Lz:=n+1) i) x y +
            f (olZSucc (Lz:=n+1) i) x y
        have hF : rCoboundary F = 0 := by
          have hdiff := layer_diff_eq_coboundary hx hy
            (Lz:=n+1) hker i
          have hri : rCoboundary (f (olZ (Lz:=n+1) i)) =
              layerHoriz v (olZ (Lz:=n+1) i) := (hf _).symm
          have hrs : rCoboundary (f (olZSucc (Lz:=n+1) i)) =
              layerHoriz v (olZSucc (Lz:=n+1) i) := (hf _).symm
          have hg : rCoboundary (g i) =
              (fun e : REdge Lx Ly =>
                layerHoriz v (olZ (Lz:=n+1) i) e +
                  layerHoriz v (olZSucc (Lz:=n+1) i) e) := hdiff.symm
          dsimp [F, g]
          rw [rCoboundary_add]
          rw [rCoboundary_add]
          rw [hg, hri, hrs]
          funext e
          simp [olZMod2_add_self, add_assoc, add_left_comm, add_comm]
        have hc := rCoboundary_zero_const hF x y
        simpa [F, d] using hc
      let c : Fin (n + 1) → ZMod 2 := layerConst n d
      have hcs : ∀ i : Fin n, c i.succ = c i.castSucc + d i :=
        fun i => layerConst_succ n d i
      let coeff : OLVertex Lx Ly (n + 1) → ZMod 2 := fun w =>
        f w.2.2 w.1 w.2.1 + c w.2.2
      have hZ (i : Fin n) : olZ (Lz:=n+1) i = i.castSucc := by
        ext
        simp [olZ]
      have hZs (i : Fin n) : olZSucc (Lz:=n+1) i = i.succ := by
        ext
        simp [olZSucc]
      have hEq : (Matrix.transpose
          (olHx (Lx:=Lx) (Ly:=Ly) (Lz:=n+1))).mulVecLin coeff = v := by
        funext e
        rcases e with ⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, i⟩
        · change ((Matrix.transpose
              (olHx (Lx:=Lx) (Ly:=Ly) (Lz:=n+1))).mulVecLin coeff)
              (olEX x y z) = v (olEX x y z)
          rw [olHx_transpose_EX_apply hx coeff x y z]
          have hz := congrFun (hf z) (rV x y)
          rw [layerHoriz_rV, rCoboundary_rV] at hz
          dsimp [coeff]
          rw [olNextX_eq_add_one]
          calc
            f z x y + c z + (f z (x + 1) y + c z) =
                f z x y + f z (x + 1) y := by
                  rw [show f z x y + c z + (f z (x + 1) y + c z) =
                      f z x y + (f z (x + 1) y + (c z + c z)) by abel]
                  rw [olZMod2_add_self, add_zero]
            _ = v (olEX x y z) := hz.symm
        · change ((Matrix.transpose
              (olHx (Lx:=Lx) (Ly:=Ly) (Lz:=n+1))).mulVecLin coeff)
              (olEY x y z) = v (olEY x y z)
          rw [olHx_transpose_EY_apply hy coeff x y z]
          have hz := congrFun (hf z) (rH x y)
          rw [layerHoriz_rH, rCoboundary_rH] at hz
          dsimp [coeff]
          rw [olNextY_eq_add_one]
          calc
            f z x y + c z + (f z x (y + 1) + c z) =
                f z x y + f z x (y + 1) := by
                  rw [show f z x y + c z + (f z x (y + 1) + c z) =
                      f z x y + (f z x (y + 1) + (c z + c z)) by abel]
                  rw [olZMod2_add_self, add_zero]
            _ = v (olEY x y z) := hz.symm
        · change ((Matrix.transpose
              (olHx (Lx:=Lx) (Ly:=Ly) (Lz:=n+1))).mulVecLin coeff)
              (olEZ x y i) = v (olEZ x y i)
          rw [olHx_transpose_EZ_apply coeff x y i]
          rw [hZ i, hZs i]
          dsimp [coeff]
          rw [hcs i]
          have hc' : v (olEZ x y i) + f i.castSucc x y +
              f i.succ x y = d i := by
            simpa [hZ i, hZs i] using hconst i x y
          calc
            f i.castSucc x y + c i.castSucc +
                (f i.succ x y + (c i.castSucc + d i)) =
                f i.castSucc x y + f i.succ x y + d i := by
                  rw [show f i.castSucc x y + c i.castSucc +
                      (f i.succ x y + (c i.castSucc + d i)) =
                      f i.castSucc x y +
                        (f i.succ x y + (c i.castSucc + (c i.castSucc + d i))) by abel]
                  rw [add_add_self_cancel_zmod2]
                  abel
            _ = v (olEZ x y i) := by
              rw [← hc']
              rw [show f i.castSucc x y + f i.succ x y +
                  (v (olEZ x y i) + f i.castSucc x y + f i.succ x y) =
                  v (olEZ x y i) by
                    rw [show f i.castSucc x y + f i.succ x y +
                        (v (olEZ x y i) + f i.castSucc x y + f i.succ x y) =
                        v (olEZ x y i) + (f i.castSucc x y + f i.castSucc x y) +
                          (f i.succ x y + f i.succ x y) by abel]
                    simp [olZMod2_add_self]]
      exact hnot ⟨coeff, hEq⟩





lemma layer_class_all_nonzero_of_logical_Lz [NeZero Lz]
    (hLz : 2 ≤ Lz) (hx : 3 ≤ Lx) (hy : 3 ≤ Ly)
    {v : OLEdge Lx Ly Lz → ZMod 2}
    (hker : (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)).mulVec v = 0)
    (hnot : v ∉ LinearMap.range
      (Matrix.mulVecLin (olHx (Lx:=Lx) (Ly:=Ly) (Lz:=Lz))ᵀ)) :
    ∀ z : Fin Lz, ¬ ∃ f : Fin Lx → Fin Ly → ZMod 2,
      layerHoriz v z = rCoboundary f := by
  rcases layer_class_nonzero_of_logical_Lz hLz hx hy hker hnot with ⟨z0, hz0⟩
  intro z hz
  rcases hz with ⟨fz, hfz⟩
  have hz0c : IsCoboundary (layerHoriz v z0) := by
    have hdiff := layer_class_common hx hy hker z z0
    have hzc : IsCoboundary (layerHoriz v z) := by
      rw [hfz]
      exact isCoboundary_rCoboundary fz
    have hsum := isCoboundary_add hdiff hzc
    simpa [add_assoc, add_left_comm, add_comm, olZMod2_add_self] using hsum
  exact hz0 (rCoboundary_of_isCoboundary hz0c)

theorem slab_general_dX_ge_min_mul_Lz [NeZero Lz]
    (hLz : 2 ≤ Lz) (hx : 3 ≤ Lx) (hy : 3 ≤ Ly)
    {v : OLEdge Lx Ly Lz → ZMod 2}
    (hker : (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)).mulVec v = 0)
    (_hne : v ≠ 0)
    (hnot : v ∉ LinearMap.range
      (Matrix.mulVecLin (olHx (Lx:=Lx) (Ly:=Ly) (Lz:=Lz))ᵀ)) :
    min Lx Ly * Lz ≤ olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) v := by
  have hall := layer_class_all_nonzero_of_logical_Lz hLz hx hy hker hnot
  have hper : ∀ z : Fin Lz, min Lx Ly ≤ rWeight (layerHoriz v z) := by
    intro z
    have hcoc : IsCocycle (layerHoriz v z) :=
      layerHoriz_isCocycle v hx hy hker z
    have hnon : NonzeroCohomologyClass (layerHoriz v z) :=
      ⟨hcoc, fun hc => hall z (rCoboundary_of_isCoboundary hc)⟩
    exact torus_cocycle_weight_ge_min hx hy hcoc hnon
  have hsum : Lz * min Lx Ly ≤
      ∑ z : Fin Lz, rWeight (layerHoriz v z) := by
    calc
      Lz * min Lx Ly = ∑ _z : Fin Lz, min Lx Ly := by
        simp [Finset.sum_const, Finset.card_univ]
      _ ≤ ∑ z : Fin Lz, rWeight (layerHoriz v z) :=
        Finset.sum_le_sum (fun z _ => hper z)
  have hbound := layerHoriz_weight_sum_le (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) v
  calc
    min Lx Ly * Lz = Lz * min Lx Ly := Nat.mul_comm _ _
    _ ≤ ∑ z : Fin Lz, rWeight (layerHoriz v z) := hsum
    _ ≤ olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) v := hbound
theorem slab_general_dX_eq_min_mul_Lz [NeZero Lz]
    (hLz : 2 ≤ Lz) (hx : 3 ≤ Lx) (hy : 3 ≤ Ly) :
    (∀ v : OLEdge Lx Ly Lz → ZMod 2,
      (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)).mulVec v = 0 →
      v ≠ 0 →
      v ∉ LinearMap.range
        (Matrix.mulVecLin (olHx (Lx:=Lx) (Ly:=Ly) (Lz:=Lz))ᵀ) →
      min Lx Ly * Lz ≤ olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) v) ∧
    (∃ v : OLEdge Lx Ly Lz → ZMod 2,
      (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=Lz)).mulVec v = 0 ∧
      v ≠ 0 ∧
      v ∉ LinearMap.range
        (Matrix.mulVecLin (olHx (Lx:=Lx) (Ly:=Ly) (Lz:=Lz))ᵀ) ∧
      olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=Lz) v = min Lx Ly * Lz) := by
  constructor
  · intro v hker hne hnot
    exact slab_general_dX_ge_min_mul_Lz hLz hx hy hker hne hnot
  · exact SlabUpperBound.slab_dX_le_min_mul_Lz Lx Ly Lz hx hy hLz


end SlabLayerGeneral
end QecReproduction
