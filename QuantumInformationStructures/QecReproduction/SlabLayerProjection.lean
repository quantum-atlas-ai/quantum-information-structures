module

public import QuantumInformationStructures.QecReproduction.SlabXDistantFour
public import QuantumInformationStructures.QecReproduction.TorusRectangleBound

/-!
# Horizontal layer slicing for the `Lz = 2` slab

This file starts the L0 step of the `dX` lower-bound programme.  An X-type
vector `v` on the open-boundary slab `Lx x Ly x 2` is projected to its two
horizontal layers.  The two slices are two-dimensional edge cochains on the
periodic rectangle.

What is proved here:

* `layerHoriz` maps `EX`/`EY` edges at a fixed layer to the corresponding
  two-dimensional `V`/`H` edges, and ignores `EZ` edges;
* `layerHoriz_isCocycle` transfers the `FXY` face parity from `olHz.mulVec v = 0`
  to the two-dimensional square faces;
* `layerHoriz_weight_sum_le` bounds the sum of the two slice weights by
  `olBitWeight v`, because the slices are disjoint and `EZ` edges only add
  weight.

Not proved here: that the two slices have the same two-dimensional cohomology
class, or the slab lower bound itself.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace QecReproduction

open Matrix

variable {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]

/-- Project one horizontal layer of a slab edge vector to the `Lx x Ly` torus.
`EX` is the edge in the first (`x`) direction and becomes `rV`; `EY` is the
edge in the second (`y`) direction and becomes `rH`. -/
def layerHoriz (v : OLEdge Lx Ly 2 → ZMod 2) (z : Fin 2) :
    REdge Lx Ly → ZMod 2
  | (x, y, false) => v (olEY x y z)
  | (x, y, true) => v (olEX x y z)

lemma olNextX_eq_add_one (x : Fin Lx) :
    olNextX x = x + 1 := by
  ext
  simp [olNextX, Fin.val_add]

lemma olNextY_eq_add_one (y : Fin Ly) :
    olNextY y = y + 1 := by
  ext
  simp [olNextY, Fin.val_add]

omit [NeZero Lx] [NeZero Ly] in
lemma layerHoriz_rH (v : OLEdge Lx Ly 2 → ZMod 2) (z : Fin 2)
    (x : Fin Lx) (y : Fin Ly) :
    layerHoriz v z (rH x y) = v (olEY x y z) := rfl

omit [NeZero Lx] [NeZero Ly] in
lemma layerHoriz_rV (v : OLEdge Lx Ly 2 → ZMod 2) (z : Fin 2)
    (x : Fin Lx) (y : Fin Ly) :
    layerHoriz v z (rV x y) = v (olEX x y z) := rfl

lemma rFace_layerHoriz_eq (v : OLEdge Lx Ly 2 → ZMod 2) (z : Fin 2)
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

/-- The horizontal slice at a fixed layer is a two-dimensional cocycle. -/
lemma layerHoriz_isCocycle (v : OLEdge Lx Ly 2 → ZMod 2)
    (hx : 3 ≤ Lx) (hy : 3 ≤ Ly)
    (hker : (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=2)).mulVec v = 0)
    (z : Fin 2) : IsCocycle (layerHoriz v z) := by
  intro x y
  rw [rFace_layerHoriz_eq v z hx hy x y]
  have h := congrFun hker (olFXY x y z)
  rw [SlabXDistantFour.hz_apply] at h
  exact h

/-- The inverse graph of `layerHoriz`: a two-dimensional edge lifted to the
fixed horizontal layer `z`. -/
def layerEdge (z : Fin 2) : REdge Lx Ly → OLEdge Lx Ly 2
  | (x, y, false) => olEY x y z
  | (x, y, true) => olEX x y z

omit [NeZero Lx] [NeZero Ly] in
lemma layerHoriz_eq_layerEdge (v : OLEdge Lx Ly 2 → ZMod 2) (z : Fin 2)
    (e : REdge Lx Ly) :
    layerHoriz v z e = v (layerEdge z e) := by
  rcases e with ⟨x, y, b⟩
  cases b <;> rfl

omit [NeZero Lx] [NeZero Ly] in
lemma layerEdge_injective (z : Fin 2) : Function.Injective (layerEdge (Lx:=Lx) (Ly:=Ly) z) := by
  intro e1 e2 h
  rcases e1 with ⟨x1, y1, b1⟩
  rcases e2 with ⟨x2, y2, b2⟩
  cases b1 <;> cases b2 <;> simp [layerEdge, olEX, olEY] at h ⊢
  all_goals exact h

omit [NeZero Lx] [NeZero Ly] in
lemma layerEdge_z_eq {z z' : Fin 2} {e e' : REdge Lx Ly}
    (h : layerEdge (Lx:=Lx) (Ly:=Ly) z e = layerEdge (Lx:=Lx) (Ly:=Ly) z' e') :
    z = z' := by
  rcases e with ⟨x, y, b⟩
  rcases e' with ⟨x', y', b'⟩
  cases b <;> cases b' <;> simp [layerEdge, olEX, olEY] at h
  · exact h.2.2
  · exact h.2.2

/-- Support of an edge vector in the slab. -/
def olBitSupport {Lz : Nat} (v : OLEdge Lx Ly Lz → ZMod 2) :
    Finset (OLEdge Lx Ly Lz) :=
  Finset.univ.filter (fun e => v e ≠ 0)

omit [NeZero Lx] [NeZero Ly] in
lemma olBitSupport_card {Lz : Nat} (v : OLEdge Lx Ly Lz → ZMod 2) :
    (olBitSupport (Lx:=Lx) (Ly:=Ly) v).card = olBitWeight v := rfl

omit [NeZero Lx] [NeZero Ly] in
lemma layerLift_subset (v : OLEdge Lx Ly 2 → ZMod 2) (z : Fin 2) :
    (rSupport (layerHoriz v z)).image (layerEdge (Lx:=Lx) (Ly:=Ly) z) ⊆
      olBitSupport (Lx:=Lx) (Ly:=Ly) v := by
  intro e he
  rcases Finset.mem_image.mp he with ⟨q, hq, rfl⟩
  have hq' : layerHoriz v z q ≠ 0 := (Finset.mem_filter.mp hq).2
  simpa [olBitSupport, layerHoriz_eq_layerEdge] using hq'

omit [NeZero Lx] [NeZero Ly] in
lemma layerLift_disjoint (v : OLEdge Lx Ly 2 → ZMod 2) :
    Disjoint
      ((rSupport (layerHoriz v (0 : Fin 2))).image
        (layerEdge (Lx:=Lx) (Ly:=Ly) (0 : Fin 2)))
      ((rSupport (layerHoriz v (1 : Fin 2))).image
        (layerEdge (Lx:=Lx) (Ly:=Ly) (1 : Fin 2))) := by
  rw [Finset.disjoint_left]
  intro e h0 h1
  rcases Finset.mem_image.mp h0 with ⟨q0, _, hq0⟩
  rcases Finset.mem_image.mp h1 with ⟨q1, _, hq1⟩
  have hz : (0 : Fin 2) = 1 := by
    apply layerEdge_z_eq
    exact hq0.trans hq1.symm
  exact (by decide : (0 : Fin 2) ≠ 1) hz

omit [NeZero Lx] [NeZero Ly] in
lemma layerHoriz_weight_sum_le (v : OLEdge Lx Ly 2 → ZMod 2) :
    rWeight (layerHoriz v (0 : Fin 2)) +
      rWeight (layerHoriz v (1 : Fin 2)) ≤ olBitWeight v := by
  let s0 := (rSupport (layerHoriz v (0 : Fin 2))).image
    (layerEdge (Lx:=Lx) (Ly:=Ly) (0 : Fin 2))
  let s1 := (rSupport (layerHoriz v (1 : Fin 2))).image
    (layerEdge (Lx:=Lx) (Ly:=Ly) (1 : Fin 2))
  have hdisj : Disjoint s0 s1 := layerLift_disjoint v
  have hsub : s0 ∪ s1 ⊆ olBitSupport (Lx:=Lx) (Ly:=Ly) v := by
    intro e he
    rcases Finset.mem_union.mp he with he0 | he1
    · exact layerLift_subset v 0 he0
    · exact layerLift_subset v 1 he1
  have hcard0 : s0.card = rWeight (layerHoriz v (0 : Fin 2)) := by
    dsimp [s0, rWeight]
    rw [Finset.card_image_of_injective _ (layerEdge_injective (0 : Fin 2))]
  have hcard1 : s1.card = rWeight (layerHoriz v (1 : Fin 2)) := by
    dsimp [s1, rWeight]
    rw [Finset.card_image_of_injective _ (layerEdge_injective (1 : Fin 2))]
  have hunion : (s0 ∪ s1).card = s0.card + s1.card :=
    Finset.card_union_of_disjoint hdisj
  have hle : (s0 ∪ s1).card ≤ (olBitSupport (Lx:=Lx) (Ly:=Ly) v).card :=
    Finset.card_le_card hsub
  calc
    rWeight (layerHoriz v (0 : Fin 2)) + rWeight (layerHoriz v (1 : Fin 2))
        = s0.card + s1.card := by rw [hcard0, hcard1]
    _ = (s0 ∪ s1).card := by rw [hunion]
    _ ≤ (olBitSupport (Lx:=Lx) (Ly:=Ly) v).card := hle
    _ = olBitWeight v := olBitSupport_card v


/-- Two-dimensional coboundary of a vertex potential on the periodic rectangle. -/
def rCoboundary (f : Fin Lx → Fin Ly → ZMod 2) : REdge Lx Ly → ZMod 2
  | (x, y, false) => f x y + f x (y + 1)
  | (x, y, true) => f x y + f (x + 1) y

lemma rCoboundary_rH (f : Fin Lx → Fin Ly → ZMod 2) (x : Fin Lx) (y : Fin Ly) :
    rCoboundary f (rH x y) = f x y + f x (y + 1) := rfl

lemma rCoboundary_rV (f : Fin Lx → Fin Ly → ZMod 2) (x : Fin Lx) (y : Fin Ly) :
    rCoboundary f (rV x y) = f x y + f (x + 1) y := rfl

/-- The `FXZ` face at the unique z-interval gives the sum of the two `EX`
coefficients as the corresponding two-dimensional coboundary of the `EZ`
coefficient. -/
lemma layer_sum_FXZ_eq {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]
    (hx : 3 ≤ Lx) {v : OLEdge Lx Ly 2 → ZMod 2}
    (hker : (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=2)).mulVec v = 0)
    (x : Fin Lx) (y : Fin Ly) :
    v (olEX x y (0 : Fin 2)) + v (olEX x y (1 : Fin 2)) =
      v (olEZ (olNextX x) y (0 : Fin (2 - 1))) +
        v (olEZ x y (0 : Fin (2 - 1))) := by
  have hface := congrFun hker (olFXZ x y (0 : Fin (2 - 1)))
  rw [SlabXDistantFour.hz_apply] at hface
  simp [olFXZ, olFaceBoundary, olZ, olZSucc] at hface
  rw [Finset.sum_insert (by simp [olEZ, olEX])] at hface
  rw [Finset.sum_insert (by simp [olEZ, olEX]; simpa using olNextX_ne hx x)] at hface
  rw [Finset.sum_insert (by simp [olEZ, olEX])] at hface
  simp only [Finset.sum_singleton] at hface
  have h' : (v (olEX x y (0 : Fin 2)) + v (olEX x y (1 : Fin 2))) +
      (v (olEZ (olNextX x) y (0 : Fin (2 - 1))) +
        v (olEZ x y (0 : Fin (2 - 1)))) = 0 := by
    rw [show (v (olEX x y (0 : Fin 2)) + v (olEX x y (1 : Fin 2))) +
        (v (olEZ (olNextX x) y (0 : Fin (2 - 1))) +
          v (olEZ x y (0 : Fin (2 - 1)))) =
        v (olEX x y (0 : Fin 2)) +
          (v (olEZ (olNextX x) y (0 : Fin (2 - 1))) +
            (v (olEX x y (1 : Fin 2)) + v (olEZ x y (0 : Fin (2 - 1))))) by abel]
    exact hface
  exact eq_of_add_eq_zero_zmod2 h'

/-- The `FYZ` face at the unique z-interval gives the analogous relation for
`EY`. -/
lemma layer_sum_FYZ_eq {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]
    (hy : 3 ≤ Ly) {v : OLEdge Lx Ly 2 → ZMod 2}
    (hker : (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=2)).mulVec v = 0)
    (x : Fin Lx) (y : Fin Ly) :
    v (olEY x y (0 : Fin 2)) + v (olEY x y (1 : Fin 2)) =
      v (olEZ x (olNextY y) (0 : Fin (2 - 1))) +
        v (olEZ x y (0 : Fin (2 - 1))) := by
  have hface := congrFun hker (olFYZ x y (0 : Fin (2 - 1)))
  rw [SlabXDistantFour.hz_apply] at hface
  simp [olFYZ, olFaceBoundary, olZ, olZSucc] at hface
  rw [Finset.sum_insert (by simp [olEZ, olEY])] at hface
  rw [Finset.sum_insert (by simp [olEZ, olEY]; simpa using olNextY_ne hy y)] at hface
  rw [Finset.sum_insert (by simp [olEZ, olEY])] at hface
  simp only [Finset.sum_singleton] at hface
  have h' : (v (olEY x y (0 : Fin 2)) + v (olEY x y (1 : Fin 2))) +
      (v (olEZ x (olNextY y) (0 : Fin (2 - 1))) +
        v (olEZ x y (0 : Fin (2 - 1)))) = 0 := by
    rw [show (v (olEY x y (0 : Fin 2)) + v (olEY x y (1 : Fin 2))) +
        (v (olEZ x (olNextY y) (0 : Fin (2 - 1))) +
          v (olEZ x y (0 : Fin (2 - 1)))) =
        v (olEY x y (0 : Fin 2)) +
          (v (olEZ x (olNextY y) (0 : Fin (2 - 1))) +
            (v (olEY x y (1 : Fin 2)) + v (olEZ x y (0 : Fin (2 - 1))))) by abel]
    exact hface
  exact eq_of_add_eq_zero_zmod2 h'

/-- The difference of the two horizontal layers is a two-dimensional
coboundary.  In characteristic two this is written as the sum of the two
slices. -/
lemma layer_diff_eq_coboundary {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]
    (hx : 3 ≤ Lx) (hy : 3 ≤ Ly) {v : OLEdge Lx Ly 2 → ZMod 2}
    (hker : (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=2)).mulVec v = 0) :
    (fun e : REdge Lx Ly =>
      layerHoriz v (0 : Fin 2) e + layerHoriz v (1 : Fin 2) e) =
      rCoboundary (fun x y => v (olEZ x y (0 : Fin (2 - 1)))) := by
  funext e
  rcases e with ⟨x, y, b⟩
  cases b
  · change v (olEY x y (0 : Fin 2)) + v (olEY x y (1 : Fin 2)) =
      (fun x y => v (olEZ x y (0 : Fin (2 - 1)))) x y +
        (fun x y => v (olEZ x y (0 : Fin (2 - 1)))) x (y + 1)
    rw [layer_sum_FYZ_eq hy hker x y, olNextY_eq_add_one]
    abel
  · change v (olEX x y (0 : Fin 2)) + v (olEX x y (1 : Fin 2)) =
      (fun x y => v (olEZ x y (0 : Fin (2 - 1)))) x y +
        (fun x y => v (olEZ x y (0 : Fin (2 - 1)))) (x + 1) y
    rw [layer_sum_FXZ_eq hx hker x y, olNextX_eq_add_one]
    abel

/-- Existential form of `layer_diff_eq_coboundary`. -/
lemma layer_diff_is_coboundary {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]
    (hx : 3 ≤ Lx) (hy : 3 ≤ Ly) {v : OLEdge Lx Ly 2 → ZMod 2}
    (hker : (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=2)).mulVec v = 0) :
    ∃ f : Fin Lx → Fin Ly → ZMod 2,
      ∀ e : REdge Lx Ly,
        layerHoriz v (0 : Fin 2) e + layerHoriz v (1 : Fin 2) e =
          rCoboundary f e := by
  exact ⟨fun x y => v (olEZ x y (0 : Fin (2 - 1))),
    fun e => congrFun (layer_diff_eq_coboundary hx hy hker) e⟩


lemma rCoboundary_add (f g : Fin Lx → Fin Ly → ZMod 2) :
    rCoboundary (fun x y => f x y + g x y) =
      fun e => rCoboundary f e + rCoboundary g e := by
  funext e
  rcases e with ⟨x, y, b⟩
  cases b <;> simp [rCoboundary, add_assoc, add_left_comm, add_comm]

lemma rCoboundary_add_const (f : Fin Lx → Fin Ly → ZMod 2) (c : ZMod 2) :
    rCoboundary (fun x y => f x y + c) = rCoboundary f := by
  funext e
  rcases e with ⟨x, y, b⟩
  cases b <;> simp [rCoboundary, add_assoc, add_left_comm, add_comm]
  all_goals rw [add_add_self_cancel_zmod2]

lemma rCoboundary_zero_x {g : Fin Lx → Fin Ly → ZMod 2}
    (h : rCoboundary g = 0) (x : Fin Lx) (y : Fin Ly) :
    g x y = g (x + 1) y := by
  have hxy := congrFun h (rV x y)
  rw [rCoboundary_rV] at hxy
  exact eq_of_add_eq_zero_zmod2 hxy

lemma rCoboundary_zero_y {g : Fin Lx → Fin Ly → ZMod 2}
    (h : rCoboundary g = 0) (x : Fin Lx) (y : Fin Ly) :
    g x y = g x (y + 1) := by
  have hxy := congrFun h (rH x y)
  rw [rCoboundary_rH] at hxy
  exact eq_of_add_eq_zero_zmod2 hxy

lemma rCoboundary_zero_const {g : Fin Lx → Fin Ly → ZMod 2}
    (h : rCoboundary g = 0) (x : Fin Lx) (y : Fin Ly) :
    g x y = g 0 0 := by
  cases Lx with
  | zero => exact x.elim0
  | succ nx =>
      cases Ly with
      | zero => exact y.elim0
      | succ ny =>
          have hxstep : ∀ i : Fin (nx + 1), g i y = g (i + 1) y :=
            fun i => rCoboundary_zero_x h i y
          have hxconst := fin_const_of_succ_eq
            (p := fun i : Fin (nx + 1) => g i y) hxstep x
          have hystep : ∀ j : Fin (ny + 1), g 0 j = g 0 (j + 1) :=
            fun j => rCoboundary_zero_y h 0 j
          have hyconst := fin_const_of_succ_eq
            (p := fun j : Fin (ny + 1) => g 0 j) hystep y
          exact hxconst.trans hyconst

lemma olHx_transpose_EX_apply {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]
    (hx : 3 ≤ Lx) (coeff : OLVertex Lx Ly 2 → ZMod 2)
    (x : Fin Lx) (y : Fin Ly) (z : Fin 2) :
    ((Matrix.transpose (olHx (Lx:=Lx) (Ly:=Ly) (Lz:=2))).mulVecLin coeff)
        (olEX x y z) =
      coeff (x, y, z) + coeff (olNextX x, y, z) := by
  simp [Matrix.vecMul, dotProduct, olHx, olEdgeSupport, olEX]
  have hne : (x, y, z) ≠ (olNextX x, y, z) := by
    intro h
    have hxeq : x = olNextX x := by
      simpa using congrArg (fun v : OLVertex Lx Ly 2 => v.1) h
    exact (olNextX_ne hx x) hxeq.symm
  rw [olSum_ite_pair (x, y, z) (olNextX x, y, z) hne coeff]

lemma olHx_transpose_EY_apply {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]
    (hy : 3 ≤ Ly) (coeff : OLVertex Lx Ly 2 → ZMod 2)
    (x : Fin Lx) (y : Fin Ly) (z : Fin 2) :
    ((Matrix.transpose (olHx (Lx:=Lx) (Ly:=Ly) (Lz:=2))).mulVecLin coeff)
        (olEY x y z) =
      coeff (x, y, z) + coeff (x, olNextY y, z) := by
  simp [Matrix.vecMul, dotProduct, olHx, olEdgeSupport, olEY]
  have hne : (x, y, z) ≠ (x, olNextY y, z) := by
    intro h
    have hyeq : y = olNextY y := by
      simpa using congrArg (fun v : OLVertex Lx Ly 2 => v.2.1) h
    exact (olNextY_ne hy y) hyeq.symm
  rw [olSum_ite_pair (x, y, z) (x, olNextY y, z) hne coeff]

lemma olHx_transpose_EZ_zero_apply {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]
    (coeff : OLVertex Lx Ly 2 → ZMod 2) (x : Fin Lx) (y : Fin Ly) :
    ((Matrix.transpose (olHx (Lx:=Lx) (Ly:=Ly) (Lz:=2))).mulVecLin coeff)
        (olEZ x y (0 : Fin (2 - 1))) =
      coeff (x, y, 0) + coeff (x, y, 1) := by
  simp [Matrix.vecMul, dotProduct, olHx, olEdgeSupport, olEZ, olZ, olZSucc]
  rw [olSum_ite_pair (x, y, (0 : Fin 2)) (x, y, (1 : Fin 2))
    (by simp) coeff]


/-- A logical X vector cannot have both horizontal layers in the image of the
two-dimensional coboundary.  Equivalently, at least one of the two layer
cohomology classes is nonzero. -/
lemma layer_class_nonzero_of_logical {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]
    (hx : 3 ≤ Lx) (hy : 3 ≤ Ly) {v : OLEdge Lx Ly 2 → ZMod 2}
    (hker : (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=2)).mulVec v = 0)
    (hnot : v ∉ LinearMap.range
      (Matrix.mulVecLin (olHx (Lx:=Lx) (Ly:=Ly) (Lz:=2))ᵀ)) :
    (¬ ∃ f, layerHoriz v (0 : Fin 2) = rCoboundary f) ∨
      (¬ ∃ f, layerHoriz v (1 : Fin 2) = rCoboundary f) := by
  by_contra h
  have h0ex : ∃ f, layerHoriz v (0 : Fin 2) = rCoboundary f :=
    not_not.mp (not_or.mp h).1
  have h1ex : ∃ f, layerHoriz v (1 : Fin 2) = rCoboundary f :=
    not_not.mp (not_or.mp h).2
  rcases h0ex with ⟨f0, h0⟩
  rcases h1ex with ⟨f1, h1⟩
  let fz : Fin Lx → Fin Ly → ZMod 2 :=
    fun x y => v (olEZ x y (0 : Fin (2 - 1)))
  have hdiff := layer_diff_eq_coboundary hx hy hker
  have hsum : (fun e : REdge Lx Ly =>
      layerHoriz v (0 : Fin 2) e + layerHoriz v (1 : Fin 2) e) =
      rCoboundary (fun x y => f0 x y + f1 x y) := by
    rw [h0, h1]
    exact (rCoboundary_add f0 f1).symm
  let g : Fin Lx → Fin Ly → ZMod 2 :=
    fun x y => f0 x y + f1 x y + fz x y
  have hg : rCoboundary g = 0 := by
    rw [show g = fun x y => (f0 x y + f1 x y) + fz x y by rfl]
    rw [rCoboundary_add]
    rw [show rCoboundary (fun x y => f0 x y + f1 x y) = rCoboundary fz by
      rw [← hsum, hdiff]]
    funext e
    simp [CharTwo.add_self_eq_zero]
  have hgc : ∀ x y, g x y = g 0 0 := rCoboundary_zero_const hg
  let f1' : Fin Lx → Fin Ly → ZMod 2 := fun x y => f1 x y + g 0 0
  have h1' : layerHoriz v (1 : Fin 2) = rCoboundary f1' := by
    rw [h1]
    exact (rCoboundary_add_const f1 (g 0 0)).symm
  have hEZ : ∀ x y, f0 x y + f1' x y = fz x y := by
    intro x y
    have hc := hgc x y
    dsimp [f1', g] at hc ⊢
    calc
      f0 x y + (f1 x y + g 0 0)
          = (f0 x y + f1 x y) + g 0 0 := by abel
      _ = (f0 x y + f1 x y) +
            (f0 x y + f1 x y + fz x y) := by rw [hc]
      _ = fz x y := by rw [add_add_self_cancel_zmod2]
  let coeff : OLVertex Lx Ly 2 → ZMod 2 := fun w =>
    if w.2.2 = (0 : Fin 2) then f0 w.1 w.2.1 else f1' w.1 w.2.1
  have hEq : (Matrix.transpose (olHx (Lx:=Lx) (Ly:=Ly) (Lz:=2))).mulVecLin coeff = v := by
    funext e
    rcases e with ⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, i⟩
    · fin_cases z
      · change ((Matrix.transpose (olHx (Lx:=Lx) (Ly:=Ly) (Lz:=2))).mulVecLin coeff)
            (olEX x y (0 : Fin 2)) = v (olEX x y (0 : Fin 2))
        rw [olHx_transpose_EX_apply hx coeff x y (0 : Fin 2)]
        have hx0 := congrFun h0 (rV x y)
        rw [layerHoriz_rV, rCoboundary_rV] at hx0
        simpa [coeff, olNextX_eq_add_one] using hx0.symm
      · change ((Matrix.transpose (olHx (Lx:=Lx) (Ly:=Ly) (Lz:=2))).mulVecLin coeff)
            (olEX x y (1 : Fin 2)) = v (olEX x y (1 : Fin 2))
        rw [olHx_transpose_EX_apply hx coeff x y (1 : Fin 2)]
        have hx1 := congrFun h1' (rV x y)
        rw [layerHoriz_rV, rCoboundary_rV] at hx1
        simpa [coeff, olNextX_eq_add_one] using hx1.symm
    · fin_cases z
      · change ((Matrix.transpose (olHx (Lx:=Lx) (Ly:=Ly) (Lz:=2))).mulVecLin coeff)
            (olEY x y (0 : Fin 2)) = v (olEY x y (0 : Fin 2))
        rw [olHx_transpose_EY_apply hy coeff x y (0 : Fin 2)]
        have hy0 := congrFun h0 (rH x y)
        rw [layerHoriz_rH, rCoboundary_rH] at hy0
        simpa [coeff, olNextY_eq_add_one] using hy0.symm
      · change ((Matrix.transpose (olHx (Lx:=Lx) (Ly:=Ly) (Lz:=2))).mulVecLin coeff)
            (olEY x y (1 : Fin 2)) = v (olEY x y (1 : Fin 2))
        rw [olHx_transpose_EY_apply hy coeff x y (1 : Fin 2)]
        have hy1 := congrFun h1' (rH x y)
        rw [layerHoriz_rH, rCoboundary_rH] at hy1
        simpa [coeff, olNextY_eq_add_one] using hy1.symm
    · have hi : i = (0 : Fin (2 - 1)) := by
        ext
        omega
      subst i
      change ((Matrix.transpose (olHx (Lx:=Lx) (Ly:=Ly) (Lz:=2))).mulVecLin coeff)
          (olEZ x y (0 : Fin (2 - 1))) = v (olEZ x y (0 : Fin (2 - 1)))
      rw [olHx_transpose_EZ_zero_apply coeff x y]
      simp [coeff, fz, hEZ x y]
  exact hnot ⟨coeff, hEq⟩


lemma isCoboundary_rCoboundary (f : Fin Lx → Fin Ly → ZMod 2) :
    IsCoboundary (rCoboundary f) := by
  refine ⟨fun v => f v.1 v.2, ?_, ?_⟩
  · intro x y
    rfl
  · intro x y
    rfl

lemma rCoboundary_of_isCoboundary {u : REdge Lx Ly → ZMod 2}
    (h : IsCoboundary u) :
    ∃ f : Fin Lx → Fin Ly → ZMod 2, u = rCoboundary f := by
  rcases h with ⟨φ, hH, hV⟩
  refine ⟨fun x y => φ (x, y), ?_⟩
  funext e
  rcases e with ⟨x, y, b⟩
  cases b
  · simpa [rCoboundary, rH] using hH x y
  · simpa [rCoboundary, rV] using hV x y

lemma isCoboundary_add {u w : REdge Lx Ly → ZMod 2}
    (hu : IsCoboundary u) (hw : IsCoboundary w) :
    IsCoboundary (fun e => u e + w e) := by
  rcases hu with ⟨φ, hH, hV⟩
  rcases hw with ⟨ψ, kH, kV⟩
  refine ⟨fun v => φ v + ψ v, ?_, ?_⟩
  · intro x y
    simp [hH x y, kH x y, add_assoc, add_left_comm, add_comm]
  · intro x y
    simp [hV x y, kV x y, add_assoc, add_left_comm, add_comm]

lemma layer_class_both_nonzero_of_logical {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]
    (hx : 3 ≤ Lx) (hy : 3 ≤ Ly) {v : OLEdge Lx Ly 2 → ZMod 2}
    (hker : (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=2)).mulVec v = 0)
    (hnot : v ∉ LinearMap.range
      (Matrix.mulVecLin (olHx (Lx:=Lx) (Ly:=Ly) (Lz:=2))ᵀ)) :
    ¬ IsCoboundary (layerHoriz v (0 : Fin 2)) ∧
      ¬ IsCoboundary (layerHoriz v (1 : Fin 2)) := by
  have hdisj := layer_class_nonzero_of_logical hx hy hker hnot
  have hdiff0 := layer_diff_is_coboundary hx hy hker
  rcases hdiff0 with ⟨fz, hz⟩
  have hdiff : IsCoboundary
      (fun e : REdge Lx Ly =>
        layerHoriz v (0 : Fin 2) e + layerHoriz v (1 : Fin 2) e) := by
    have hfun : (fun e : REdge Lx Ly =>
        layerHoriz v (0 : Fin 2) e + layerHoriz v (1 : Fin 2) e) =
        rCoboundary fz := by
      funext e
      exact hz e
    rw [hfun]
    exact isCoboundary_rCoboundary fz
  constructor
  · intro hc0
    have hc1 : IsCoboundary (layerHoriz v (1 : Fin 2)) := by
      rw [show layerHoriz v (1 : Fin 2) =
        (fun e => (layerHoriz v (0 : Fin 2) e +
          layerHoriz v (1 : Fin 2) e) + layerHoriz v (0 : Fin 2) e) by
        funext e
        have hcalc : (layerHoriz v (0 : Fin 2) e +
            layerHoriz v (1 : Fin 2) e) + layerHoriz v (0 : Fin 2) e =
            layerHoriz v (1 : Fin 2) e := by
          calc
            (layerHoriz v (0 : Fin 2) e + layerHoriz v (1 : Fin 2) e) +
                layerHoriz v (0 : Fin 2) e
                = layerHoriz v (1 : Fin 2) e +
                    (layerHoriz v (0 : Fin 2) e +
                      layerHoriz v (0 : Fin 2) e) := by abel
            _ = layerHoriz v (1 : Fin 2) e := by
                  rw [CharTwo.add_self_eq_zero, add_zero]
        exact hcalc.symm]
      exact isCoboundary_add hdiff hc0
    exact hdisj.elim (fun hn0 => hn0 (rCoboundary_of_isCoboundary hc0))
      (fun hn1 => hn1 (rCoboundary_of_isCoboundary hc1))
  · intro hc1
    have hc0 : IsCoboundary (layerHoriz v (0 : Fin 2)) := by
      rw [show layerHoriz v (0 : Fin 2) =
        (fun e => (layerHoriz v (0 : Fin 2) e +
          layerHoriz v (1 : Fin 2) e) + layerHoriz v (1 : Fin 2) e) by
        funext e
        have hcalc : (layerHoriz v (0 : Fin 2) e +
            layerHoriz v (1 : Fin 2) e) + layerHoriz v (1 : Fin 2) e =
            layerHoriz v (0 : Fin 2) e := by
          calc
            (layerHoriz v (0 : Fin 2) e + layerHoriz v (1 : Fin 2) e) +
                layerHoriz v (1 : Fin 2) e
                = layerHoriz v (0 : Fin 2) e +
                    (layerHoriz v (1 : Fin 2) e +
                      layerHoriz v (1 : Fin 2) e) := by abel
            _ = layerHoriz v (0 : Fin 2) e := by
                  rw [CharTwo.add_self_eq_zero, add_zero]
        exact hcalc.symm]
      exact isCoboundary_add hdiff hc1
    exact hdisj.elim (fun hn0 => hn0 (rCoboundary_of_isCoboundary hc0))
      (fun hn1 => hn1 (rCoboundary_of_isCoboundary hc1))


/-- Exact `Lz = 2` slab X-distance lower bound: every nonzero logical X vector
has weight at least `2 * min Lx Ly`. -/
theorem slab_LxLy2_dX_ge_two_min {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]
    (hx : 3 ≤ Lx) (hy : 3 ≤ Ly) {v : OLEdge Lx Ly 2 → ZMod 2}
    (hker : (olHz (Lx:=Lx) (Ly:=Ly) (Lz:=2)).mulVec v = 0)
    (hne : v ≠ 0)
    (hnot : v ∉ LinearMap.range
      (Matrix.mulVecLin (olHx (Lx:=Lx) (Ly:=Ly) (Lz:=2))ᵀ)) :
    2 * min Lx Ly ≤ olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=2) v := by
  have _ : v ≠ 0 := hne
  have hboth := layer_class_both_nonzero_of_logical hx hy hker hnot
  have hcoch0 := layerHoriz_isCocycle (v:=v) hx hy hker (0 : Fin 2)
  have hcoch1 := layerHoriz_isCocycle (v:=v) hx hy hker (1 : Fin 2)
  have hw0 : min Lx Ly ≤ rWeight (layerHoriz v (0 : Fin 2)) :=
    torus_cocycle_weight_ge_min (Lx:=Lx) (Ly:=Ly) hx hy hcoch0
      ⟨hcoch0, hboth.1⟩
  have hw1 : min Lx Ly ≤ rWeight (layerHoriz v (1 : Fin 2)) :=
    torus_cocycle_weight_ge_min (Lx:=Lx) (Ly:=Ly) hx hy hcoch1
      ⟨hcoch1, hboth.2⟩
  calc
    2 * min Lx Ly = min Lx Ly + min Lx Ly := by ring
    _ ≤ rWeight (layerHoriz v (0 : Fin 2)) +
          rWeight (layerHoriz v (1 : Fin 2)) := Nat.add_le_add hw0 hw1
    _ ≤ olBitWeight (Lx:=Lx) (Ly:=Ly) (Lz:=2) v :=
      layerHoriz_weight_sum_le v

end QecReproduction
