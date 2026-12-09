module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic

/-!
# Toric L=5 winding interface (research slice)

This file starts the user-space, non-Frozen winding proof for the toric L=5
code.  It uses a local 5×5 edge model (`H r c` / `V r c`) rather than any
Frozen coding API.  A vector satisfying `IsXCycle` has even parity on every
plaquette; the row/column windings are the candidate homology functionals.

The file also defines the matrix interfaces `B` (incidence), `F` (face
boundary) and `W` (two winding rows), proves `W_mulVec_F_row`, and compiles a
24-edge comb-tree minor `Bsub` giving `24 ≤ B.rank`, and the all-rows sum
identity `B_row_sum`.  It proves
the local cycle parity model, an explicit 24-edge primal spanning tree
(`treeEdges`, with `treeEdges_card = 24`) and vertex potential `treeX`, the
tree-edge recurrences, all-edge propagation `treeX_edge_relation`, the
face-span equality `zero_winding_face_span` (`Z = Σ_f treeX Z f • F.row f`),
and the local low-weight exclusion
`weight_ge_five_of_isXCycle_not_faceSpan`.  It also contains the dual edge swap
and its row correspondences, but does **not** yet connect the local
`Edge`/`Face` model to `CssToric5`'s `Fin 50` matrices or prove
`cssDistance toric5 >= 5`; that bridge and the dual-side lower bound remain
residual.  The primal vertex-degree equivalence is not separately formalized;
`IsXCycle` is the local face-parity form of the dual-cycle condition.  No
certificate is changed.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace QecReproduction.Toric5Winding

abbrev Edge := Fin 5 × Fin 5 × Bool

def H (r c : Fin 5) : Edge := (r, c, false)
def V (r c : Fin 5) : Edge := (r, c, true)

def rowSum (r : Fin 5) (x : Edge → ZMod 2) : ZMod 2 :=
  ∑ c, x (H r c)

def colSum (c : Fin 5) (x : Edge → ZMod 2) : ZMod 2 :=
  ∑ r, x (V r c)

/-- An X-support is a cycle when every primal plaquette has even boundary
parity.  This is the local dual-graph cycle condition. -/
def IsXCycle (x : Edge → ZMod 2) : Prop :=
  ∀ r c, x (H r c) + x (H (r + 1) c) + x (V r c) + x (V r (c + 1)) = 0

/-- Source contract for `QecReproduction.Toric5Winding.rowSum_eq_succ` with the stated hypotheses. -/
lemma rowSum_eq_succ (x : Edge → ZMod 2) (hx : IsXCycle x) (r : Fin 5) :
    rowSum r x = rowSum (r + 1) x := by
  have hsum : (∑ c : Fin 5,
      (x (H r c) + x (H (r + 1) c) + x (V r c) + x (V r (c + 1)))) = 0 := by
    exact Finset.sum_eq_zero (fun c _ => hx r c)
  have hv : (∑ c : Fin 5, x (V r (c + 1))) = ∑ c : Fin 5, x (V r c) := by
    simpa using (Fintype.sum_bijective (fun c : Fin 5 => c + 1)
      (AddGroup.addRight_bijective (1 : Fin 5))
      (fun c : Fin 5 => x (V r (c + 1)))
      (fun c : Fin 5 => x (V r c))
      (fun c => rfl))
  have hsum' : rowSum r x + rowSum (r + 1) x +
      (∑ c : Fin 5, x (V r c)) + (∑ c : Fin 5, x (V r (c + 1))) = 0 := by
    simpa [rowSum, Finset.sum_add_distrib, add_assoc, add_comm, add_left_comm] using hsum
  have h : rowSum r x + rowSum (r + 1) x = 0 := by
    rw [hv] at hsum'
    have hvv : (∑ c : Fin 5, x (V r c)) + (∑ c : Fin 5, x (V r c)) = 0 :=
      CharTwo.add_self_eq_zero _
    -- hsum' is a sum of four terms; the two equal V sums cancel.
    simpa [hvv, add_assoc, add_comm, add_left_comm] using hsum'
  have hneg := eq_neg_of_add_eq_zero_left h
  simpa using hneg

/-- Source contract for `QecReproduction.Toric5Winding.colSum_eq_succ` with the stated hypotheses. -/
lemma colSum_eq_succ (x : Edge → ZMod 2) (hx : IsXCycle x) (c : Fin 5) :
    colSum c x = colSum (c + 1) x := by
  have hsum : (∑ r : Fin 5,
      (x (H r c) + x (H (r + 1) c) + x (V r c) + x (V r (c + 1)))) = 0 := by
    exact Finset.sum_eq_zero (fun r _ => hx r c)
  have hh : (∑ r : Fin 5, x (H (r + 1) c)) = ∑ r : Fin 5, x (H r c) := by
    simpa using (Fintype.sum_bijective (fun r : Fin 5 => r + 1)
      (AddGroup.addRight_bijective (1 : Fin 5))
      (fun r : Fin 5 => x (H (r + 1) c))
      (fun r : Fin 5 => x (H r c))
      (fun r => rfl))
  have hsum' : colSum c x + colSum (c + 1) x +
      (∑ r : Fin 5, x (H r c)) + (∑ r : Fin 5, x (H (r + 1) c)) = 0 := by
    simpa [colSum, Finset.sum_add_distrib, add_assoc, add_comm, add_left_comm] using hsum
  have h : colSum c x + colSum (c + 1) x = 0 := by
    rw [hh] at hsum'
    have hhh : (∑ r : Fin 5, x (H r c)) + (∑ r : Fin 5, x (H r c)) = 0 :=
      CharTwo.add_self_eq_zero _
    simpa [hhh, add_assoc, add_comm, add_left_comm] using hsum'
  have hneg := eq_neg_of_add_eq_zero_left h
  simpa using hneg

/-- Source contract for `QecReproduction.Toric5Winding.rowSum_eq_zero` with the stated hypotheses. -/
lemma rowSum_eq_zero (x : Edge → ZMod 2) (hx : IsXCycle x) (r : Fin 5) :
    rowSum r x = rowSum 0 x := by
  have h01 := rowSum_eq_succ x hx 0
  have h12 := rowSum_eq_succ x hx 1
  have h23 := rowSum_eq_succ x hx 2
  have h34 := rowSum_eq_succ x hx 3
  fin_cases r <;> simp [h01, h12, h23, h34]

/-- Source contract for `QecReproduction.Toric5Winding.colSum_eq_zero` with the stated hypotheses. -/
lemma colSum_eq_zero (x : Edge → ZMod 2) (hx : IsXCycle x) (c : Fin 5) :
    colSum c x = colSum 0 x := by
  have h01 := colSum_eq_succ x hx 0
  have h12 := colSum_eq_succ x hx 1
  have h23 := colSum_eq_succ x hx 2
  have h34 := colSum_eq_succ x hx 3
  fin_cases c <;> simp [h01, h12, h23, h34]

def support (x : Edge → ZMod 2) : Finset Edge :=
  Finset.univ.filter fun e => x e ≠ 0

def weight (x : Edge → ZMod 2) : Nat := (support x).card



/-! ## Explicit winding cycles and the weight lower bound -/

def hCycle (e : Edge) : ZMod 2 :=
  if e = H 0 0 ∨ e = H 1 0 ∨ e = H 2 0 ∨ e = H 3 0 ∨ e = H 4 0 then 1 else 0

def vCycle (e : Edge) : ZMod 2 :=
  if e = V 0 0 ∨ e = V 0 1 ∨ e = V 0 2 ∨ e = V 0 3 ∨ e = V 0 4 then 1 else 0

/-- Source contract for `QecReproduction.Toric5Winding.hCycle_isCycle` with the stated hypotheses. -/
lemma hCycle_isCycle : IsXCycle hCycle := by
  intro r c
  fin_cases r <;> fin_cases c <;> decide

/-- Source contract for `QecReproduction.Toric5Winding.vCycle_isCycle` with the stated hypotheses. -/
lemma vCycle_isCycle : IsXCycle vCycle := by
  intro r c
  fin_cases r <;> fin_cases c <;> decide

def winding (x : Edge → ZMod 2) : ZMod 2 × ZMod 2 :=
  (rowSum 0 x, colSum 0 x)

/-- Source contract for `QecReproduction.Toric5Winding.hCycle_winding` with the stated hypotheses. -/
lemma hCycle_winding : winding hCycle = (1, 0) := by
  decide

/-- Source contract for `QecReproduction.Toric5Winding.vCycle_winding` with the stated hypotheses. -/
lemma vCycle_winding : winding vCycle = (0, 1) := by
  decide

/-- Source contract for `QecReproduction.Toric5Winding.hCycle_weight` with the stated hypotheses. -/
lemma hCycle_weight : weight hCycle = 5 := by
  decide

/-- Source contract for `QecReproduction.Toric5Winding.vCycle_weight` with the stated hypotheses. -/
lemma vCycle_weight : weight vCycle = 5 := by
  decide

/-- Source contract for `QecReproduction.Toric5Winding.IsXCycle.zero` with the stated hypotheses. -/
lemma IsXCycle.zero : IsXCycle (fun _ : Edge => 0) := by
  intro r c
  simp

/-- Source contract for `QecReproduction.Toric5Winding.exists_h_edge_of_rowSum_ne_zero` with the stated hypotheses. -/
lemma exists_h_edge_of_rowSum_ne_zero (x : Edge → ZMod 2) (r : Fin 5)
    (h : rowSum r x ≠ 0) : ∃ c, x (H r c) ≠ 0 := by
  simpa [rowSum] using (Finset.exists_ne_zero_of_sum_ne_zero h)

/-- Source contract for `QecReproduction.Toric5Winding.exists_v_edge_of_colSum_ne_zero` with the stated hypotheses. -/
lemma exists_v_edge_of_colSum_ne_zero (x : Edge → ZMod 2) (c : Fin 5)
    (h : colSum c x ≠ 0) : ∃ r, x (V r c) ≠ 0 := by
  simpa [colSum] using (Finset.exists_ne_zero_of_sum_ne_zero h)

/-- Source contract for `QecReproduction.Toric5Winding.weight_ge_five_of_rowSum_ne_zero` with the stated hypotheses. -/
lemma weight_ge_five_of_rowSum_ne_zero (x : Edge → ZMod 2) (hx : IsXCycle x)
    (h0 : rowSum 0 x ≠ 0) : 5 ≤ weight x := by
  have hrows : ∀ r : Fin 5, rowSum r x ≠ 0 := by
    intro r
    have hr := rowSum_eq_zero x hx r
    simpa [hr] using h0
  let c (r : Fin 5) := Classical.choose (exists_h_edge_of_rowSum_ne_zero x r (hrows r))
  let f : Fin 5 → Edge := fun r => H r (c r)
  have hc : ∀ r, x (f r) ≠ 0 := by
    intro r
    exact Classical.choose_spec (exists_h_edge_of_rowSum_ne_zero x r (hrows r))
  have hsubset : Finset.univ.image f ⊆ support x := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨r, _, rfl⟩
    simpa [support] using hc r
  have hinj : Function.Injective f := by
    intro r s hrs
    have hval := congrArg (fun e : Edge => e.1) hrs
    simpa [f, H] using hval
  have hcard : (Finset.univ.image f).card ≤ (support x).card :=
    Finset.card_le_card hsubset
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hcard
  simpa [weight] using hcard

/-- Source contract for `QecReproduction.Toric5Winding.weight_ge_five_of_colSum_ne_zero` with the stated hypotheses. -/
lemma weight_ge_five_of_colSum_ne_zero (x : Edge → ZMod 2) (hx : IsXCycle x)
    (h0 : colSum 0 x ≠ 0) : 5 ≤ weight x := by
  have hcols : ∀ c : Fin 5, colSum c x ≠ 0 := by
    intro c
    have hc := colSum_eq_zero x hx c
    simpa [hc] using h0
  let r (c : Fin 5) := Classical.choose (exists_v_edge_of_colSum_ne_zero x c (hcols c))
  let f : Fin 5 → Edge := fun c => V (r c) c
  have hc : ∀ c, x (f c) ≠ 0 := by
    intro c
    exact Classical.choose_spec (exists_v_edge_of_colSum_ne_zero x c (hcols c))
  have hsubset : Finset.univ.image f ⊆ support x := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨c, _, rfl⟩
    simpa [support] using hc c
  have hinj : Function.Injective f := by
    intro c d hcd
    have hval := congrArg (fun e : Edge => e.2.1) hcd
    simpa [f, V] using hval
  have hcard : (Finset.univ.image f).card ≤ (support x).card :=
    Finset.card_le_card hsubset
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hcard
  simpa [weight] using hcard

/-- Source contract for `QecReproduction.Toric5Winding.weight_ge_five_of_winding_ne_zero` with the stated hypotheses. -/
lemma weight_ge_five_of_winding_ne_zero (x : Edge → ZMod 2) (hx : IsXCycle x)
    (h : winding x ≠ (0, 0)) : 5 ≤ weight x := by
  by_cases hrow : rowSum 0 x = 0
  · have hcol : colSum 0 x ≠ 0 := by
      intro hcol
      apply h
      simp [winding, hrow, hcol]
    exact weight_ge_five_of_colSum_ne_zero x hx hcol
  · exact weight_ge_five_of_rowSum_ne_zero x hx hrow


/-! ## Star (dual-face) boundaries have zero winding -/

def starSupport (r c : Fin 5) : Finset Edge :=
  {H r c, H r (c - 1), V r c, V (r - 1) c}

def star (r c : Fin 5) : Edge → ZMod 2 :=
  fun e => if e ∈ starSupport r c then 1 else 0

/-- Source contract for `QecReproduction.Toric5Winding.star_isCycle` with the stated hypotheses. -/
lemma star_isCycle (r c : Fin 5) : IsXCycle (star r c) := by
  intro a b
  fin_cases r <;> fin_cases c <;> fin_cases a <;> fin_cases b <;> decide

/-- Source contract for `QecReproduction.Toric5Winding.star_winding_zero` with the stated hypotheses. -/
lemma star_winding_zero (r c : Fin 5) : winding (star r c) = (0, 0) := by
  fin_cases r <;> fin_cases c <;> decide


/-! ## Matrix interfaces used by the dimension proof attempt -/

abbrev Face := Fin 5 × Fin 5

/-- Dual-graph incidence matrix: one row per face/vertex, one column per edge. -/
def B : Matrix Face Edge (ZMod 2) :=
  fun f e =>
    match e with
    | (r, c, false) => if f = (r, c) ∨ f = (r - 1, c) then 1 else 0
    | (r, c, true) => if f = (r, c) ∨ f = (r, c - 1) then 1 else 0

/-- Face-boundary matrix: rows are the four-edge star boundaries. -/
def F : Matrix Face Edge (ZMod 2) :=
  fun f e => star f.1 f.2 e

/-- Two winding rows: fixed row of H edges and fixed column of V edges. -/
def W : Matrix (Fin 2) Edge (ZMod 2) :=
  fun i e =>
    if i = 0 then
      (if ∃ c : Fin 5, e = H 0 c then 1 else 0)
    else
      (if ∃ r : Fin 5, e = V r 0 then 1 else 0)

/-- Source contract for `QecReproduction.Toric5Winding.W_mulVec_F_row` with the stated hypotheses. -/
lemma W_mulVec_F_row (f : Face) : Matrix.mulVec W (fun e => F f e) = 0 := by
  rcases f with ⟨r, c⟩
  fin_cases r <;> fin_cases c <;> decide


/-! ## Explicit rooted-tree minors for the B/F rank lower bounds -/

def bRows24 : Fin 24 → Face :=
  ![(0, 1), (0, 2), (0, 3), (0, 4),
    (1, 0), (1, 1), (1, 2), (1, 3), (1, 4),
    (2, 0), (2, 1), (2, 2), (2, 3), (2, 4),
    (3, 0), (3, 1), (3, 2), (3, 3), (3, 4),
    (4, 0), (4, 1), (4, 2), (4, 3), (4, 4)]

def bCols24 : Fin 24 → Edge :=
  ![V 0 1, V 0 2, V 0 3, V 0 4,
    H 1 0, V 1 1, V 1 2, V 1 3, V 1 4,
    H 2 0, V 2 1, V 2 2, V 2 3, V 2 4,
    H 3 0, V 3 1, V 3 2, V 3 3, V 3 4,
    H 4 0, V 4 1, V 4 2, V 4 3, V 4 4]

def fCols24 : Fin 24 → Edge :=
  ![H 0 0, H 0 1, H 0 2, H 0 3,
    V 1 0, H 1 0, H 1 1, H 1 2, H 1 3,
    V 2 0, H 2 0, H 2 1, H 2 2, H 2 3,
    V 3 0, H 3 0, H 3 1, H 3 2, H 3 3,
    V 4 0, H 4 0, H 4 1, H 4 2, H 4 3]

def Bsub : Matrix (Fin 24) (Fin 24) (ZMod 2) := B.submatrix bRows24 bCols24
/-- Source contract for `QecReproduction.Toric5Winding.Bsub_block` with the stated hypotheses. -/
lemma Bsub_block : Bsub.BlockTriangular id := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [Bsub, bRows24, bCols24, B, H, V]

/-- Source contract for `QecReproduction.Toric5Winding.Bsub_diag` with the stated hypotheses. -/
lemma Bsub_diag : ∀ i : Fin 24, Bsub i i = 1 := by
  intro i
  fin_cases i <;> decide

/-- Source contract for `QecReproduction.Toric5Winding.Bsub_det` with the stated hypotheses. -/
lemma Bsub_det : Bsub.det ≠ 0 := by
  rw [Matrix.det_of_isUpperTriangular Bsub_block]
  simp [Bsub_diag]

/-- Source contract for `QecReproduction.Toric5Winding.Bsub_rank` with the stated hypotheses. -/
lemma Bsub_rank : Bsub.rank = 24 := by
  have hunit : IsUnit Bsub := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr Bsub_det
  calc
    Bsub.rank = Fintype.card (Fin 24) := Matrix.rank_of_isUnit _ hunit
    _ = 24 := by norm_num

/-- Source contract for `QecReproduction.Toric5Winding.B_rank_ge_24` with the stated hypotheses. -/
lemma B_rank_ge_24 : 24 ≤ B.rank := by
  have hle : Bsub.rank ≤ B.rank := by
    simpa [Bsub] using Matrix.rank_submatrix_le B bRows24 bCols24
  rwa [Bsub_rank] at hle


/-- Source contract for `QecReproduction.Toric5Winding.B_row_sum` with the stated hypotheses. -/
lemma B_row_sum : (∑ f : Face, B.row f) = 0 := by
  funext e
  rcases e with ⟨r, c, b⟩
  fin_cases r <;> fin_cases c <;> cases b <;> decide


/-! ## Explicit primal spanning tree and vertex-potential assignment -/

/-- A 24-edge comb spanning tree on the 25 primal vertices: the four
horizontal tree edges in every row, plus the four vertical tree edges in
column zero. -/
def treeEdges : Finset Edge :=
  (Finset.univ.image fun p : Fin 5 × Fin 4 => H p.1 (Fin.castSucc p.2)) ∪
    (Finset.univ.image fun r : Fin 4 => V (Fin.castSucc r) 0)

/-- Row prefix down column zero, with root vertex (0,0) assigned 0. -/
def rowPrefix (Z : Edge → ZMod 2) : Fin 5 → ZMod 2 :=
  ![0,
    Z (V 0 0),
    Z (V 0 0) + Z (V 1 0),
    Z (V 0 0) + Z (V 1 0) + Z (V 2 0),
    Z (V 0 0) + Z (V 1 0) + Z (V 2 0) + Z (V 3 0)]

/-- Horizontal prefix within one row, following H(r,0),...,H(r,c-1). -/
def colPrefix (Z : Edge → ZMod 2) (r : Fin 5) : Fin 5 → ZMod 2 :=
  ![0,
    Z (H r 0),
    Z (H r 0) + Z (H r 1),
    Z (H r 0) + Z (H r 1) + Z (H r 2),
    Z (H r 0) + Z (H r 1) + Z (H r 2) + Z (H r 3)]

/-- Vertex potential obtained by integrating `Z` along the comb tree. -/
def treeX (Z : Edge → ZMod 2) (f : Face) : ZMod 2 :=
  rowPrefix Z f.1 + colPrefix Z f.1 f.2

/-- First endpoint of a primal edge: H(r,c) joins (r,c) to (r,c+1);
V(r,c) joins (r,c) to (r+1,c). -/
def edgeStart : Edge → Face
  | (r, c, false) => (r, c)
  | (r, c, true) => (r, c)

/-- Second endpoint of a primal edge. -/
def edgeEnd : Edge → Face
  | (r, c, false) => (r, c + 1)
  | (r, c, true) => (r + 1, c)

/-- Source contract for `QecReproduction.Toric5Winding.treeX_root` with the stated hypotheses. -/
lemma treeX_root (Z : Edge → ZMod 2) : treeX Z (0, 0) = 0 := by
  simp [treeX, rowPrefix, colPrefix]

/-- Source contract for `QecReproduction.Toric5Winding.treeX_h_succ` with the stated hypotheses. -/
lemma treeX_h_succ (Z : Edge → ZMod 2) (r : Fin 5) (c : Fin 4) :
    treeX Z (r, ⟨c.val + 1, by omega⟩) =
      treeX Z (r, ⟨c.val, by omega⟩) + Z (H r ⟨c.val, by omega⟩) := by
  fin_cases c <;> simp [treeX, rowPrefix, colPrefix, add_assoc]

/-- Source contract for `QecReproduction.Toric5Winding.treeX_v_succ` with the stated hypotheses. -/
lemma treeX_v_succ (Z : Edge → ZMod 2) (r : Fin 4) :
    treeX Z (⟨r.val + 1, by omega⟩, 0) =
      treeX Z (⟨r.val, by omega⟩, 0) + Z (V ⟨r.val, by omega⟩ 0) := by
  fin_cases r <;> simp [treeX, rowPrefix, colPrefix, add_assoc]

/-- Source contract for `QecReproduction.Toric5Winding.treeEdges_card` with the stated hypotheses. -/
lemma treeEdges_card : treeEdges.card = 24 := by
  rw [treeEdges]
  have hdisj : Disjoint
      (Finset.univ.image fun p : Fin 5 × Fin 4 => H p.1 (Fin.castSucc p.2))
      (Finset.univ.image fun r : Fin 4 => V (Fin.castSucc r) 0) := by
    rw [Finset.disjoint_left]
    intro e he hh
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at he hh
    rcases he with ⟨p, rfl⟩
    rcases hh with ⟨q, hq⟩
    simp [H, V] at hq
  rw [Finset.card_union_of_disjoint hdisj]
  have h1 : (Finset.univ.image fun p : Fin 5 × Fin 4 => H p.1 (Fin.castSucc p.2)).card = 20 := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b h
      have h' : (a.1, Fin.castSucc a.2) = (b.1, Fin.castSucc b.2) := by simpa [H] using h
      exact Prod.ext (congrArg (fun x : Fin 5 × Fin 5 => x.1) h')
        (Fin.castSucc_inj.mp (congrArg (fun x : Fin 5 × Fin 5 => x.2) h'))
  have h2 : (Finset.univ.image fun r : Fin 4 => V (Fin.castSucc r) 0).card = 4 := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b h
      have h' : (Fin.castSucc a, (0 : Fin 5)) = (Fin.castSucc b, (0 : Fin 5)) := by simpa [V] using h
      exact Fin.castSucc_inj.mp (congrArg (fun x : Fin 5 × Fin 5 => x.1) h')
  rw [h1, h2]


/-- Source contract for `QecReproduction.Toric5Winding.treeX_h_tree` with the stated hypotheses. -/
lemma treeX_h_tree (Z : Edge → ZMod 2) (r : Fin 5) (c : Fin 4) :
    treeX Z (r, ⟨c.val, by omega⟩) + treeX Z (r, ⟨c.val + 1, by omega⟩) =
      Z (H r ⟨c.val, by omega⟩) := by
  have h := treeX_h_succ Z r c
  rw [h]
  simp [CharTwo.add_self_eq_zero, add_comm, add_left_comm]

/-- Source contract for `QecReproduction.Toric5Winding.treeX_v_tree` with the stated hypotheses. -/
lemma treeX_v_tree (Z : Edge → ZMod 2) (r : Fin 4) :
    treeX Z (⟨r.val, by omega⟩, 0) + treeX Z (⟨r.val + 1, by omega⟩, 0) =
      Z (V ⟨r.val, by omega⟩ 0) := by
  have h := treeX_v_succ Z r
  rw [h]
  simp [CharTwo.add_self_eq_zero, add_comm, add_left_comm]


/-- Source contract for `QecReproduction.Toric5Winding.treeX_h_wrap` with the stated hypotheses. -/
lemma treeX_h_wrap (Z : Edge → ZMod 2) (hx : IsXCycle Z)
    (hw : winding Z = (0, 0)) (r : Fin 5) :
    treeX Z (r, 4) + treeX Z (r, 0) = Z (H r 4) := by
  have hrow0 : rowSum 0 Z = 0 := by
    have := congrArg Prod.fst hw
    simpa [winding] using this
  have hrow : rowSum r Z = 0 := by
    rw [rowSum_eq_zero Z hx r]
    exact hrow0
  have hsum : Z (H r 0) + Z (H r 1) + Z (H r 2) + Z (H r 3) + Z (H r 4) = 0 := by
    have h := hrow
    simp only [rowSum, Fin.sum_univ_succ] at h
    ring_nf at h ⊢
    exact h
  have hgroup : (Z (H r 0) + Z (H r 1) + Z (H r 2) + Z (H r 3)) +
      Z (H r 4) = 0 := by
    simpa [add_assoc] using hsum
  have h4 : Z (H r 0) + Z (H r 1) + Z (H r 2) + Z (H r 3) = Z (H r 4) := by
    simpa using eq_neg_of_add_eq_zero_left hgroup
  simp [treeX, rowPrefix, colPrefix, h4.symm, CharTwo.add_self_eq_zero,
    add_assoc, add_comm, add_left_comm]



/-- Source contract for `QecReproduction.Toric5Winding.treeX_v_wrap` with the stated hypotheses. -/
lemma treeX_v_wrap (Z : Edge → ZMod 2)
    (hw : winding Z = (0, 0)) :
    treeX Z (4, 0) + treeX Z (0, 0) = Z (V 4 0) := by
  have hcol0 : colSum 0 Z = 0 := by
    have := congrArg Prod.snd hw
    simpa [winding] using this
  have hsum : Z (V 0 0) + Z (V 1 0) + Z (V 2 0) + Z (V 3 0) + Z (V 4 0) = 0 := by
    have h := hcol0
    simp only [colSum, Fin.sum_univ_succ] at h
    ring_nf at h ⊢
    exact h
  have hgroup : (Z (V 0 0) + Z (V 1 0) + Z (V 2 0) + Z (V 3 0)) +
      Z (V 4 0) = 0 := by
    simpa [add_assoc] using hsum
  have h5 : Z (V 0 0) + Z (V 1 0) + Z (V 2 0) + Z (V 3 0) = Z (V 4 0) := by
    simpa using eq_neg_of_add_eq_zero_left hgroup
  simp [treeX, rowPrefix, colPrefix, h5.symm, CharTwo.add_self_eq_zero,
    add_assoc, add_comm]



/-- Source contract for `QecReproduction.Toric5Winding.colPrefix_add` with the stated hypotheses. -/
lemma colPrefix_add (Z : Edge → ZMod 2) (hx : IsXCycle Z) (r : Fin 5)
    (c : Fin 5) (hc : c.val ≠ 0) :
    colPrefix Z r c + colPrefix Z (r + 1) c =
      Z (V r 0) + Z (V r c) := by
  fin_cases c
  · simp [colPrefix, CharTwo.add_self_eq_zero]
  · have h := hx r 0
    simp [colPrefix] at h ⊢
    linear_combination (norm := skip) h
    ring_nf
    rw [show (2 : ZMod 2) = 0 by decide]
    simp
  · have h0 := hx r 0
    have h1 := hx r 1
    simp [colPrefix] at h0 h1 ⊢
    linear_combination (norm := skip) h0 + h1
    simp [CharTwo.add_self_eq_zero, add_assoc, add_comm, add_left_comm]
  · have h0 := hx r 0
    have h1 := hx r 1
    have h2 := hx r 2
    simp [colPrefix] at h0 h1 h2 ⊢
    linear_combination (norm := skip) h0 + h1 + h2
    simp [CharTwo.add_self_eq_zero, add_assoc, add_comm, add_left_comm]
  · have h0 := hx r 0
    have h1 := hx r 1
    have h2 := hx r 2
    have h3 := hx r 3
    simp [colPrefix] at h0 h1 h2 h3 ⊢
    linear_combination (norm := skip) h0 + h1 + h2 + h3
    simp [CharTwo.add_self_eq_zero, add_assoc, add_comm, add_left_comm]


/-- Source contract for `QecReproduction.Toric5Winding.treeX_at_col` with the stated hypotheses. -/
lemma treeX_at_col (Z : Edge → ZMod 2) (r : Fin 5) (c : Fin 5) :
    treeX Z (r, c) = treeX Z (r, 0) + colPrefix Z r c := by
  simp [treeX, rowPrefix, colPrefix]

/-- Source contract for `QecReproduction.Toric5Winding.treeX_v_rect_lt` with the stated hypotheses. -/
lemma treeX_v_rect_lt (Z : Edge → ZMod 2) (hx : IsXCycle Z)
    (r : Fin 4) (c : Fin 5) (hc : c.val ≠ 0) :
    treeX Z (⟨r.val, by omega⟩, c) +
      treeX Z (⟨r.val, by omega⟩ + 1, c) = Z (V ⟨r.val, by omega⟩ c) := by
  have h0 := treeX_at_col Z ⟨r.val, by omega⟩ c
  have h1 := treeX_at_col Z (⟨r.val, by omega⟩ + 1) c
  have hv := treeX_v_succ Z r
  have hidx : (⟨r.val, by omega⟩ : Fin 5) + 1 = ⟨r.val + 1, by omega⟩ := by
    ext
    rw [Fin.val_add]
    simp [Nat.mod_eq_of_lt (by omega : r.val + 1 < 5)]
  have hv' : treeX Z (⟨r.val, by omega⟩ + 1, 0) =
      treeX Z (⟨r.val, by omega⟩, 0) + Z (V ⟨r.val, by omega⟩ 0) := by
    simpa [hidx] using hv
  have hcadd := colPrefix_add Z hx ⟨r.val, by omega⟩ c hc
  rw [h0, h1, hv']
  calc
    (treeX Z (⟨r.val, by omega⟩, 0) + colPrefix Z ⟨r.val, by omega⟩ c) +
        (treeX Z (⟨r.val, by omega⟩, 0) + Z (V ⟨r.val, by omega⟩ 0) +
          colPrefix Z (⟨r.val, by omega⟩ + 1) c) =
        (colPrefix Z ⟨r.val, by omega⟩ c + colPrefix Z (⟨r.val, by omega⟩ + 1) c) +
          (treeX Z (⟨r.val, by omega⟩, 0) + treeX Z (⟨r.val, by omega⟩, 0)) +
            Z (V ⟨r.val, by omega⟩ 0) := by abel
    _ = (Z (V ⟨r.val, by omega⟩ 0) + Z (V ⟨r.val, by omega⟩ c)) + 0 +
          Z (V ⟨r.val, by omega⟩ 0) := by
      rw [hcadd]
      simp [CharTwo.add_self_eq_zero]
    _ = Z (V ⟨r.val, by omega⟩ c) := by
      simp [CharTwo.add_self_eq_zero, add_comm, add_left_comm]

/-- Source contract for `QecReproduction.Toric5Winding.treeX_v_rect_four` with the stated hypotheses. -/
lemma treeX_v_rect_four (Z : Edge → ZMod 2) (hx : IsXCycle Z)
    (hw : winding Z = (0, 0)) (c : Fin 5) (hc : c.val ≠ 0) :
    treeX Z (4, c) + treeX Z ((4 : Fin 5) + 1, c) = Z (V 4 c) := by
  have h0 := treeX_at_col Z 4 c
  have h1 := treeX_at_col Z ((4 : Fin 5) + 1) c
  have hcadd := colPrefix_add Z hx 4 c hc
  have hcadd' : colPrefix Z (4 : Fin 5) c +
      colPrefix Z ((4 : Fin 5) + 1) c = Z (V 4 0) + Z (V 4 c) := hcadd
  have hv := treeX_v_wrap Z hw
  have h00 : treeX Z (0, 0) = 0 := treeX_root Z
  have hidx4 : (4 : Fin 5) + 1 = 0 := by decide
  have h0' : treeX Z ((4 : Fin 5) + 1, 0) = 0 := by
    simpa [hidx4] using h00
  have h40 : treeX Z (4, 0) = Z (V 4 0) := by
    simpa [h00] using hv
  rw [h0, h1, h40, h0']
  calc
    Z (V 4 0) + colPrefix Z (4 : Fin 5) c +
        (0 + colPrefix Z ((4 : Fin 5) + 1) c) =
        (colPrefix Z (4 : Fin 5) c + colPrefix Z ((4 : Fin 5) + 1) c) +
          Z (V 4 0) := by abel
    _ = (Z (V 4 0) + Z (V 4 c)) + Z (V 4 0) := by
      rw [hcadd']
    _ = Z (V 4 c) := by
      simp [CharTwo.add_self_eq_zero, add_comm, add_left_comm]

/-- Source contract for `QecReproduction.Toric5Winding.treeX_v_rect` with the stated hypotheses. -/
lemma treeX_v_rect (Z : Edge → ZMod 2) (hx : IsXCycle Z)
    (hw : winding Z = (0, 0)) (r : Fin 5) (c : Fin 5) (hc : c.val ≠ 0) :
    treeX Z (r, c) + treeX Z (r + 1, c) = Z (V r c) := by
  fin_cases r
  · simpa using treeX_v_rect_lt Z hx 0 c hc
  · simpa using treeX_v_rect_lt Z hx 1 c hc
  · simpa using treeX_v_rect_lt Z hx 2 c hc
  · simpa using treeX_v_rect_lt Z hx 3 c hc
  · simpa using treeX_v_rect_four Z hx hw c hc



/-- Source contract for `QecReproduction.Toric5Winding.treeX_h_edge` with the stated hypotheses. -/
lemma treeX_h_edge (Z : Edge → ZMod 2) (hx : IsXCycle Z)
    (hw : winding Z = (0, 0)) (r : Fin 5) (c : Fin 5) :
    treeX Z (edgeStart (H r c)) + treeX Z (edgeEnd (H r c)) = Z (H r c) := by
  fin_cases c
  · simpa [edgeStart, edgeEnd, H] using treeX_h_tree Z r 0
  · simpa [edgeStart, edgeEnd, H] using treeX_h_tree Z r 1
  · simpa [edgeStart, edgeEnd, H] using treeX_h_tree Z r 2
  · simpa [edgeStart, edgeEnd, H] using treeX_h_tree Z r 3
  · simpa [edgeStart, edgeEnd, H] using treeX_h_wrap Z hx hw r

/-- Source contract for `QecReproduction.Toric5Winding.treeX_v_edge` with the stated hypotheses. -/
lemma treeX_v_edge (Z : Edge → ZMod 2) (hx : IsXCycle Z)
    (hw : winding Z = (0, 0)) (r : Fin 5) (c : Fin 5) :
    treeX Z (edgeStart (V r c)) + treeX Z (edgeEnd (V r c)) = Z (V r c) := by
  by_cases hc : c = 0
  · subst c
    fin_cases r
    · simpa [edgeStart, edgeEnd, V] using treeX_v_tree Z 0
    · simpa [edgeStart, edgeEnd, V] using treeX_v_tree Z 1
    · simpa [edgeStart, edgeEnd, V] using treeX_v_tree Z 2
    · simpa [edgeStart, edgeEnd, V] using treeX_v_tree Z 3
    · simpa [edgeStart, edgeEnd, V] using treeX_v_wrap Z hw
  · have hc0 : c.val ≠ 0 := by
      intro h
      apply hc
      ext
      exact h
    simpa [edgeStart, edgeEnd, V] using treeX_v_rect Z hx hw r c hc0

/-- Source contract for `QecReproduction.Toric5Winding.treeX_edge_relation` with the stated hypotheses. -/
lemma treeX_edge_relation (Z : Edge → ZMod 2) (hx : IsXCycle Z)
    (hw : winding Z = (0, 0)) (e : Edge) :
    treeX Z (edgeStart e) + treeX Z (edgeEnd e) = Z e := by
  rcases e with ⟨r, c, b⟩
  cases b
  · exact treeX_h_edge Z hx hw r c
  · exact treeX_v_edge Z hx hw r c



/-- Source contract for `QecReproduction.Toric5Winding.fin_eq_sub_one_iff` with the stated hypotheses. -/
lemma fin_eq_sub_one_iff (a b : Fin 5) : a = b - 1 ↔ b = a + 1 := by
  constructor <;> intro h <;> rw [h] <;> simp

/-- Source contract for `QecReproduction.Toric5Winding.F_apply_eq` with the stated hypotheses. -/
lemma F_apply_eq (f : Face) (e : Edge) :
    F f e = if f = edgeStart e ∨ f = edgeEnd e then 1 else 0 := by
  rcases e with ⟨r, c, b⟩
  rcases f with ⟨f1, f2⟩
  cases b
  · simp only [F, star, starSupport, edgeStart, edgeEnd, H, V, Prod.mk.injEq]
    have hiff : (r = f1 ∧ c = f2 ∨ r = f1 ∧ c = f2 - 1) ↔
        ((f1, f2) = (r, c) ∨ (f1, f2) = (r, c + 1)) := by
      simp only [Prod.mk.injEq]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact Or.inl ⟨h1.symm, h2.symm⟩
        · exact Or.inr ⟨h1.symm, (fin_eq_sub_one_iff c f2).mp h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact Or.inl ⟨h1.symm, h2.symm⟩
        · exact Or.inr ⟨h1.symm, (fin_eq_sub_one_iff c f2).mpr h2⟩
    simp [hiff]
  · simp only [F, star, starSupport, edgeStart, edgeEnd, H, V, Prod.mk.injEq]
    have hiff : (r = f1 ∧ c = f2 ∨ r = f1 - 1 ∧ c = f2) ↔
        ((f1, f2) = (r, c) ∨ (f1, f2) = (r + 1, c)) := by
      simp only [Prod.mk.injEq]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact Or.inl ⟨h1.symm, h2.symm⟩
        · exact Or.inr ⟨(fin_eq_sub_one_iff r f1).mp h1, h2.symm⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact Or.inl ⟨h1.symm, h2.symm⟩
        · exact Or.inr ⟨(fin_eq_sub_one_iff r f1).mpr h1, h2.symm⟩
    simp [hiff]


/-- Source contract for `QecReproduction.Toric5Winding.edgeStart_ne_edgeEnd` with the stated hypotheses. -/
lemma edgeStart_ne_edgeEnd (e : Edge) : edgeStart e ≠ edgeEnd e := by
  rcases e with ⟨r, c, b⟩
  cases b
  · intro h
    have hc : c = c + 1 := by
      simpa [edgeStart, edgeEnd] using congrArg (fun x : Fin 5 × Fin 5 => x.2) h
    fin_cases c <;> simp at hc
  · intro h
    have hr : r = r + 1 := by
      simpa [edgeStart, edgeEnd] using congrArg (fun x : Fin 5 × Fin 5 => x.1) h
    fin_cases r <;> simp at hr


/-- Source contract for `QecReproduction.Toric5Winding.sum_endpoint` with the stated hypotheses. -/
lemma sum_endpoint (x : Face → ZMod 2) (a b : Face) (hab : a ≠ b) :
    (∑ f : Face, if f = a ∨ f = b then x f else 0) = x a + x b := by
  rw [Finset.sum_eq_add a b hab]
  · simp [hab]
  · intro c _ hc
    simp [hc.1, hc.2]
  · intro ha
    exact (ha (Finset.mem_univ a)).elim
  · intro hb
    exact (hb (Finset.mem_univ b)).elim

/-- Source contract for `QecReproduction.Toric5Winding.zero_winding_face_span` with the stated hypotheses. -/
theorem zero_winding_face_span (Z : Edge → ZMod 2) (hx : IsXCycle Z)
    (hw : winding Z = (0, 0)) :
    Z = ∑ f : Face, treeX Z f • F.row f := by
  funext e
  let a := edgeStart e
  let b := edgeEnd e
  have hab : a ≠ b := by
    change edgeStart e ≠ edgeEnd e
    exact edgeStart_ne_edgeEnd e
  have hrel := treeX_edge_relation Z hx hw e
  calc
    Z e = treeX Z a + treeX Z b := hrel.symm
    _ = ∑ f : Face, if f = a ∨ f = b then treeX Z f else 0 := by
      exact (sum_endpoint (treeX Z) a b hab).symm
    _ = ∑ f : Face, treeX Z f • F.row f e := by
      apply Finset.sum_congr rfl
      intro f _
      rw [Matrix.row_apply, F_apply_eq]
      dsimp only [a, b]
      by_cases h : f = edgeStart e ∨ f = edgeEnd e <;> simp [h]


def faceSpan : Submodule (ZMod 2) (Edge → ZMod 2) :=
  Submodule.span (ZMod 2) (Set.range F.row)

/-- Source contract for `QecReproduction.Toric5Winding.zero_winding_mem_faceSpan` with the stated hypotheses. -/
lemma zero_winding_mem_faceSpan (Z : Edge → ZMod 2) (hx : IsXCycle Z)
    (hw : winding Z = (0, 0)) : Z ∈ faceSpan := by
  rw [zero_winding_face_span Z hx hw]
  exact Submodule.sum_mem _ (fun f _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨f, rfl⟩))

/-- Source contract for `QecReproduction.Toric5Winding.weight_ge_five_of_isXCycle_not_faceSpan` with the stated hypotheses. -/
lemma weight_ge_five_of_isXCycle_not_faceSpan (Z : Edge → ZMod 2)
    (hx : IsXCycle Z) (hnot : Z ∉ faceSpan) : 5 ≤ weight Z := by
  by_contra h
  have hlt : weight Z < 5 := by omega
  have hw : winding Z = (0, 0) := by
    by_contra hw
    have h5 := weight_ge_five_of_winding_ne_zero Z hx hw
    omega
  exact hnot (zero_winding_mem_faceSpan Z hx hw)


def dualSwap : Edge → Edge
  | (r, c, false) => H c r
  | (r, c, true) => V (c - 1) (r + 1)

/-- Source contract for `QecReproduction.Toric5Winding.dualSwap_involutive` with the stated hypotheses. -/
lemma dualSwap_involutive : Function.Involutive dualSwap := by
  intro e
  rcases e with ⟨r, c, b⟩
  cases b
  · rfl
  · fin_cases r <;> fin_cases c <;> rfl

/-- Source contract for `QecReproduction.Toric5Winding.dualSwap_F_row` with the stated hypotheses. -/
lemma dualSwap_F_row (r c : Fin 5) :
    (fun e => F (r, c) (dualSwap e)) = B (c - 1, r) := by
  funext e
  rcases e with ⟨a, b, d⟩
  cases d <;> simp [F, B, star, starSupport, dualSwap, H, V, eq_comm, and_comm, or_comm, fin_eq_sub_one_iff]

/-- Source contract for `QecReproduction.Toric5Winding.dualSwap_B_row` with the stated hypotheses. -/
lemma dualSwap_B_row (r c : Fin 5) :
    (fun e => B (r, c) (dualSwap e)) = F (c, r + 1) := by
  funext e
  rcases e with ⟨a, b, d⟩
  cases d <;> simp [F, B, star, starSupport, dualSwap, H, V, eq_comm, and_comm, or_comm, fin_eq_sub_one_iff]

end QecReproduction.Toric5Winding
