module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic
public import Qatlib.Concepts.CodingDecoding.CssRecovery.CodingDecoding
public import QuantumInformationStructures.QecReproduction.CssToric5
public import QuantumInformationStructures.QecReproduction.Toric5Winding

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace QecReproduction.Toric5Winding
open QecReproduction
open Qatlib.Concepts.CodingDecoding.CssTesters
open Qatlib.Concepts.CodingDecoding.CssTesters.CssCode
open Qatlib.Concepts.CodingDecoding.CssTesters.CodingDecoding
open Qatlib.Concepts.CodingDecoding.CssRecovery
open Matrix
open scoped BigOperators

/-- Row-major embedding of the local face grid into the real `Fin 25` rows. -/
def faceFin (f : Face) : Fin 25 :=
  ⟨f.1.val * 5 + f.2.val, by omega⟩

/-- Edge embedding: H edges occupy `0..24`, V edges occupy `25..49`. -/
def edgeFin : Edge → Fin 50
  | (r, c, false) => ⟨r.val * 5 + c.val, by omega⟩
  | (r, c, true) => ⟨25 + r.val * 5 + c.val, by omega⟩

/-- Source contract for `QecReproduction.Toric5Winding.edgeFin_injective` with the stated hypotheses. -/
lemma edgeFin_injective : Function.Injective edgeFin := by
  intro a b h
  rcases a with ⟨ra, ca, ba⟩
  rcases b with ⟨rb, cb, bb⟩
  cases ba <;> cases bb <;> simp [edgeFin] at h ⊢ <;> omega

/-- Source contract for `QecReproduction.Toric5Winding.faceFin_injective` with the stated hypotheses. -/
lemma faceFin_injective : Function.Injective faceFin := by
  intro a b h
  rcases a with ⟨ra, ca⟩
  rcases b with ⟨rb, cb⟩
  fin_cases ra <;> fin_cases ca <;> fin_cases rb <;> fin_cases cb <;>
    simp [faceFin] at h ⊢

noncomputable def faceEquiv : Face ≃ Fin 25 :=
  Equiv.ofBijective faceFin (by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨faceFin_injective, by simp [Face]⟩)

noncomputable def edgeEquiv : Edge ≃ Fin 50 :=
  Equiv.ofBijective edgeFin (by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨edgeFin_injective, by simp [Edge]⟩)

/-- Source contract for `QecReproduction.Toric5Winding.toric5Hx_row_face` with the stated hypotheses. -/
lemma toric5Hx_row_face (f : Face) (e : Edge) :
    toric5Hx (faceFin f) (edgeFin e) = F f e := by
  rcases f with ⟨r, c⟩
  rcases e with ⟨a, b, d⟩
  fin_cases r <;> fin_cases c <;> fin_cases a <;> fin_cases b <;> cases d <;>
    decide

/-- Source contract for `QecReproduction.Toric5Winding.toric5Hz_row_face` with the stated hypotheses. -/
lemma toric5Hz_row_face (f : Face) (e : Edge) :
    toric5Hz (faceFin f) (edgeFin e) = B f e := by
  rcases f with ⟨r, c⟩
  rcases e with ⟨a, b, d⟩
  fin_cases r <;> fin_cases c <;> fin_cases a <;> fin_cases b <;> cases d <;>
    decide

/-- Source contract for `QecReproduction.Toric5Winding.edgeEquiv_apply` with the stated hypotheses. -/
@[simp] lemma edgeEquiv_apply (e : Edge) : edgeEquiv e = edgeFin e := rfl

/-- Source contract for `QecReproduction.Toric5Winding.edgeEquiv_symm_apply` with the stated hypotheses. -/
@[simp] lemma edgeEquiv_symm_apply (i : Fin 50) :
    edgeFin (edgeEquiv.symm i) = i := by
  change edgeEquiv (edgeEquiv.symm i) = i
  exact edgeEquiv.apply_symm_apply i

/-- Source contract for `QecReproduction.Toric5Winding.edgeEquiv_symm_edgeFin` with the stated hypotheses. -/
@[simp] lemma edgeEquiv_symm_edgeFin (e : Edge) :
    edgeEquiv.symm (edgeFin e) = e := by
  simp [edgeEquiv]

noncomputable def localEquiv : (Fin 50 → ZMod 2) ≃ₗ[ZMod 2] (Edge → ZMod 2) :=
  LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) edgeEquiv

/-- Source contract for `QecReproduction.Toric5Winding.localEquiv_apply` with the stated hypotheses. -/
lemma localEquiv_apply (x : Fin 50 → ZMod 2) (e : Edge) :
    localEquiv x e = x (edgeFin e) := rfl

/-- Source contract for `QecReproduction.Toric5Winding.range_hx_eq_span_row` with the stated hypotheses. -/
lemma range_hx_eq_span_row :
    LinearMap.range (Matrix.mulVecLin toric5Hxᵀ) =
      Submodule.span (ZMod 2) (Set.range toric5Hx.row) := by
  rw [Matrix.mulVecLin_transpose, range_vecMulLinear]

/-- Source contract for `QecReproduction.Toric5Winding.localEquiv_faceSpan_eq_hx` with the stated hypotheses. -/
lemma localEquiv_faceSpan_eq_hx :
    Submodule.map localEquiv.toLinearMap (Submodule.span (ZMod 2) (Set.range toric5Hx.row)) = faceSpan := by
  rw [faceSpan, Submodule.map_span]
  congr 1
  ext z
  constructor
  · rintro ⟨y, ⟨f, rfl⟩, rfl⟩
    let g := faceEquiv.symm f
    have hf : faceFin g = f := by
      change faceEquiv g = f
      simp [g]
    refine ⟨g, ?_⟩
    funext e
    simp [localEquiv_apply, ← hf, toric5Hx_row_face]
  · rintro ⟨f, rfl⟩
    refine ⟨toric5Hx.row (faceFin f), ⟨faceFin f, rfl⟩, ?_⟩
    funext e
    simp [localEquiv_apply, toric5Hx_row_face]

def faceSpanB : Submodule (ZMod 2) (Edge → ZMod 2) :=
  Submodule.span (ZMod 2) (Set.range B.row)

/-- Source contract for `QecReproduction.Toric5Winding.localEquiv_faceSpanB_eq_hz` with the stated hypotheses. -/
lemma localEquiv_faceSpanB_eq_hz :
    Submodule.map localEquiv.toLinearMap (Submodule.span (ZMod 2) (Set.range toric5Hz.row)) = faceSpanB := by
  rw [faceSpanB, Submodule.map_span]
  congr 1
  ext z
  constructor
  · rintro ⟨y, ⟨f, rfl⟩, rfl⟩
    let g := faceEquiv.symm f
    have hf : faceFin g = f := by
      change faceEquiv g = f
      simp [g]
    refine ⟨g, ?_⟩
    funext e
    simp [localEquiv_apply, ← hf, toric5Hz_row_face]
  · rintro ⟨f, rfl⟩
    refine ⟨toric5Hz.row (faceFin f), ⟨faceFin f, rfl⟩, ?_⟩
    funext e
    simp [localEquiv_apply, toric5Hz_row_face]

/-- Source contract for `QecReproduction.Toric5Winding.bitWeight_eq_localWeight` with the stated hypotheses. -/
lemma bitWeight_eq_localWeight (x : Fin 50 → ZMod 2) :
    bitWeight x = weight (localEquiv x) := by
  unfold bitWeight weight support
  refine Finset.card_bij'
    (fun i _ => edgeEquiv.symm i) (fun e _ => edgeFin e) ?_ ?_ ?_ ?_
  · intro i hi
    simpa [localEquiv_apply] using hi
  · intro e he
    simpa [localEquiv_apply] using he
  · intro e he
    simp
  · intro i hi
    simp


def faceOfFin : Fin 25 → Face :=
  ![(0,0),(0,1),(0,2),(0,3),(0,4),
    (1,0),(1,1),(1,2),(1,3),(1,4),
    (2,0),(2,1),(2,2),(2,3),(2,4),
    (3,0),(3,1),(3,2),(3,3),(3,4),
    (4,0),(4,1),(4,2),(4,3),(4,4)]

/-- Source contract for `QecReproduction.Toric5Winding.faceFin_faceOfFin` with the stated hypotheses. -/
lemma faceFin_faceOfFin (f : Fin 25) : faceFin (faceOfFin f) = f := by
  fin_cases f <;> decide

/-- Source contract for `QecReproduction.Toric5Winding.faceOfFin_faceFin` with the stated hypotheses. -/
lemma faceOfFin_faceFin (r c : Fin 5) : faceOfFin (faceFin (r, c)) = (r, c) := by
  fin_cases r <;> fin_cases c <;> decide


def faceBoundarySupport (r c : Fin 5) : Finset Edge :=
  {H r c, H (r + 1) c, V r c, V r (c + 1)}

def faceSupport (f : Fin 25) : Finset (Fin 50) :=
  (faceBoundarySupport (faceOfFin f).1 (faceOfFin f).2).image edgeFin

/-- Source contract for `QecReproduction.Toric5Winding.toric5Hz_apply_support` with the stated hypotheses. -/
lemma toric5Hz_apply_support (f : Fin 25) (e : Fin 50) :
    toric5Hz f e = if e ∈ faceSupport f then 1 else 0 := by
  fin_cases f <;> fin_cases e <;> decide

/-- Source contract for `QecReproduction.Toric5Winding.hz_mulVec_apply_support` with the stated hypotheses. -/
lemma hz_mulVec_apply_support (x : Fin 50 → ZMod 2) (f : Fin 25) :
    (toric5Hz *ᵥ x) f = Finset.sum (faceSupport f) (fun e => x e) := by
  rw [Matrix.mulVec, dotProduct]
  calc
    (∑ e, toric5Hz f e * x e) =
        ∑ e, (if e ∈ faceSupport f then 1 else 0) * x e := by
      apply Finset.sum_congr rfl
      intro e _
      rw [toric5Hz_apply_support]
    _ = Finset.sum (faceSupport f) (fun e => x e) := by
      simp [mul_comm]

/-- Source contract for `QecReproduction.Toric5Winding.isXCycle_localEquiv_iff` with the stated hypotheses. -/
lemma isXCycle_localEquiv_iff (x : Fin 50 → ZMod 2) :
    IsXCycle (localEquiv x) ↔ toric5Hz *ᵥ x = 0 := by
  constructor
  · intro hx
    funext f
    rw [hz_mulVec_apply_support]
    change (Finset.sum ((faceBoundarySupport (faceOfFin f).1 (faceOfFin f).2).image edgeFin)
      (fun e => x e)) = 0
    rw [Finset.sum_image edgeFin_injective.injOn]
    simpa [IsXCycle, faceBoundarySupport, H, V, localEquiv_apply, Finset.sum_insert,
      add_assoc, add_comm, add_left_comm] using hx (faceOfFin f).1 (faceOfFin f).2
  · intro h r c
    have h' := congr_fun h (faceFin (r, c))
    rw [hz_mulVec_apply_support] at h'
    change (Finset.sum (faceSupport (faceFin (r, c))) (fun e => x e)) = 0 at h'
    rw [faceSupport, faceOfFin_faceFin, Finset.sum_image edgeFin_injective.injOn] at h'
    simpa [IsXCycle, faceBoundarySupport, H, V, localEquiv_apply, Finset.sum_insert,
      add_assoc, add_comm, add_left_comm] using h'

/-- Source contract for `QecReproduction.Toric5Winding.localEquiv_symm_faceSpan_eq_hx` with the stated hypotheses. -/
lemma localEquiv_symm_faceSpan_eq_hx :
    Submodule.map localEquiv.symm.toLinearMap faceSpan =
      Submodule.span (ZMod 2) (Set.range toric5Hx.row) := by
  rw [← localEquiv_faceSpan_eq_hx]
  apply le_antisymm
  · rintro y ⟨z, hz, rfl⟩
    rcases (Submodule.mem_map.mp hz) with ⟨w, hw, rfl⟩
    simpa using hw
  · intro w hw
    refine Submodule.mem_map.mpr ⟨localEquiv w, ?_, ?_⟩
    · exact Submodule.mem_map.mpr ⟨w, hw, rfl⟩
    · simp

/-- Source contract for `QecReproduction.Toric5Winding.local_mem_faceSpan_iff` with the stated hypotheses. -/
lemma local_mem_faceSpan_iff (x : Fin 50 → ZMod 2) :
    localEquiv x ∈ faceSpan ↔ x ∈ LinearMap.range (Matrix.mulVecLin toric5Hxᵀ) := by
  rw [range_hx_eq_span_row]
  constructor
  · intro h
    have hmem : localEquiv.symm (localEquiv x) ∈
        Submodule.map localEquiv.symm.toLinearMap faceSpan :=
      Submodule.mem_map.mpr ⟨localEquiv x, h, rfl⟩
    rw [localEquiv_symm_faceSpan_eq_hx] at hmem
    simpa using hmem
  · intro h
    have hmem : localEquiv x ∈
        Submodule.map localEquiv.toLinearMap
          (Submodule.span (ZMod 2) (Set.range toric5Hx.row)) :=
      Submodule.mem_map.mpr ⟨x, h, rfl⟩
    rwa [localEquiv_faceSpan_eq_hx] at hmem

/-- Source contract for `QecReproduction.Toric5Winding.x_low_weight_mem_hx_range` with the stated hypotheses. -/
lemma x_low_weight_mem_hx_range (x : Fin 50 → ZMod 2)
    (hz : toric5Hz *ᵥ x = 0) (hle : bitWeight x ≤ 4) :
    x ∈ LinearMap.range (Matrix.mulVecLin toric5Hxᵀ) := by
  by_contra hnot
  have hxloc : IsXCycle (localEquiv x) := (isXCycle_localEquiv_iff x).mpr hz
  have hZnot : localEquiv x ∉ faceSpan := by
    intro hspan
    exact hnot ((local_mem_faceSpan_iff x).mp hspan)
  have h5 := weight_ge_five_of_isXCycle_not_faceSpan (localEquiv x) hxloc hZnot
  have hw := bitWeight_eq_localWeight x
  omega

def dualFaceSupport (f : Fin 25) : Finset (Fin 50) :=
  (starSupport (faceOfFin f).1 (faceOfFin f).2).image edgeFin

/-- Source contract for `QecReproduction.Toric5Winding.toric5Hx_apply_support` with the stated hypotheses. -/
lemma toric5Hx_apply_support (f : Fin 25) (e : Fin 50) :
    toric5Hx f e = if e ∈ dualFaceSupport f then 1 else 0 := by
  fin_cases f <;> fin_cases e <;> decide

/-- Source contract for `QecReproduction.Toric5Winding.hx_mulVec_apply_support` with the stated hypotheses. -/
lemma hx_mulVec_apply_support (x : Fin 50 → ZMod 2) (f : Fin 25) :
    (toric5Hx *ᵥ x) f = Finset.sum (dualFaceSupport f) (fun e => x e) := by
  rw [Matrix.mulVec, dotProduct]
  calc
    (∑ e, toric5Hx f e * x e) =
        ∑ e, (if e ∈ dualFaceSupport f then 1 else 0) * x e := by
      apply Finset.sum_congr rfl
      intro e _
      rw [toric5Hx_apply_support]
    _ = Finset.sum (dualFaceSupport f) (fun e => x e) := by
      simp [mul_comm]

/-- Source contract for `QecReproduction.Toric5Winding.sum_starSupport` with the stated hypotheses. -/
lemma sum_starSupport (x : Edge → ZMod 2) (r c : Fin 5) :
    Finset.sum (starSupport r c) (fun e => x e) =
      x (H r c) + x (H r (c - 1)) + x (V r c) + x (V (r - 1) c) := by
  fin_cases r <;> fin_cases c <;> simp [starSupport, H, V, Finset.sum_insert, add_assoc]

def IsZCycle (x : Edge → ZMod 2) : Prop :=
  ∀ r c, Finset.sum (starSupport r c) (fun e => x e) = 0

/-- Source contract for `QecReproduction.Toric5Winding.isZCycle_localEquiv_iff` with the stated hypotheses. -/
lemma isZCycle_localEquiv_iff (x : Fin 50 → ZMod 2) :
    IsZCycle (localEquiv x) ↔ toric5Hx *ᵥ x = 0 := by
  constructor
  · intro hx
    funext f
    rw [hx_mulVec_apply_support]
    change (Finset.sum ((starSupport (faceOfFin f).1 (faceOfFin f).2).image edgeFin)
      (fun e => x e)) = 0
    rw [Finset.sum_image edgeFin_injective.injOn]
    exact hx (faceOfFin f).1 (faceOfFin f).2
  · intro h r c
    have h' := congr_fun h (faceFin (r, c))
    rw [hx_mulVec_apply_support] at h'
    change (Finset.sum (dualFaceSupport (faceFin (r, c))) (fun e => x e)) = 0 at h'
    rw [dualFaceSupport, faceOfFin_faceFin, Finset.sum_image edgeFin_injective.injOn] at h'
    exact h'

noncomputable def dualEdgeEquiv : Edge ≃ Edge :=
  Equiv.ofBijective dualSwap dualSwap_involutive.bijective

noncomputable def dualLocal : (Edge → ZMod 2) ≃ₗ[ZMod 2] (Edge → ZMod 2) :=
  LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) dualEdgeEquiv

/-- Source contract for `QecReproduction.Toric5Winding.dualLocal_apply` with the stated hypotheses. -/
@[simp] lemma dualLocal_apply (x : Edge → ZMod 2) (e : Edge) :
    dualLocal x e = x (dualSwap e) := rfl

noncomputable def dualTransport : (Fin 50 → ZMod 2) ≃ₗ[ZMod 2] (Fin 50 → ZMod 2) :=
  (localEquiv.trans dualLocal).trans localEquiv.symm

/-- Source contract for `QecReproduction.Toric5Winding.localEquiv_dualTransport` with the stated hypotheses. -/
lemma localEquiv_dualTransport (z : Fin 50 → ZMod 2) :
    localEquiv (dualTransport z) = dualLocal (localEquiv z) := by
  simp [dualTransport]

/-- Source contract for `QecReproduction.Toric5Winding.dualSwap_dualSwap` with the stated hypotheses. -/
@[simp] lemma dualSwap_dualSwap (e : Edge) : dualSwap (dualSwap e) = e :=
  dualSwap_involutive e

/-- Source contract for `QecReproduction.Toric5Winding.weight_dualLocal` with the stated hypotheses. -/
lemma weight_dualLocal (x : Edge → ZMod 2) :
    weight (dualLocal x) = weight x := by
  unfold weight support
  refine Finset.card_bij' (fun e _ => dualSwap e) (fun e _ => dualSwap e) ?_ ?_ ?_ ?_
  · intro e he
    simpa [dualLocal_apply, dualSwap_dualSwap] using he
  · intro e he
    simpa [dualLocal_apply, dualSwap_dualSwap] using he
  · intro e he
    exact dualSwap_dualSwap e
  · intro e he
    exact dualSwap_dualSwap e

/-- Source contract for `QecReproduction.Toric5Winding.bitWeight_dualTransport` with the stated hypotheses. -/
lemma bitWeight_dualTransport (z : Fin 50 → ZMod 2) :
    bitWeight (dualTransport z) = bitWeight z := by
  rw [bitWeight_eq_localWeight, localEquiv_dualTransport, weight_dualLocal,
    ← bitWeight_eq_localWeight]

/-- Source contract for `QecReproduction.Toric5Winding.dualLocal_dualLocal` with the stated hypotheses. -/
@[simp] lemma dualLocal_dualLocal (x : Edge → ZMod 2) :
    dualLocal (dualLocal x) = x := by
  funext e
  simp [dualLocal_apply, dualSwap_dualSwap]

/-- Source contract for `QecReproduction.Toric5Winding.dualLocal_faceSpan_eq_faceSpanB` with the stated hypotheses. -/
lemma dualLocal_faceSpan_eq_faceSpanB :
    Submodule.map dualLocal.toLinearMap faceSpan = faceSpanB := by
  rw [faceSpan, faceSpanB, Submodule.map_span]
  congr 1
  ext z
  constructor
  · rintro ⟨y, ⟨f, rfl⟩, rfl⟩
    rcases f with ⟨r, c⟩
    refine ⟨(c - 1, r), ?_⟩
    funext e
    simpa [dualLocal_apply, Matrix.row_apply] using (congr_fun (dualSwap_F_row r c) e).symm
  · rintro ⟨f, rfl⟩
    rcases f with ⟨r, c⟩
    refine ⟨F.row (c, r + 1), ⟨(c, r + 1), rfl⟩, ?_⟩
    funext e
    simpa [dualLocal_apply, Matrix.row_apply] using congr_fun (dualSwap_F_row c (r + 1)) e

/-- Source contract for `QecReproduction.Toric5Winding.dualLocal_faceSpanB_eq_faceSpan` with the stated hypotheses. -/
lemma dualLocal_faceSpanB_eq_faceSpan :
    Submodule.map dualLocal.toLinearMap faceSpanB = faceSpan := by
  rw [← dualLocal_faceSpan_eq_faceSpanB]
  apply le_antisymm
  · rintro y ⟨z, hz, rfl⟩
    rcases (Submodule.mem_map.mp hz) with ⟨w, hw, rfl⟩
    simpa [dualLocal_dualLocal] using hw
  · intro y hy
    refine Submodule.mem_map.mpr ⟨dualLocal y, ?_, ?_⟩
    · exact Submodule.mem_map.mpr ⟨y, hy, rfl⟩
    · simp [dualLocal_dualLocal]

/-- Source contract for `QecReproduction.Toric5Winding.isZCycle_iff_isXCycle_dualLocal` with the stated hypotheses. -/
lemma isZCycle_iff_isXCycle_dualLocal (x : Edge → ZMod 2) :
    IsZCycle x ↔ IsXCycle (dualLocal x) := by
  constructor
  · intro h r c
    have h' := h c (r + 1)
    rw [sum_starSupport] at h'
    simpa [IsXCycle, dualLocal_apply, dualSwap, H, V, add_assoc, add_comm, add_left_comm] using h'
  · intro h r c
    have h' := h (c - 1) r
    rw [sum_starSupport]
    simpa [IsXCycle, dualLocal_apply, dualSwap, H, V, add_assoc, add_comm, add_left_comm] using h'

/-- Source contract for `QecReproduction.Toric5Winding.range_hz_eq_span_row` with the stated hypotheses. -/
lemma range_hz_eq_span_row :
    LinearMap.range (Matrix.mulVecLin toric5Hzᵀ) =
      Submodule.span (ZMod 2) (Set.range toric5Hz.row) := by
  rw [Matrix.mulVecLin_transpose, range_vecMulLinear]

/-- Source contract for `QecReproduction.Toric5Winding.localEquiv_symm_faceSpanB_eq_hz` with the stated hypotheses. -/
lemma localEquiv_symm_faceSpanB_eq_hz :
    Submodule.map localEquiv.symm.toLinearMap faceSpanB =
      Submodule.span (ZMod 2) (Set.range toric5Hz.row) := by
  rw [← localEquiv_faceSpanB_eq_hz]
  apply le_antisymm
  · rintro y ⟨z, hz, rfl⟩
    rcases (Submodule.mem_map.mp hz) with ⟨w, hw, rfl⟩
    simpa using hw
  · intro w hw
    refine Submodule.mem_map.mpr ⟨localEquiv w, ?_, ?_⟩
    · exact Submodule.mem_map.mpr ⟨w, hw, rfl⟩
    · simp

/-- Source contract for `QecReproduction.Toric5Winding.local_mem_faceSpanB_iff` with the stated hypotheses. -/
lemma local_mem_faceSpanB_iff (x : Fin 50 → ZMod 2) :
    localEquiv x ∈ faceSpanB ↔ x ∈ LinearMap.range (Matrix.mulVecLin toric5Hzᵀ) := by
  rw [range_hz_eq_span_row]
  constructor
  · intro h
    have hmem : localEquiv.symm (localEquiv x) ∈
        Submodule.map localEquiv.symm.toLinearMap faceSpanB :=
      Submodule.mem_map.mpr ⟨localEquiv x, h, rfl⟩
    have hmem' : x ∈ Submodule.map localEquiv.symm.toLinearMap faceSpanB := by
      simpa using hmem
    rwa [localEquiv_symm_faceSpanB_eq_hz] at hmem'
  · intro h
    have hmem : localEquiv x ∈
        Submodule.map localEquiv.toLinearMap
          (Submodule.span (ZMod 2) (Set.range toric5Hz.row)) :=
      Submodule.mem_map.mpr ⟨x, h, rfl⟩
    rwa [localEquiv_faceSpanB_eq_hz] at hmem

/-- Source contract for `QecReproduction.Toric5Winding.z_low_weight_mem_hz_range` with the stated hypotheses. -/
lemma z_low_weight_mem_hz_range (z : Fin 50 → ZMod 2)
    (hx : toric5Hx *ᵥ z = 0) (hle : bitWeight z ≤ 4) :
    z ∈ LinearMap.range (Matrix.mulVecLin toric5Hzᵀ) := by
  have hZ : IsZCycle (localEquiv z) := (isZCycle_localEquiv_iff z).mpr hx
  have hX : IsXCycle (dualLocal (localEquiv z)) :=
    (isZCycle_iff_isXCycle_dualLocal (localEquiv z)).mp hZ
  let z' : Fin 50 → ZMod 2 := localEquiv.symm (dualLocal (localEquiv z))
  have hz' : toric5Hz *ᵥ z' = 0 := by
    exact (isXCycle_localEquiv_iff z').mp (by simpa [z'] using hX)
  have hw' : bitWeight z' ≤ 4 := by
    calc
      bitWeight z' = weight (localEquiv z') := bitWeight_eq_localWeight z'
      _ = weight (dualLocal (localEquiv z)) := by simp [z']
      _ = weight (localEquiv z) := weight_dualLocal _
      _ = bitWeight z := (bitWeight_eq_localWeight z).symm
      _ ≤ 4 := hle
  have hmem := x_low_weight_mem_hx_range z' hz' hw'
  have hspan : dualLocal (localEquiv z) ∈ faceSpan := by
    have h := (local_mem_faceSpan_iff z').mpr hmem
    simpa [z'] using h
  have hxspanB : localEquiv z ∈ faceSpanB := by
    have hmem2 : dualLocal (dualLocal (localEquiv z)) ∈
        Submodule.map dualLocal.toLinearMap faceSpan :=
      Submodule.mem_map.mpr ⟨dualLocal (localEquiv z), hspan, rfl⟩
    rw [dualLocal_faceSpan_eq_faceSpanB] at hmem2
    simpa [dualLocal_dualLocal] using hmem2
  exact (local_mem_faceSpanB_iff z).mp hxspanB

/-- Source contract for `QecReproduction.Toric5Winding.toric5_cssDistance_ge_five` with the stated hypotheses. -/
theorem toric5_cssDistance_ge_five : (5 : ℕ∞) ≤ cssDistance toric5 := by
  unfold cssDistance
  rw [le_min_iff]
  constructor
  · apply le_sInf
    rintro w ⟨z, hz, hzout, hw⟩
    rw [← hw]
    by_contra h
    have hlt : bitWeight z < 5 := by exact_mod_cast (not_le.mp h)
    have hle : bitWeight z ≤ 4 := by omega
    exact hzout (z_low_weight_mem_hz_range z hz hle)
  · apply le_sInf
    rintro w ⟨x, hx, hxout, hw⟩
    rw [← hw]
    by_contra h
    have hlt : bitWeight x < 5 := by exact_mod_cast (not_le.mp h)
    have hle : bitWeight x ≤ 4 := by omega
    exact hxout (x_low_weight_mem_hx_range x hx hle)

def L (x : Edge → ZMod 2) : ZMod 2 := ∑ c : Fin 5, x (H 0 c)

/-- Source contract for `QecReproduction.Toric5Winding.L_add` with the stated hypotheses. -/
lemma L_add (x y : Edge → ZMod 2) : L (x + y) = L x + L y := by
  simp [L, Finset.sum_add_distrib]

/-- Source contract for `QecReproduction.Toric5Winding.L_smul` with the stated hypotheses. -/
lemma L_smul (a : ZMod 2) (x : Edge → ZMod 2) : L (a • x) = a • L x := by
  simp [L, Finset.mul_sum]

/-- Source contract for `QecReproduction.Toric5Winding.L_F_row` with the stated hypotheses. -/
lemma L_F_row (f : Face) : L (fun e => F f e) = 0 := by
  rcases f with ⟨r, c⟩
  fin_cases r <;> fin_cases c <;> decide

/-- Source contract for `QecReproduction.Toric5Winding.L_eq_zero_of_mem_faceSpan` with the stated hypotheses. -/
lemma L_eq_zero_of_mem_faceSpan {x : Edge → ZMod 2} (hx : x ∈ faceSpan) : L x = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro y ⟨f, rfl⟩
    exact L_F_row f
  · simp [L]
  · intro x y hx hy hxL hyL
    rw [L_add, hxL, hyL, add_zero]
  · intro a x hx hxL
    rw [L_smul, hxL, smul_zero]

/-- Source contract for `QecReproduction.Toric5Winding.L_hCycle` with the stated hypotheses. -/
lemma L_hCycle : L hCycle = 1 := by
  decide

noncomputable def hCycleVec : Fin 50 → ZMod 2 := localEquiv.symm hCycle

/-- Source contract for `QecReproduction.Toric5Winding.hCycleVec_hz` with the stated hypotheses. -/
lemma hCycleVec_hz : toric5Hz *ᵥ hCycleVec = 0 := by
  exact (isXCycle_localEquiv_iff hCycleVec).mp (by simpa [hCycleVec] using hCycle_isCycle)

/-- Source contract for `QecReproduction.Toric5Winding.hCycleVec_not_mem_hx_range` with the stated hypotheses. -/
lemma hCycleVec_not_mem_hx_range :
    hCycleVec ∉ LinearMap.range (Matrix.mulVecLin toric5Hxᵀ) := by
  intro h
  have hspan : localEquiv hCycleVec ∈ faceSpan :=
    (local_mem_faceSpan_iff hCycleVec).mpr h
  have hL : L (localEquiv hCycleVec) = 0 := L_eq_zero_of_mem_faceSpan hspan
  have h1 : L hCycle = 1 := L_hCycle
  have h0 : L hCycle = 0 := by simpa [hCycleVec] using hL
  rw [h1] at h0
  exact one_ne_zero h0

/-- Source contract for `QecReproduction.Toric5Winding.hCycleVec_weight` with the stated hypotheses. -/
lemma hCycleVec_weight : bitWeight hCycleVec = 5 := by
  calc
    bitWeight hCycleVec = weight (localEquiv hCycleVec) := bitWeight_eq_localWeight _
    _ = weight hCycle := by simp [hCycleVec]
    _ = 5 := hCycle_weight

/-- Source contract for `QecReproduction.Toric5Winding.toric5_cssDistance_le_five` with the stated hypotheses. -/
theorem toric5_cssDistance_le_five : cssDistance toric5 ≤ (5 : ℕ∞) := by
  unfold cssDistance
  apply min_le_iff.mpr
  right
  apply sInf_le
  refine ⟨hCycleVec, hCycleVec_hz, hCycleVec_not_mem_hx_range, ?_⟩
  exact_mod_cast hCycleVec_weight

/-- Source contract for `QecReproduction.Toric5Winding.toric5_cssDistance_eq_five` with the stated hypotheses. -/
theorem toric5_cssDistance_eq_five : cssDistance toric5 = 5 :=
  le_antisymm toric5_cssDistance_le_five toric5_cssDistance_ge_five

/-- The distance-5 toric code corrects every Pauli error of weight at most 2
under the minimum-weight decoding definition.  This is a finite-weight
correctness guarantee, not an efficient decoder implementation. -/
theorem toric5_minWeightDecoder_correctsUpTo :
    CorrectsUpTo (clause1Prog toric5) 2 := by
  apply clause1Prog_correctsUpTo
  rw [toric5_cssDistance_eq_five]
  norm_num

end QecReproduction.Toric5Winding
