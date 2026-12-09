module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Tactic

/-!
# Rectangular torus: nonzero cohomology forces weight at least `min Lx Ly`

This file isolates the two-dimensional rectangular torus step needed by the
`Lz = 2` slab lower-bound programme.  The model has `Lx` rows and `Ly`
columns, with periodic horizontal and vertical edges.  A one-cochain `u` is a
cocycle when every square face has even boundary.  We prove that every
non-coboundary cocycle has Hamming weight at least `min Lx Ly`.

The proof is deliberately elementary:

* the row parity `∑_c u(H r c)` and the column parity `∑_r u(V r c)` are
  invariant for a cocycle;
* if both parities vanish, an explicit path potential constructs a coboundary;
* a nonzero row parity forces one horizontal edge in every row, and a nonzero
  column parity forces one vertical edge in every column.

No `sorry`, `admit`, or additional axiom is used.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped BigOperators

namespace QecReproduction

abbrev REdge (Lx Ly : Nat) := Fin Lx × Fin Ly × Bool
abbrev RVertex (Lx Ly : Nat) := Fin Lx × Fin Ly

def rH {Lx Ly : Nat} (r : Fin Lx) (c : Fin Ly) : REdge Lx Ly := (r, c, false)
def rV {Lx Ly : Nat} (r : Fin Lx) (c : Fin Ly) : REdge Lx Ly := (r, c, true)

/-- Boundary of the square face at `(r,c)`. -/
def rFace {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]
    (u : REdge Lx Ly → ZMod 2) (r : Fin Lx) (c : Fin Ly) : ZMod 2 :=
  u (rH r c) + u (rH (r + 1) c) + u (rV r c) + u (rV r (c + 1))

def IsCocycle {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]
    (u : REdge Lx Ly → ZMod 2) : Prop :=
  ∀ r c, rFace u r c = 0

def rSupport {Lx Ly : Nat} (u : REdge Lx Ly → ZMod 2) : Finset (REdge Lx Ly) :=
  Finset.univ.filter (fun e => u e ≠ 0)

def rWeight {Lx Ly : Nat} (u : REdge Lx Ly → ZMod 2) : Nat :=
  (rSupport u).card

/-- Row parity: sum of the horizontal edges in a fixed row. -/
def hRowParity {Lx Ly : Nat} (u : REdge Lx Ly → ZMod 2) (r : Fin Lx) : ZMod 2 :=
  ∑ c : Fin Ly, u (rH r c)

/-- Column parity: sum of the vertical edges in a fixed column. -/
def vColParity {Lx Ly : Nat} (u : REdge Lx Ly → ZMod 2) (c : Fin Ly) : ZMod 2 :=
  ∑ r : Fin Lx, u (rV r c)

/-- A coboundary of a vertex potential. -/
def IsCoboundary {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]
    (u : REdge Lx Ly → ZMod 2) : Prop :=
  ∃ φ : RVertex Lx Ly → ZMod 2,
    (∀ r c, u (rH r c) = φ (r, c) + φ (r, c + 1)) ∧
    (∀ r c, u (rV r c) = φ (r, c) + φ (r + 1, c))

/-- Concrete nonzero `H^1` certificate: a cocycle which is not a coboundary. -/
def NonzeroCohomologyClass {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]
    (u : REdge Lx Ly → ZMod 2) : Prop :=
  IsCocycle u ∧ ¬ IsCoboundary u

lemma rFace_add {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]
    (u v : REdge Lx Ly → ZMod 2) (r : Fin Lx) (c : Fin Ly) :
    rFace (fun e => u e + v e) r c = rFace u r c + rFace v r c := by
  simp [rFace, add_assoc, add_left_comm, add_comm]

lemma rect_sum_shift_succ {n : Nat} [NeZero n] (f : Fin n → ZMod 2) :
    (∑ i : Fin n, f (i + 1)) = ∑ i : Fin n, f i := by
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

lemma eq_of_add_eq_zero_zmod2 {a b : ZMod 2} (h : a + b = 0) : a = b := by
  have h' := congrArg (fun x => x + b) h
  simpa [add_assoc, CharTwo.add_self_eq_zero] using h'

lemma fin_const_of_succ_eq {n : Nat} [NeZero (n + 1)]
    {p : Fin (n + 1) → ZMod 2} (hstep : ∀ i, p i = p (i + 1)) :
    ∀ i, p i = p 0 := by
  intro i
  refine Fin.induction (motive := fun i => p i = p 0) ?_ ?_ i
  · rfl
  · intro j ih
    have h := hstep (Fin.castSucc j)
    have hs : (Fin.castSucc j + 1 : Fin (n + 1)) = j.succ := by
      ext
      simp
    rw [hs] at h
    exact h.symm.trans ih

lemma hRowParity_step {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]
    {u : REdge Lx Ly → ZMod 2} (hcoch : IsCocycle u) (r : Fin Lx) :
    hRowParity u r = hRowParity u (r + 1) := by
  have hsum : (∑ c : Fin Ly, rFace u r c) = 0 := by
    apply Finset.sum_eq_zero
    intro c _
    exact hcoch r c
  have hcalc : (∑ c : Fin Ly, rFace u r c) =
      hRowParity u r + hRowParity u (r + 1) := by
    simp only [rFace, hRowParity, Finset.sum_add_distrib]
    rw [rect_sum_shift_succ (fun c => u (rV r c))]
    simp [add_assoc, add_left_comm, add_comm,
      CharTwo.add_self_eq_zero]
  rw [hcalc] at hsum
  exact eq_of_add_eq_zero_zmod2 hsum

lemma vColParity_step {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]
    {u : REdge Lx Ly → ZMod 2} (hcoch : IsCocycle u) (c : Fin Ly) :
    vColParity u c = vColParity u (c + 1) := by
  have hsum : (∑ r : Fin Lx, rFace u r c) = 0 := by
    apply Finset.sum_eq_zero
    intro r _
    exact hcoch r c
  have hcalc : (∑ r : Fin Lx, rFace u r c) =
      vColParity u c + vColParity u (c + 1) := by
    simp only [rFace, vColParity, Finset.sum_add_distrib]
    rw [rect_sum_shift_succ (fun r => u (rH r c))]
    simp [CharTwo.add_self_eq_zero]
  rw [hcalc] at hsum
  exact eq_of_add_eq_zero_zmod2 hsum

lemma hRowParity_eq_zero {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]
    {u : REdge Lx Ly → ZMod 2} (hcoch : IsCocycle u)
    (h0 : hRowParity u 0 = 0) (r : Fin Lx) :
    hRowParity u r = 0 := by
  cases Lx with
  | zero => exact r.elim0
  | succ n =>
      have hstep : ∀ i : Fin (n + 1), hRowParity u i = hRowParity u (i + 1) :=
        fun i => hRowParity_step hcoch i
      have hconst := fin_const_of_succ_eq (p := fun i : Fin (n + 1) => hRowParity u i) hstep r
      simpa [h0] using hconst

lemma vColParity_eq_zero {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]
    {u : REdge Lx Ly → ZMod 2} (hcoch : IsCocycle u)
    (h0 : vColParity u 0 = 0) (c : Fin Ly) :
    vColParity u c = 0 := by
  cases Ly with
  | zero => exact c.elim0
  | succ n =>
      have hstep : ∀ i : Fin (n + 1), vColParity u i = vColParity u (i + 1) :=
        fun i => vColParity_step hcoch i
      have hconst := fin_const_of_succ_eq (p := fun i : Fin (n + 1) => vColParity u i) hstep c
      simpa [h0] using hconst


lemma hRowParity_eq {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]
    {u : REdge Lx Ly → ZMod 2} (hcoch : IsCocycle u) (r s : Fin Lx) :
    hRowParity u r = hRowParity u s := by
  cases Lx with
  | zero => exact r.elim0
  | succ n =>
      have hstep : ∀ i : Fin (n + 1), hRowParity u i = hRowParity u (i + 1) :=
        fun i => hRowParity_step hcoch i
      exact (fin_const_of_succ_eq (p := fun i : Fin (n + 1) => hRowParity u i) hstep r).trans
        (fin_const_of_succ_eq (p := fun i : Fin (n + 1) => hRowParity u i) hstep s).symm

lemma vColParity_eq {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]
    {u : REdge Lx Ly → ZMod 2} (hcoch : IsCocycle u) (c d : Fin Ly) :
    vColParity u c = vColParity u d := by
  cases Ly with
  | zero => exact c.elim0
  | succ n =>
      have hstep : ∀ i : Fin (n + 1), vColParity u i = vColParity u (i + 1) :=
        fun i => vColParity_step hcoch i
      exact (fin_const_of_succ_eq (p := fun i : Fin (n + 1) => vColParity u i) hstep c).trans
        (fin_const_of_succ_eq (p := fun i : Fin (n + 1) => vColParity u i) hstep d).symm

noncomputable def hPrefix {Lx Ly : Nat} [NeZero Lx]
    (u : REdge Lx Ly → ZMod 2) (c : Fin Ly) : ZMod 2 :=
  Finset.sum (Finset.Iio c) (fun j => u (rH (0 : Fin Lx) j))

noncomputable def vPrefix {Lx Ly : Nat}
    (u : REdge Lx Ly → ZMod 2) (r : Fin Lx) (c : Fin Ly) : ZMod 2 :=
  Finset.sum (Finset.Iio r) (fun i => u (rV i c))

noncomputable def pathPotential {Lx Ly : Nat} [NeZero Lx]
    (u : REdge Lx Ly → ZMod 2) (r : Fin Lx) (c : Fin Ly) : ZMod 2 :=
  hPrefix u c + vPrefix u r c

lemma hPrefix_zero {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]
    (u : REdge Lx Ly → ZMod 2) :
    hPrefix u (0 : Fin Ly) = 0 := by
  rw [hPrefix]
  apply Finset.sum_eq_zero
  intro j hj
  simp at hj

lemma vPrefix_zero {Lx Ly : Nat} [NeZero Lx]
    (u : REdge Lx Ly → ZMod 2) (c : Fin Ly) :
    vPrefix u (0 : Fin Lx) c = 0 := by
  rw [vPrefix]
  apply Finset.sum_eq_zero
  intro i hi
  simp at hi

lemma pathPotential_zero_row {Lx Ly : Nat} [NeZero Lx]
    (u : REdge Lx Ly → ZMod 2) (c : Fin Ly) :
    pathPotential u (0 : Fin Lx) c = hPrefix u c := by
  simp [pathPotential, vPrefix_zero]

lemma hPrefix_succ {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]
    (u : REdge Lx Ly → ZMod 2) (c : Fin Ly) (h : c.val + 1 < Ly) :
    hPrefix u (c + 1) = hPrefix u c + u (rH (0 : Fin Lx) c) := by
  have hI : Finset.Iio (c + 1) = insert c (Finset.Iio c) := by
    rw [Finset.Iio_insert c]
    ext a
    have hc : (c + 1).val = c.val + 1 := by
      simp [Fin.val_add, Nat.mod_eq_of_lt h]
    simp only [Finset.mem_Iio, Finset.mem_Iic, Fin.lt_def, Fin.le_def, hc]
    constructor <;> intro ha <;> omega
  rw [hPrefix, hI, Finset.sum_insert (by simp)]
  simp [hPrefix, add_comm]

lemma vPrefix_succ {Lx Ly : Nat} [NeZero Lx] [_neZeroLy : NeZero Ly]
    (u : REdge Lx Ly → ZMod 2) (r : Fin Lx) (c : Fin Ly)
    (h : r.val + 1 < Lx) :
    vPrefix u (r + 1) c = vPrefix u r c + u (rV r c) := by
  have hI : Finset.Iio (r + 1) = insert r (Finset.Iio r) := by
    rw [Finset.Iio_insert r]
    ext a
    have hr : (r + 1).val = r.val + 1 := by
      simp [Fin.val_add, Nat.mod_eq_of_lt h]
    simp only [Finset.mem_Iio, Finset.mem_Iic, Fin.lt_def, Fin.le_def, hr]
    constructor <;> intro ha <;> omega
  rw [vPrefix, hI, Finset.sum_insert (by simp)]
  simp [vPrefix, add_comm]

lemma hPrefix_last_add {Lx n : Nat} [NeZero Lx]
    (u : REdge Lx (n + 1) → ZMod 2) :
    hPrefix u (Fin.last n) + u (rH (0 : Fin Lx) (Fin.last n)) =
      hRowParity u 0 := by
  rw [hPrefix, hRowParity, Fin.Iio_last_eq_map]
  rw [Finset.sum_map]
  rw [Fin.sum_univ_castSucc]
  simp [add_comm]

lemma vPrefix_last_add {n Ly : Nat} [_neZeroLy : NeZero Ly]
    (u : REdge (n + 1) Ly → ZMod 2) (c : Fin Ly) :
    vPrefix u (Fin.last n) c + u (rV (Fin.last n) c) =
      vColParity u c := by
  rw [vPrefix, vColParity, Fin.Iio_last_eq_map]
  rw [Finset.sum_map]
  rw [Fin.sum_univ_castSucc]
  simp [add_comm]

lemma vPrefix_add_succ {n Ly : Nat} [NeZero Ly]
    (u : REdge (n + 1) Ly → ZMod 2) (hcoch : IsCocycle u)
    (r : Fin (n + 1)) (c : Fin Ly) :
    vPrefix u r c + vPrefix u r (c + 1) =
      u (rH (0 : Fin (n + 1)) c) + u (rH r c) := by
  refine Fin.induction
    (motive := fun r => vPrefix u r c + vPrefix u r (c + 1) =
      u (rH (0 : Fin (n + 1)) c) + u (rH r c)) ?_ ?_ r
  · simp [vPrefix_zero, CharTwo.add_self_eq_zero]
  · intro i ih
    let r : Fin (n + 1) := Fin.castSucc i
    have hr : r.val + 1 < n + 1 := by
      simp [r, Fin.val_castSucc]
    have hr' : (r + 1 : Fin (n + 1)) = i.succ := by
      ext
      simp [r]
    change vPrefix u (i.succ) c + vPrefix u (i.succ) (c + 1) =
      u (rH (0 : Fin (n + 1)) c) + u (rH i.succ c)
    rw [← hr']
    have hsucc_c := vPrefix_succ u r c hr
    have hsucc_c' := vPrefix_succ u r (c + 1) hr
    have hface := hcoch r c
    have hv : u (rV r c) + u (rV r (c + 1)) =
        u (rH r c) + u (rH (r + 1) c) := by
      have h := hface
      simp only [rFace] at h
      have h' : (u (rH r c) + u (rH (r + 1) c)) +
          (u (rV r c) + u (rV r (c + 1))) = 0 := by
        simpa [add_assoc] using h
      exact (eq_of_add_eq_zero_zmod2 h').symm
    calc
      vPrefix u (r + 1) c + vPrefix u (r + 1) (c + 1)
          = (vPrefix u r c + u (rV r c)) +
              (vPrefix u r (c + 1) + u (rV r (c + 1))) := by
              rw [hsucc_c, hsucc_c']
      _ = (vPrefix u r c + vPrefix u r (c + 1)) +
              (u (rV r c) + u (rV r (c + 1))) := by abel
      _ = (u (rH (0 : Fin (n + 1)) c) + u (rH r c)) +
              (u (rH r c) + u (rH (r + 1) c)) := by
              rw [ih, hv]
      _ = u (rH (0 : Fin (n + 1)) c) + u (rH (r + 1) c) := by
              have hbb : u (rH r c) + u (rH r c) = 0 :=
                CharTwo.add_self_eq_zero _
              calc
                (u (rH (0 : Fin (n + 1)) c) + u (rH r c)) +
                    (u (rH r c) + u (rH (r + 1) c))
                    = (u (rH (0 : Fin (n + 1)) c) +
                        (u (rH r c) + u (rH r c))) +
                        u (rH (r + 1) c) := by abel
                _ = (u (rH (0 : Fin (n + 1)) c) + 0) +
                        u (rH (r + 1) c) := by rw [hbb]
                _ = u (rH (0 : Fin (n + 1)) c) +
                        u (rH (r + 1) c) := by simp

lemma add_add_self_cancel_zmod2 (a b : ZMod 2) : a + (a + b) = b := by
  rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]

lemma hEdge_nonwrap_succ {n Ly : Nat} [NeZero Ly]
    (u : REdge (n + 1) Ly → ZMod 2) (hcoch : IsCocycle u)
    (r : Fin (n + 1)) (c : Fin Ly)
    (h : c.val + 1 < Ly) :
    pathPotential u r c + pathPotential u r (c + 1) = u (rH r c) := by
  have hpref := hPrefix_succ u c h
  have hv := vPrefix_add_succ u hcoch r c
  have hh : hPrefix u c + hPrefix u (c + 1) = u (rH (0 : Fin (n + 1)) c) := by
    rw [hpref]
    exact add_add_self_cancel_zmod2 _ _
  calc
    pathPotential u r c + pathPotential u r (c + 1)
        = (hPrefix u c + hPrefix u (c + 1)) +
            (vPrefix u r c + vPrefix u r (c + 1)) := by
            simp [pathPotential]
            abel
    _ = u (rH (0 : Fin (n + 1)) c) +
          (u (rH (0 : Fin (n + 1)) c) + u (rH r c)) := by
            rw [hh, hv]
    _ = u (rH r c) := by
            rw [add_add_self_cancel_zmod2]

lemma hEdge_wrap_succ {n m : Nat}
    (u : REdge (n + 1) (m + 1) → ZMod 2) (hcoch : IsCocycle u)
    (hrow0 : hRowParity u 0 = 0) (r : Fin (n + 1)) :
    pathPotential u r (Fin.last m) + pathPotential u r 0 = u (rH r (Fin.last m)) := by
  have hlast : (Fin.last m + 1 : Fin (m + 1)) = 0 := by
    ext
    simp
  have hv := vPrefix_add_succ u hcoch r (Fin.last m)
  rw [hlast] at hv
  have hpref := hPrefix_last_add u
  have hpref0 : hPrefix u (Fin.last m) = u (rH (0 : Fin (n + 1)) (Fin.last m)) := by
    have hz : hPrefix u (Fin.last m) +
        u (rH (0 : Fin (n + 1)) (Fin.last m)) = 0 := by
      simpa [hrow0] using hpref
    exact eq_of_add_eq_zero_zmod2 hz
  calc
    pathPotential u r (Fin.last m) + pathPotential u r 0
        = hPrefix u (Fin.last m) +
            (vPrefix u r (Fin.last m) + vPrefix u r 0) := by
            simp [pathPotential, hPrefix_zero]
            abel
    _ = u (rH (0 : Fin (n + 1)) (Fin.last m)) +
          (u (rH (0 : Fin (n + 1)) (Fin.last m)) + u (rH r (Fin.last m))) := by
            rw [hpref0, hv]
    _ = u (rH r (Fin.last m)) := by
            rw [add_add_self_cancel_zmod2]

lemma vEdge_nonwrap_succ {n Ly : Nat} [NeZero Ly]
    (u : REdge (n + 1) Ly → ZMod 2) (r : Fin (n + 1)) (c : Fin Ly)
    (h : r.val + 1 < n + 1) :
    pathPotential u r c + pathPotential u (r + 1) c = u (rV r c) := by
  have hv := vPrefix_succ u r c h
  calc
    pathPotential u r c + pathPotential u (r + 1) c
        = vPrefix u r c + vPrefix u (r + 1) c := by
            rw [show pathPotential u r c + pathPotential u (r + 1) c =
              (hPrefix u c + hPrefix u c) +
                (vPrefix u r c + vPrefix u (r + 1) c) by
              simp [pathPotential]
              abel]
            rw [CharTwo.add_self_eq_zero, zero_add]
    _ = vPrefix u r c + (vPrefix u r c + u (rV r c)) := by rw [hv]
    _ = u (rV r c) := by rw [add_add_self_cancel_zmod2]

lemma vEdge_wrap_succ {n Ly : Nat} [NeZero Ly]
    (u : REdge (n + 1) Ly → ZMod 2) (hcoch : IsCocycle u)
    (hcol0 : vColParity u 0 = 0) (c : Fin Ly) :
    pathPotential u (Fin.last n) c + pathPotential u 0 c =
      u (rV (Fin.last n) c) := by
  have hcolc := vColParity_eq_zero hcoch hcol0 c
  have hv := vPrefix_last_add u c
  have hlast : vPrefix u (Fin.last n) c = u (rV (Fin.last n) c) := by
    have hz : vPrefix u (Fin.last n) c + u (rV (Fin.last n) c) = 0 := by
      simpa [hcolc] using hv
    exact eq_of_add_eq_zero_zmod2 hz
  calc
    pathPotential u (Fin.last n) c + pathPotential u 0 c
        = vPrefix u (Fin.last n) c := by
            rw [show pathPotential u (Fin.last n) c + pathPotential u 0 c =
              (hPrefix u c + hPrefix u c) + vPrefix u (Fin.last n) c by
              simp [pathPotential, vPrefix_zero]
              abel]
            rw [CharTwo.add_self_eq_zero, zero_add]
    _ = u (rV (Fin.last n) c) := hlast

lemma coboundary_of_parity_zero_succ {n m : Nat}
    (u : REdge (n + 1) (m + 1) → ZMod 2)
    (hcoch : IsCocycle u) (hrow0 : hRowParity u 0 = 0)
    (hcol0 : vColParity u 0 = 0) : IsCoboundary u := by
  refine ⟨fun v => pathPotential u v.1 v.2, ?_, ?_⟩
  · intro r c
    by_cases hc : c = Fin.last m
    · have hlast : (Fin.last m + 1 : Fin (m + 1)) = 0 := by
        ext
        simp
      subst c
      simpa [hlast] using (hEdge_wrap_succ u hcoch hrow0 r).symm
    · have hlt : c.val + 1 < m + 1 := by
        have hle : c.val ≤ m := Nat.le_of_lt_succ c.isLt
        have hne : c.val ≠ m := by
          intro hcm
          apply hc
          ext
          simpa [Fin.val_last] using hcm
        omega
      exact (hEdge_nonwrap_succ u hcoch r c hlt).symm
  · intro r c
    by_cases hr : r = Fin.last n
    · have hlast : (Fin.last n + 1 : Fin (n + 1)) = 0 := by
        ext
        simp
      subst r
      simpa [hlast] using (vEdge_wrap_succ u hcoch hcol0 c).symm
    · have hlt : r.val + 1 < n + 1 := by
        have hle : r.val ≤ n := Nat.le_of_lt_succ r.isLt
        have hne : r.val ≠ n := by
          intro hrn
          apply hr
          ext
          simpa [Fin.val_last] using hrn
        omega
      exact (vEdge_nonwrap_succ u r c hlt).symm

lemma coboundary_of_parity_zero {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]
    (u : REdge Lx Ly → ZMod 2) (hcoch : IsCocycle u)
    (hrow0 : hRowParity u 0 = 0) (hcol0 : vColParity u 0 = 0) :
    IsCoboundary u := by
  cases Lx with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
      cases Ly with
      | zero => exact (NeZero.ne 0 rfl).elim
      | succ m => exact coboundary_of_parity_zero_succ u hcoch hrow0 hcol0

lemma weight_ge_of_hRowParity_ne_zero {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]
    {u : REdge Lx Ly → ZMod 2} (hcoch : IsCocycle u)
    (h0 : hRowParity u 0 ≠ 0) : Lx ≤ rWeight u := by
  have hrows : ∀ r : Fin Lx, hRowParity u r ≠ 0 := by
    intro r hr
    exact h0 ((hRowParity_eq hcoch r 0).symm.trans hr)
  let c (r : Fin Lx) : Fin Ly := Classical.choose
    (Finset.exists_ne_zero_of_sum_ne_zero (hrows r))
  let f : Fin Lx → REdge Lx Ly := fun r => rH r (c r)
  have hc : ∀ r, u (f r) ≠ 0 := by
    intro r
    exact (Classical.choose_spec
      (Finset.exists_ne_zero_of_sum_ne_zero (hrows r))).2
  have hsubset : Finset.univ.image f ⊆ rSupport u := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨r, _, rfl⟩
    simpa [rSupport] using hc r
  have hinj : Function.Injective f := by
    intro r s hrs
    have hval := congrArg (fun e : REdge Lx Ly => e.1) hrs
    simpa [f, rH] using hval
  have hcard : (Finset.univ.image f).card ≤ (rSupport u).card :=
    Finset.card_le_card hsubset
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ,
    Fintype.card_fin] at hcard
  simpa [rWeight] using hcard

lemma weight_ge_of_vColParity_ne_zero {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]
    {u : REdge Lx Ly → ZMod 2} (hcoch : IsCocycle u)
    (h0 : vColParity u 0 ≠ 0) : Ly ≤ rWeight u := by
  have hcols : ∀ c : Fin Ly, vColParity u c ≠ 0 := by
    intro c hc
    exact h0 ((vColParity_eq hcoch c 0).symm.trans hc)
  let r (c : Fin Ly) : Fin Lx := Classical.choose
    (Finset.exists_ne_zero_of_sum_ne_zero (hcols c))
  let f : Fin Ly → REdge Lx Ly := fun c => rV (r c) c
  have hc : ∀ c, u (f c) ≠ 0 := by
    intro c
    exact (Classical.choose_spec
      (Finset.exists_ne_zero_of_sum_ne_zero (hcols c))).2
  have hsubset : Finset.univ.image f ⊆ rSupport u := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨c, _, rfl⟩
    simpa [rSupport] using hc c
  have hinj : Function.Injective f := by
    intro c d hcd
    have hval := congrArg (fun e : REdge Lx Ly => e.2.1) hcd
    simpa [f, rV] using hval
  have hcard : (Finset.univ.image f).card ≤ (rSupport u).card :=
    Finset.card_le_card hsubset
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ,
    Fintype.card_fin] at hcard
  simpa [rWeight] using hcard

theorem torus_cocycle_weight_ge_min {Lx Ly : Nat} [NeZero Lx] [NeZero Ly]
    (_hx : 3 ≤ Lx) (_hy : 3 ≤ Ly) {u : REdge Lx Ly → ZMod 2}
    (hcoch : IsCocycle u) (hnonzero : NonzeroCohomologyClass u) :
    min Lx Ly ≤ rWeight u := by
  have hpar : hRowParity u 0 ≠ 0 ∨ vColParity u 0 ≠ 0 := by
    by_contra h
    simp only [not_or, not_not] at h
    exact hnonzero.2 (coboundary_of_parity_zero u hcoch h.1 h.2)
  rcases hpar with hrow | hcol
  · exact le_trans (Nat.min_le_left Lx Ly)
      (weight_ge_of_hRowParity_ne_zero hcoch hrow)
  · exact le_trans (Nat.min_le_right Lx Ly)
      (weight_ge_of_vColParity_ne_zero hcoch hcol)

end QecReproduction
