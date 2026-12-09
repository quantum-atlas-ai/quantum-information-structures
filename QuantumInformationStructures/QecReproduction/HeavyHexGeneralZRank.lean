module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic

/-!
# General odd-`d` heavy-hexagon Z-gauge rank

This file parameterizes the diagonal path blocks behind the d=7 Z-gauge
witness.  For `d = 2*r+1`, the odd data cells split into `2*r` diagonals
(positive and negative slope).  Each diagonal is a path; the Z surface gauges
are its path edges and the top/bottom boundary gauge is a singleton at the
root.  The local block is upper triangular with unit diagonal, and the global
matrix is block diagonal.  Hence the selected Z-gauge rows are independent.

The matrix below is the parameterized selected-column diagonal-block model.  The
forward coordinate map `hhZCell` is now injective and gives a bijection onto its
image (`hhZCellEquiv`).  Surjectivity onto all `HHOddCell r`, the inverse
`ofActual`, and the identification with the concrete `hhSurfaceSupport` /
boundary support functions are recorded as residuals in
`heavy-hex-general-zrank.md`; this file does not silently identify the two.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

open Matrix

namespace QecReproduction

variable {R : Type*} [Field R]

/-- The local Z block for a path with `n` odd cells.  Row `i < n-1` is the
path edge between vertices `i` and `i+1`; the last row is the boundary
singleton at the root.  This is upper triangular with unit diagonal. -/
def hhZPathMatrix (n : Nat) : Matrix (Fin n) (Fin n) R :=
  fun i j =>
    if i.val + 1 = n then
      (if j.val = i.val then 1 else 0)
    else
      (if j.val = i.val ∨ j.val = i.val + 1 then 1 else 0)

/-- Source contract for `QecReproduction.hhZPathMatrix_block` with the stated hypotheses. -/
lemma hhZPathMatrix_block (n : Nat) :
    (hhZPathMatrix (R := R) n).BlockTriangular id := by
  intro i j hij
  simp only [hhZPathMatrix]
  have hlt : j.val < i.val := hij
  by_cases hi : i.val + 1 = n
  · have hne : j.val ≠ i.val := by omega
    simp [hi, hne]
  · have hne1 : j.val ≠ i.val := by omega
    have hne2 : j.val ≠ i.val + 1 := by omega
    simp [hi, hne1, hne2]

/-- Source contract for `QecReproduction.hhZPathMatrix_diag` with the stated hypotheses. -/
lemma hhZPathMatrix_diag (n : Nat) :
    ∀ i : Fin n, hhZPathMatrix (R := R) n i i = 1 := by
  intro i
  by_cases hi : i.val + 1 = n
  · simp [hhZPathMatrix, hi]
  · simp [hhZPathMatrix, hi]

/-- Source contract for `QecReproduction.hhZPathMatrix_det` with the stated hypotheses. -/
lemma hhZPathMatrix_det (n : Nat) :
    (hhZPathMatrix (R := R) n).det ≠ 0 := by
  rw [Matrix.det_of_isUpperTriangular (hhZPathMatrix_block (R := R) n)]
  simp [hhZPathMatrix_diag]

/-- Source contract for `QecReproduction.hhZPathMatrix_rank` with the stated hypotheses. -/
lemma hhZPathMatrix_rank (n : Nat) :
    (hhZPathMatrix (R := R) n).rank = n := by
  have hunit : IsUnit (hhZPathMatrix (R := R) n) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr (hhZPathMatrix_det (R := R) n)
  calc
    (hhZPathMatrix (R := R) n).rank = Fintype.card (Fin n) :=
      Matrix.rank_of_isUnit _ hunit
    _ = n := by simp

/-- Source contract for `QecReproduction.hhZPathRows_linearIndependent` with the stated hypotheses. -/
theorem hhZPathRows_linearIndependent (n : Nat) :
    LinearIndependent R (hhZPathMatrix (R := R) n).row := by
  have hunit : IsUnit (hhZPathMatrix (R := R) n) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr (hhZPathMatrix_det (R := R) n)
  exact Matrix.linearIndependent_rows_of_isUnit hunit


/-- The `2*r` diagonals comprising the odd cells, indexed by magnitude `m` and
the sign bit (`false` = negative/top root, `true` = positive/bottom root). -/
abbrev HHDiag (r : Nat) := Fin r × Bool

/-- Number of odd cells on a diagonal of magnitude `2*m+1` when `d = 2*r+1`. -/
def hhZDiagSize (r : Nat) (k : HHDiag r) : Nat := 2 * (r - k.1.val)

/-- Rows/selected columns of the parameterized Z-gauge matrix. -/
abbrev HHRow (r : Nat) := Σ k : HHDiag r, Fin (hhZDiagSize r k)

/-- The parameterized Z-gauge matrix on the selected odd cells.  Each diagonal
is a path block followed by its boundary-root row. -/
def hhZGaugeMatrix (r : Nat) :
    Matrix (HHRow r) (HHRow r) R :=
  Matrix.blockDiagonal' (fun k : HHDiag r =>
    hhZPathMatrix (R := R) (hhZDiagSize r k))

/-- Source contract for `QecReproduction.hhZGaugeMatrix_rows_linearIndependent` with the stated hypotheses. -/
theorem hhZGaugeMatrix_rows_linearIndependent (r : Nat) :
    LinearIndependent R (hhZGaugeMatrix (R := R) r).row := by
  rw [Fintype.linearIndependent_iff]
  intro c hc row
  rcases row with ⟨k, p⟩
  have hblockAll (q : Fin (hhZDiagSize r k)) :
      (∑ i : Fin (hhZDiagSize r k),
        c ⟨k, i⟩ * hhZPathMatrix (R := R) (hhZDiagSize r k) i q) = 0 := by
    have h := congr_fun hc ⟨k, q⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    rw [← Finset.univ_sigma_univ, Finset.sum_sigma] at h
    rw [Finset.sum_eq_single k] at h
    · simpa [hhZGaugeMatrix] using h
    · intro k' _ hk'
      simp [hhZGaugeMatrix, Matrix.blockDiagonal'_apply_ne, hk']
    · intro hk
      simp at hk
  have hblock' :
      (∑ i : Fin (hhZDiagSize r k),
        c ⟨k, i⟩ • (hhZPathMatrix (R := R) (hhZDiagSize r k)).row i) = 0 := by
    funext q
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hblockAll q
  exact (Fintype.linearIndependent_iff.mp
    (hhZPathRows_linearIndependent (R := R) (hhZDiagSize r k)))
    (fun i => c ⟨k, i⟩) hblock' p


/-- Source contract for `QecReproduction.hhZDiagSum_two` with the stated hypotheses. -/
lemma hhZDiagSum_two (r : Nat) :
    2 * (∑ x : Fin r, (r - x.val)) = r * (r + 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun x => r - x) r]
  have hreflect := Finset.sum_range_reflect (fun x : Nat => x + 1) r
  have hleft : (∑ x ∈ Finset.range r, (r - x)) =
      (∑ x ∈ Finset.range r, (r - 1 - x + 1)) := by
    apply Finset.sum_congr rfl
    intro x hx
    have hx' : x < r := Finset.mem_range.mp hx
    omega
  rw [hleft, hreflect, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.mul_one]
  have h1 : (∑ x ∈ Finset.range r, x) * 2 = r * (r - 1) :=
    Finset.sum_range_id_mul_two r
  have h2 : 2 * (∑ x ∈ Finset.range r, x) = r * (r - 1) := by
    simpa [mul_comm] using h1
  have h3 : r * (r + 1) = r * (r - 1) + 2 * r := by
    cases r with
    | zero => simp
    | succ n =>
      simp only [Nat.add_sub_cancel]
      ring
  calc
    2 * ((∑ x ∈ Finset.range r, x) + r) =
        2 * (∑ x ∈ Finset.range r, x) + 2 * r := by ring_nf
    _ = r * (r - 1) + 2 * r := by rw [h2]
    _ = r * (r + 1) := by rw [h3]

/-- Source contract for `QecReproduction.hhZDiagSize_sum` with the stated hypotheses. -/
lemma hhZDiagSize_sum (r : Nat) :
    (∑ k : HHDiag r, hhZDiagSize r k) = 2 * r * (r + 1) := by
  have hsum : (∑ k : HHDiag r, hhZDiagSize r k) =
      4 * (∑ x : Fin r, (r - x.val)) := by
    simp only [HHDiag, hhZDiagSize, Fintype.sum_prod_type, Finset.sum_const,
      nsmul_eq_mul, Finset.card_univ, Fintype.card_bool]
    ring_nf
    rw [Finset.sum_mul]
  rw [hsum]
  have h2 := hhZDiagSum_two r
  calc
    4 * (∑ x : Fin r, (r - x.val)) = 2 * (2 * (∑ x : Fin r, (r - x.val))) := by ring
    _ = 2 * (r * (r + 1)) := by rw [h2]
    _ = 2 * r * (r + 1) := by ring

/-- Source contract for `QecReproduction.hhZGaugeMatrix_rank` with the stated hypotheses. -/
theorem hhZGaugeMatrix_rank (r : Nat) :
    (hhZGaugeMatrix (R := R) r).rank = 2 * r * (r + 1) := by
  rw [LinearIndependent.rank_matrix (hhZGaugeMatrix_rows_linearIndependent (R := R) r)]
  rw [Fintype.card_sigma]
  simpa using hhZDiagSize_sum r


/-- Source contract for `QecReproduction.hhZGaugeMatrix_rank_odd` with the stated hypotheses. -/
theorem hhZGaugeMatrix_rank_odd (d r : Nat) (hd : d = 2 * r + 1) :
    (hhZGaugeMatrix (R := ZMod 2) r).rank = (d * d - 1) / 2 := by
  rw [hd, hhZGaugeMatrix_rank]
  have h : ((2 * r + 1) * (2 * r + 1) - 1) / 2 = 2 * r * (r + 1) := by
    have hnum : (2 * r + 1) * (2 * r + 1) - 1 = 4 * r * (r + 1) := by
      cases r with
      | zero => norm_num
      | succ n =>
        ring_nf
        omega
    rw [hnum]
    rw [show 4 * r * (r + 1) = 2 * (2 * r * (r + 1)) by ring]
    rw [Nat.mul_div_right _ (by norm_num : 0 < 2)]
  exact h.symm


/-- Number of Z gauges in the parameterized construction (`d = 2*r+1`). -/
def hhZGaugeCount (r : Nat) : Nat := 2 * r * (r + 1)

/-- Source contract for `QecReproduction.hhZGaugeCount_eq_odd` with the stated hypotheses. -/
lemma hhZGaugeCount_eq_odd (r : Nat) :
    hhZGaugeCount r = ((2 * r + 1) * (2 * r + 1) - 1) / 2 := by
  have hnum : (2 * r + 1) * (2 * r + 1) - 1 = 4 * r * (r + 1) := by
    cases r with
    | zero => norm_num
    | succ n =>
      ring_nf
      omega
  rw [hhZGaugeCount, hnum]
  rw [show 4 * r * (r + 1) = 2 * (2 * r * (r + 1)) by ring]
  rw [Nat.mul_div_right _ (by norm_num : 0 < 2)]

/-- Alias with the name used by the finite d=7 witness and the research notes. -/
theorem hhZGaugeMatrix_rank_zmod2 (r : Nat) :
    (hhZGaugeMatrix (R := ZMod 2) r).rank = 2 * r * (r + 1) :=
  hhZGaugeMatrix_rank (R := ZMod 2) r


/-- Actual odd-parity cell type for the `d = 2*r+1` patch. -/
abbrev HHOddCell (r : Nat) :=
  {p : Fin (2 * r + 1) × Fin (2 * r + 1) //
    (p.1.val + p.2.val) % 2 = 1}

/-- Forward coordinate map from the diagonal block index to a data cell. -/
def hhZCellRaw (r : Nat) (k : HHDiag r)
    (p : Fin (hhZDiagSize r k)) :
    Fin (2 * r + 1) × Fin (2 * r + 1) :=
  if k.2 then
    (⟨2 * k.1.val + 1 + p.val, by
        have hp : p.val < 2 * (r - k.1.val) := by
          exact p.isLt
        omega⟩,
     ⟨p.val, by
        have hp : p.val < 2 * (r - k.1.val) := by
          exact p.isLt
        omega⟩)
  else
    (⟨hhZDiagSize r k - 1 - p.val, by
        have hp : p.val < 2 * (r - k.1.val) := by
          exact p.isLt
        simp [hhZDiagSize]
        omega⟩,
     ⟨2 * r - p.val, by
        have hp : p.val < 2 * (r - k.1.val) := by
          exact p.isLt
        omega⟩)

/-- Source contract for `QecReproduction.hhZCellRaw_odd` with the stated hypotheses. -/
lemma hhZCellRaw_odd (r : Nat) (k : HHDiag r)
    (p : Fin (hhZDiagSize r k)) :
    ((hhZCellRaw r k p).1.val + (hhZCellRaw r k p).2.val) % 2 = 1 := by
  unfold hhZCellRaw
  by_cases hk : k.2
  · simp [hk]
    omega
  · simp [hk, hhZDiagSize]
    omega

def hhZCell (r : Nat) (k : HHDiag r) (p : Fin (hhZDiagSize r k)) :
    HHOddCell r :=
  ⟨hhZCellRaw r k p, hhZCellRaw_odd r k p⟩




/-- Source contract for `QecReproduction.hhZCellRaw_injective` with the stated hypotheses. -/
lemma hhZCellRaw_injective (r : Nat) :
    Function.Injective (fun x : HHRow r => hhZCellRaw r x.1 x.2) := by
  rintro ⟨⟨m, b⟩, p⟩ ⟨⟨m', b'⟩, p'⟩ h
  have hi := congrArg (fun z => z.1.val) h
  have hj := congrArg (fun z => z.2.val) h
  cases b <;> cases b'
  · -- both negative
    simp only [hhZCellRaw, Bool.false_eq_true, ite_false, hhZDiagSize] at hi hj
    have hp : p.val < 2 * (r - m.val) := p.isLt
    have hp' : p'.val < 2 * (r - m'.val) := p'.isLt
    have hpp : p.val = p'.val := by omega
    have hmm : m.val = m'.val := by omega
    have hm : m = m' := Fin.ext hmm
    subst hm
    have hp_eq : p = p' := Fin.ext hpp
    subst hp_eq
    rfl
  · -- negative / positive impossible
    simp only [hhZCellRaw, Bool.false_eq_true, ite_false, ite_true, hhZDiagSize] at hi hj
    have hp : p.val < 2 * (r - m.val) := p.isLt
    have hp' : p'.val < 2 * (r - m'.val) := p'.isLt
    omega
  · -- positive / negative impossible
    simp only [hhZCellRaw, Bool.false_eq_true, ite_false, ite_true, hhZDiagSize] at hi hj
    have hp : p.val < 2 * (r - m.val) := p.isLt
    have hp' : p'.val < 2 * (r - m'.val) := p'.isLt
    omega
  · -- both positive
    simp only [hhZCellRaw, ite_true] at hi hj
    have hp : p.val < 2 * (r - m.val) := p.isLt
    have hp' : p'.val < 2 * (r - m'.val) := p'.isLt
    have hpp : p.val = p'.val := by omega
    have hmm : m.val = m'.val := by omega
    have hm : m = m' := Fin.ext hmm
    subst hm
    have hp_eq : p = p' := Fin.ext hpp
    subst hp_eq
    rfl

/-- Source contract for `QecReproduction.hhZCell_injective` with the stated hypotheses. -/
lemma hhZCell_injective (r : Nat) :
    Function.Injective (fun x : HHRow r => hhZCell r x.1 x.2) := by
  rintro x y h
  exact hhZCellRaw_injective r (congrArg Subtype.val h)

/-- The forward coordinate map is a bijection onto its image.  Surjectivity onto
all `HHOddCell r` (and hence an inverse `ofActual`) is not yet proved. -/
noncomputable def hhZCellEquiv (r : Nat) :
    HHRow r ≃ Set.range (fun x : HHRow r => hhZCell r x.1 x.2) :=
  Equiv.ofInjective _ (hhZCell_injective r)


/-- Candidate preimage of an odd data cell in diagonal/local coordinates.
The inverse laws are not proved yet; see `heavy-hex-general-zrank.md`. -/
def hhZCellOfActual (r : Nat) (c : HHOddCell r) : HHRow r :=
  let i := c.val.1.val
  let j := c.val.2.val
  if h : i < j then
    let q := j - i
    let m := q / 2
    ⟨(⟨m, by
        have hqodd : q % 2 = 1 := by omega
        have hq : q = 2 * (q / 2) + 1 := by
          have hmod := Nat.div_add_mod q 2
          omega
        omega⟩, false),
      ⟨2 * r - j, by
        have hqodd : q % 2 = 1 := by omega
        have hq : q = 2 * (q / 2) + 1 := by
          have hmod := Nat.div_add_mod q 2
          omega
        simp [hhZDiagSize]
        omega⟩⟩
  else
    let q := i - j
    let m := q / 2
    ⟨(⟨m, by
        have hqodd : q % 2 = 1 := by omega
        have hq : q = 2 * (q / 2) + 1 := by
          have hmod := Nat.div_add_mod q 2
          omega
        omega⟩, true),
      ⟨j, by
        have hqodd : q % 2 = 1 := by omega
        have hq : q = 2 * (q / 2) + 1 := by
          have hmod := Nat.div_add_mod q 2
          omega
        simp [hhZDiagSize]
        omega⟩⟩



/-- Source contract for `QecReproduction.hhZCell_ofActual` with the stated hypotheses. -/
theorem hhZCell_ofActual (r : Nat) (c : HHOddCell r) :
    hhZCell r (hhZCellOfActual r c).1 (hhZCellOfActual r c).2 = c := by
  rcases c with ⟨⟨i, j⟩, hodd⟩
  have hodd' : (i.val + j.val) % 2 = 1 := by simpa using hodd
  apply Subtype.ext
  dsimp only [hhZCell, hhZCellOfActual, hhZCellRaw]
  by_cases h : i.val < j.val
  · rw [dite_eq_left h]
    have hqodd : (j.val - i.val) % 2 = 1 := by omega
    have hq : j.val - i.val = 2 * ((j.val - i.val) / 2) + 1 := by
      have hmod := Nat.div_add_mod (j.val - i.val) 2
      omega
    simp only [Bool.false_eq_true, ite_false, hhZDiagSize]
    apply Prod.ext
    · apply Fin.ext
      simp
      try omega
    · apply Fin.ext
      simp
      try omega
  · rw [dite_eq_right h]
    have hqodd : (i.val - j.val) % 2 = 1 := by omega
    have hq : i.val - j.val = 2 * ((i.val - j.val) / 2) + 1 := by
      have hmod := Nat.div_add_mod (i.val - j.val) 2
      omega
    simp only [ite_true, hhZDiagSize]
    apply Prod.ext
    · apply Fin.ext
      simp
      try omega
    · apply Fin.ext
      simp


/-- Source contract for `QecReproduction.hhZCell_surjective` with the stated hypotheses. -/
theorem hhZCell_surjective (r : Nat) :
    Function.Surjective (fun x : HHRow r => hhZCell r x.1 x.2) := by
  intro c
  exact ⟨hhZCellOfActual r c, hhZCell_ofActual r c⟩

/-- Full bridge 1: the diagonal/local index is equivalent to all odd cells. -/
noncomputable def hhZCellEquivFull (r : Nat) : HHRow r ≃ HHOddCell r :=
  Equiv.ofBijective (fun x : HHRow r => hhZCell r x.1 x.2)
    ⟨hhZCell_injective r, hhZCell_surjective r⟩

/-- Source contract for `QecReproduction.hhZCellOfActual_hhZCell` with the stated hypotheses. -/
theorem hhZCellOfActual_hhZCell (r : Nat) (x : HHRow r) :
    hhZCellOfActual r (hhZCell r x.1 x.2) = x := by
  apply hhZCell_injective r
  exact hhZCell_ofActual r (hhZCell r x.1 x.2)

/-- Source contract for `QecReproduction.hhZCellEquivFull_apply` with the stated hypotheses. -/
@[simp]
theorem hhZCellEquivFull_apply (r : Nat) (x : HHRow r) :
    hhZCellEquivFull r x = hhZCell r x.1 x.2 := rfl

/-- Source contract for `QecReproduction.hhZCellEquivFull_symm_apply` with the stated hypotheses. -/
@[simp]
theorem hhZCellEquivFull_symm_apply (r : Nat) (c : HHOddCell r) :
    (hhZCellEquivFull r).symm c = hhZCellOfActual r c := by
  apply (hhZCellEquivFull r).injective
  rw [Equiv.apply_symm_apply]
  exact (hhZCell_ofActual r c).symm


end QecReproduction
