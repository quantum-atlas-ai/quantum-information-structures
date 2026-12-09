module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic
public import Qatlib.Concepts.CodingDecoding.CssRecovery.CodingDecoding
public import QuantumInformationStructures.QecReproduction.HeavyHexGeneralZRank
public import QuantumInformationStructures.QecReproduction.HeavyHexGeneralSupports

/-!
# Bridge from the parameterized Z-gauge rows to concrete supports

Incremental bridge file: every lemma in this file is compiled before the next
one is added.  It currently contains the odd-support conversion, the
parameterized row-support definition, the negative-diagonal last-position
coordinate lemma, the top-boundary `Finset` equality, a general-r arbitrary-local-position
positive-diagonal internal-surface row (`hhOddSupport_surface_row`), the
negative-diagonal internal-surface rows
(`hhZNegI`/`hhZNegJ`/`hhOddSupport_surface_row_neg`), the top-boundary row,
and the bottom-boundary row (`hhOddSupport_bottom`/`hhZBoundaryBottom_rowSupport`).
The actual-support row function, full-family support equality, and the
actual incidence-matrix rank transfer (bridge 3) are included: the actual
support-row rank is `2*r*(r+1) = (d^2-1)/2`.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace QecReproduction

/-- Odd-parity part of a concrete data-cell support, as a Finset of bridge-1
odd cells.  This is the subtype-filter form: an odd cell belongs iff its
underlying data cell belongs to the concrete support. -/
def hhOddSupport (r : Nat)
    (s : Finset (Fin (2 * r + 1) × Fin (2 * r + 1))) :
    Finset (HHOddCell r) :=
  Finset.univ.filter (fun c : HHOddCell r => (c.val : Fin (2 * r + 1) × Fin (2 * r + 1)) ∈ s)

/-- Selected odd cells of one parameterized path-block row. -/
def hhZRowSupport (r : Nat) (row : HHRow r) : Finset (HHOddCell r) :=
  if h : row.2.val + 1 = hhZDiagSize r row.1 then
    {hhZCell r row.1 row.2}
  else
    {hhZCell r row.1 row.2,
     hhZCell r row.1 ⟨row.2.val + 1, by omega⟩}

/-- Last local position on a negative (top-root) diagonal. -/
def hhZNegLast (r : Nat) (m : Fin r) : Fin (hhZDiagSize r (m, false)) :=
  ⟨hhZDiagSize r (m, false) - 1, by
    simp [hhZDiagSize]⟩

/-- Source contract for `QecReproduction.hhZCell_neg_last` with the stated hypotheses. -/
lemma hhZCell_neg_last (r : Nat) (m : Fin r) :
    hhZCellRaw r (m, false) (hhZNegLast r m) =
      ((⟨0, by omega⟩ : Fin (2 * r + 1)),
       (⟨2 * m.val + 1, by omega⟩ : Fin (2 * r + 1))) := by
  unfold hhZCellRaw hhZNegLast
  simp only [Bool.false_eq_true, ite_false]
  apply Prod.ext
  · apply Fin.ext
    simp
  · apply Fin.ext
    simp [hhZDiagSize]
    omega

/-- Source contract for `QecReproduction.hhZCellRaw_pos_apply` with the stated hypotheses. -/
lemma hhZCellRaw_pos_apply (r : Nat) (m : Fin r)
    (p : Fin (hhZDiagSize r (m, true))) :
    hhZCellRaw r (m, true) p =
      ((⟨2 * m.val + 1 + p.val, by
          have hp : p.val < 2 * (r - m.val) := by
            exact p.isLt
          omega⟩ : Fin (2 * r + 1)),
       (⟨p.val, by
          have hp : p.val < 2 * (r - m.val) := by
            exact p.isLt
          omega⟩ : Fin (2 * r + 1))) := by
  simp [hhZCellRaw]

/-- Source contract for `QecReproduction.hhZCell_pos_zero` with the stated hypotheses. -/
lemma hhZCell_pos_zero (r : Nat) (hr : 0 < r) :
    hhZCell r (⟨0, hr⟩, true) ⟨0, by
        simp [hhZDiagSize]
        omega⟩ =
      ⟨((⟨1, by omega⟩ : Fin (2 * r + 1)),
        (⟨0, by omega⟩ : Fin (2 * r + 1))), by
          simp⟩ := by
  apply Subtype.ext
  rw [hhZCell]
  simp [hhZCellRaw_pos_apply]

/-- Source contract for `QecReproduction.hhZCell_pos_one` with the stated hypotheses. -/
lemma hhZCell_pos_one (r : Nat) (hr : 0 < r) :
    hhZCell r (⟨0, hr⟩, true) ⟨1, by
        simp [hhZDiagSize]
        omega⟩ =
      ⟨((⟨2, by omega⟩ : Fin (2 * r + 1)),
        (⟨1, by omega⟩ : Fin (2 * r + 1))), by
          simp⟩ := by
  apply Subtype.ext
  rw [hhZCell]
  simp [hhZCellRaw_pos_apply]


/-- Source contract for `QecReproduction.hhOddSupport_top` with the stated hypotheses. -/
lemma hhOddSupport_top (r : Nat) (m : Fin r) :
    hhOddSupport r (hhZBoundaryTopSupport (2 * r + 1) m.val
      (by omega) (by omega)) =
      {hhZCell r (m, false) (hhZNegLast r m)} := by
  ext c
  simp only [hhOddSupport, hhZBoundaryTopSupport, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_singleton, Finset.mem_insert]
  constructor
  · rintro (hc | hc)
    · have hp := c.property
      rw [hc] at hp
      norm_num at hp
    · apply Subtype.ext
      rw [hc]
      simpa [hhZCell] using (hhZCell_neg_last r m).symm
  · intro hc
    rw [hc]
    right
    simpa [hhZCell] using (hhZCell_neg_last r m)

/-- Source contract for `QecReproduction.hhZBoundaryTop_rowSupport` with the stated hypotheses. -/
lemma hhZBoundaryTop_rowSupport (r : Nat) (m : Fin r) :
    hhZRowSupport r ⟨(m, false), hhZNegLast r m⟩ =
      hhOddSupport r (hhZBoundaryTopSupport (2 * r + 1) m.val
        (by omega) (by omega)) := by
  dsimp only [hhZRowSupport]
  have hlast : (hhZNegLast r m).val + 1 = hhZDiagSize r (m, false) := by
    simp [hhZNegLast, hhZDiagSize]
    omega
  rw [dite_eq_left (by simpa using hlast)]
  exact (hhOddSupport_top r m).symm


/-- Source contract for `QecReproduction.hhTwoLtOdd` with the stated hypotheses. -/
lemma hhTwoLtOdd (r : Nat) (hr : 0 < r) : 2 < 2 * r + 1 := by
  omega

/-- Source contract for `QecReproduction.hhOneLtOdd` with the stated hypotheses. -/
lemma hhOneLtOdd (r : Nat) (hr : 0 < r) : 1 < 2 * r + 1 := by
  omega

/-- Source contract for `QecReproduction.hhOddSupport_surface_row0` with the stated hypotheses. -/
lemma hhOddSupport_surface_row0 (r : Nat) (hr : 0 < r) :
    hhOddSupport r
      (hhSurfaceSupport (2 * r + 1)
        (⟨1, by omega⟩ : Fin (2 * r + 1))
        (⟨0, by omega⟩ : Fin (2 * r + 1))
        (by exact hhTwoLtOdd r hr) (by exact hhOneLtOdd r hr)) =
      hhZRowSupport r
        ⟨(⟨0, hr⟩, true),
          ⟨0, by
            simpa [hhZDiagSize] using Nat.mul_pos (by norm_num : 0 < 2) hr⟩⟩ := by
  let p0 : Fin (hhZDiagSize r (⟨0, hr⟩, true)) :=
    ⟨0, by simpa [hhZDiagSize] using Nat.mul_pos (by norm_num : 0 < 2) hr⟩
  change hhOddSupport r
      (hhSurfaceSupport (2 * r + 1)
        (⟨1, by omega⟩ : Fin (2 * r + 1))
        (⟨0, by omega⟩ : Fin (2 * r + 1))
        (by exact hhTwoLtOdd r hr) (by exact hhOneLtOdd r hr)) =
      hhZRowSupport r ⟨(⟨0, hr⟩, true), p0⟩
  rw [hhZRowSupport]
  have hnot : p0.val + 1 ≠ hhZDiagSize r (⟨0, hr⟩, true) := by
    simp [p0, hhZDiagSize]
    omega
  change hhOddSupport r _ =
    (if h : p0.val + 1 = hhZDiagSize r (⟨0, hr⟩, true) then
      {hhZCell r (⟨0, hr⟩, true) p0}
    else
      {hhZCell r (⟨0, hr⟩, true) p0,
       hhZCell r (⟨0, hr⟩, true) ⟨p0.val + 1, by omega⟩})
  rw [dite_eq_right hnot]
  ext c
  simp only [hhOddSupport, hhSurfaceSupport, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  have hp0 : hhZCell r (⟨0, hr⟩, true) p0 =
      ⟨((⟨1, by omega⟩ : Fin (2 * r + 1)),
        (⟨0, by omega⟩ : Fin (2 * r + 1))), by simp⟩ := by
    simpa [p0] using hhZCell_pos_zero r hr
  have hp1 : hhZCell r (⟨0, hr⟩, true) ⟨p0.val + 1, by omega⟩ =
      ⟨((⟨2, by omega⟩ : Fin (2 * r + 1)),
        (⟨1, by omega⟩ : Fin (2 * r + 1))), by simp⟩ := by
    simpa [p0] using hhZCell_pos_one r hr
  rw [hp0, hp1]
  constructor
  · rintro (h | h | h | h)
    · exact Or.inl (Subtype.ext h)
    · have hp := c.property
      rw [h] at hp
      simp [hhNext] at hp
    · have hp := c.property
      rw [h] at hp
      simp [hhNext] at hp
    · exact Or.inr (Subtype.ext h)
  · rintro (h | h)
    · left
      exact congrArg Subtype.val h
    · right; right; right
      exact congrArg Subtype.val h


def hhZPosI (r : Nat) (m : Fin r) (p : Fin (hhZDiagSize r (m, true))) :
    Fin (2 * r + 1) :=
  ⟨2 * m.val + 1 + p.val, by
    have hp : p.val < 2 * (r - m.val) := p.isLt
    omega⟩

def hhZPosJ (r : Nat) (m : Fin r) (p : Fin (hhZDiagSize r (m, true))) :
    Fin (2 * r + 1) :=
  ⟨p.val, by
    have hp : p.val < 2 * (r - m.val) := p.isLt
    omega⟩


/-- Source contract for `QecReproduction.hhOddSupport_surface` with the stated hypotheses. -/
lemma hhOddSupport_surface (r : Nat) (i j : Fin (2 * r + 1))
    (hi : i.val + 1 < 2 * r + 1) (hj : j.val + 1 < 2 * r + 1)
    (hpar : (i.val + j.val) % 2 = 1) :
    hhOddSupport r (hhSurfaceSupport (2 * r + 1) i j hi hj) =
      {⟨(i, j), hpar⟩,
       ⟨(hhNext i hi, hhNext j hj), by
          simp [hhNext]
          omega⟩} := by
  ext c
  simp only [hhOddSupport, hhSurfaceSupport, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (h | h | h | h)
    · exact Or.inl (Subtype.ext h)
    · have hp := c.property
      rw [h] at hp
      simp [hhNext] at hp
      omega
    · have hp := c.property
      rw [h] at hp
      simp [hhNext] at hp
      omega
    · exact Or.inr (Subtype.ext h)
  · rintro (h | h)
    · left
      exact congrArg Subtype.val h
    · right; right; right
      exact congrArg Subtype.val h


/-- Source contract for `QecReproduction.hhOddSupport_surface_row` with the stated hypotheses. -/
lemma hhOddSupport_surface_row (r : Nat) (m : Fin r)
    (p : Fin (hhZDiagSize r (m, true)))
    (hp : p.val + 1 < hhZDiagSize r (m, true)) :
    hhOddSupport r
      (hhSurfaceSupport (2 * r + 1) (hhZPosI r m p) (hhZPosJ r m p)
        (by
          have hp' : p.val + 1 < 2 * (r - m.val) := by
            simpa [hhZDiagSize] using hp
          simp [hhZPosI]
          omega)
        (by
          have hp' : p.val + 1 < 2 * (r - m.val) := by
            simpa [hhZDiagSize] using hp
          simp [hhZPosJ]
          omega)) =
      hhZRowSupport r ⟨(m, true), p⟩ := by
  let i := hhZPosI r m p
  let j := hhZPosJ r m p
  have hpar : (i.val + j.val) % 2 = 1 := by
    simp [i, j, hhZPosI, hhZPosJ]
    omega
  have hp' : p.val + 1 < 2 * (r - m.val) := by
    simpa [hhZDiagSize] using hp
  have hsurf := hhOddSupport_surface r i j (by
      simp [i, hhZPosI]
      omega) (by
      simp [j, hhZPosJ]
      omega) hpar
  change hhOddSupport r
      (hhSurfaceSupport (2 * r + 1) i j _ _) = _
  rw [hsurf]
  rw [hhZRowSupport]
  have hnot : p.val + 1 ≠ hhZDiagSize r (m, true) := by
    simp [hhZDiagSize]
    omega
  rw [dite_eq_right hnot]
  have hcell0 : hhZCell r (m, true) p =
      ⟨(i, j), hpar⟩ := by
    apply Subtype.ext
    rw [hhZCell]
    simp [hhZCellRaw_pos_apply, i, j, hhZPosI, hhZPosJ]
  have hcell1 : hhZCell r (m, true) ⟨p.val + 1, by
      simpa [hhZDiagSize] using hp⟩ =
      ⟨(hhNext i (by
          simp [i, hhZPosI]
          omega), hhNext j (by
          simp [j, hhZPosJ]
          omega)), by
        simp [hhNext]
        omega⟩ := by
    apply Subtype.ext
    rw [hhZCell]
    simp [hhZCellRaw_pos_apply, i, j, hhZPosI, hhZPosJ, hhNext]
    ring
  rw [hcell0, hcell1]


def hhZPosLast (r : Nat) (m : Fin r) :
    Fin (hhZDiagSize r (m, true)) :=
  ⟨hhZDiagSize r (m, true) - 1, by
    simp [hhZDiagSize]⟩

/-- Source contract for `QecReproduction.hhZCell_pos_last` with the stated hypotheses. -/
lemma hhZCell_pos_last (r : Nat) (m : Fin r) :
    hhZCellRaw r (m, true) (hhZPosLast r m) =
      ((⟨2 * r, by omega⟩ : Fin (2 * r + 1)),
       (⟨2 * (r - m.val) - 1, by
          have hm : m.val < r := m.isLt
          omega⟩ : Fin (2 * r + 1))) := by
  rw [hhZCellRaw_pos_apply]
  simp [hhZPosLast, hhZDiagSize]
  omega

def hhZBotIdx (r : Nat) (m : Fin r) : Fin r :=
  ⟨r - m.val - 1, by omega⟩

/-- Source contract for `QecReproduction.hhZCell_bot_last` with the stated hypotheses. -/
lemma hhZCell_bot_last (r : Nat) (m : Fin r) :
    hhZCellRaw r (hhZBotIdx r m, true) (hhZPosLast r (hhZBotIdx r m)) =
      ((⟨2 * r, by omega⟩ : Fin (2 * r + 1)),
       (⟨2 * m.val + 1, by omega⟩ : Fin (2 * r + 1))) := by
  rw [hhZCell_pos_last]
  apply Prod.ext <;> apply Fin.ext
  · simp
  · simp [hhZBotIdx]
    omega


/-- Source contract for `QecReproduction.hhOddSupport_bottom` with the stated hypotheses. -/
lemma hhOddSupport_bottom (r : Nat) (m : Fin r) :
    hhOddSupport r (hhZBoundaryBottomSupport (2 * r + 1) m.val
      (by omega) (by omega)) =
      {⟨((⟨2 * r, by omega⟩ : Fin (2 * r + 1)),
         (⟨2 * m.val + 1, by omega⟩ : Fin (2 * r + 1))), by
           simp⟩} := by
  ext c
  simp only [hhOddSupport, hhZBoundaryBottomSupport, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (h | h)
    · apply Subtype.ext
      simpa using h
    · have hp := c.property
      rw [h] at hp
      norm_num at hp
  · intro h
    rw [h]
    left
    rfl


/-- Source contract for `QecReproduction.hhZBoundaryBottom_rowSupport` with the stated hypotheses. -/
lemma hhZBoundaryBottom_rowSupport (r : Nat) (m : Fin r) :
    hhZRowSupport r
      ⟨(hhZBotIdx r m, true), hhZPosLast r (hhZBotIdx r m)⟩ =
      hhOddSupport r (hhZBoundaryBottomSupport (2 * r + 1) m.val
        (by omega) (by omega)) := by
  dsimp only [hhZRowSupport]
  have hlast : (hhZPosLast r (hhZBotIdx r m)).val + 1 =
      hhZDiagSize r (hhZBotIdx r m, true) := by
    simp [hhZPosLast, hhZDiagSize]
    omega
  rw [dite_eq_left hlast]
  have hcell : hhZCell r (hhZBotIdx r m, true)
      (hhZPosLast r (hhZBotIdx r m)) =
      ⟨((⟨2 * r, by omega⟩ : Fin (2 * r + 1)),
        (⟨2 * m.val + 1, by omega⟩ : Fin (2 * r + 1))), by
          simp⟩ := by
    apply Subtype.ext
    simpa [hhZCell] using hhZCell_bot_last r m
  rw [hcell]
  exact (hhOddSupport_bottom r m).symm


def hhZNegI (r : Nat) (m : Fin r) (p : Fin (hhZDiagSize r (m, false))) :
    Fin (2 * r + 1) :=
  ⟨hhZDiagSize r (m, false) - 1 - p.val, by
    have hp : p.val < 2 * (r - m.val) := p.isLt
    simp [hhZDiagSize]
    omega⟩

def hhZNegJ (r : Nat) (m : Fin r) (p : Fin (hhZDiagSize r (m, false))) :
    Fin (2 * r + 1) :=
  ⟨2 * r - p.val, by
    have hp : p.val < 2 * (r - m.val) := p.isLt
    omega⟩

/-- Source contract for `QecReproduction.hhZCellRaw_neg_apply` with the stated hypotheses. -/
lemma hhZCellRaw_neg_apply (r : Nat) (m : Fin r)
    (p : Fin (hhZDiagSize r (m, false))) :
    hhZCellRaw r (m, false) p =
      (hhZNegI r m p, hhZNegJ r m p) := by
  simp [hhZCellRaw, hhZNegI, hhZNegJ]

/-- Source contract for `QecReproduction.hhOddSupport_surface_row_neg` with the stated hypotheses. -/
lemma hhOddSupport_surface_row_neg (r : Nat) (m : Fin r)
    (p : Fin (hhZDiagSize r (m, false)))
    (hp0 : 0 < p.val)
    (hp : p.val < hhZDiagSize r (m, false)) :
    hhOddSupport r
      (hhSurfaceSupport (2 * r + 1) (hhZNegI r m p) (hhZNegJ r m p)
        (by
          have hp' : p.val < 2 * (r - m.val) := by
            simpa only [hhZDiagSize] using hp
          simp [hhZNegI, hhZDiagSize]
          omega)
        (by
          simp [hhZNegJ]
          exact ⟨Nat.lt_of_le_of_lt (Nat.zero_le m.val) m.isLt, hp0⟩)) =
      hhZRowSupport r ⟨(m, false), ⟨p.val - 1, by omega⟩⟩ := by
  let i := hhZNegI r m p
  let j := hhZNegJ r m p
  have hpar : (i.val + j.val) % 2 = 1 := by
    have hodd := hhZCellRaw_odd r (m, false) p
    simpa only [i, j, hhZCellRaw_neg_apply] using hodd
  have hp' : p.val < 2 * (r - m.val) := by
    simpa only [hhZDiagSize] using hp
  have hsurf := hhOddSupport_surface r i j (by
      simp [i, hhZNegI, hhZDiagSize]
      omega) (by
      simp [j, hhZNegJ]
      omega) hpar
  change hhOddSupport r
      (hhSurfaceSupport (2 * r + 1) i j _ _) = _
  rw [hsurf]
  rw [hhZRowSupport]
  have hnot : p.val - 1 + 1 ≠ hhZDiagSize r (m, false) := by omega
  rw [dite_eq_right hnot]
  have hcell0 : hhZCell r (m, false) ⟨p.val - 1, by omega⟩ =
      ⟨(hhNext i (by
          simp [i, hhZNegI, hhZDiagSize]
          omega), hhNext j (by
          simp [j, hhZNegJ]
          omega)), by
        simp [hhNext]
        omega⟩ := by
    apply Subtype.ext
    change hhZCellRaw r (m, false) ⟨p.val - 1, by omega⟩ = _
    rw [hhZCellRaw_neg_apply]
    simp [i, j, hhZNegI, hhZNegJ, hhNext]
    constructor <;> omega
  have hcell1 : hhZCell r (m, false) ⟨p.val - 1 + 1, by omega⟩ =
      ⟨(i, j), hpar⟩ := by
    apply Subtype.ext
    change hhZCellRaw r (m, false) ⟨p.val - 1 + 1, by omega⟩ = _
    rw [hhZCellRaw_neg_apply]
    simp [i, j, hhZNegI, hhZNegJ]
    constructor <;> omega
  rw [hcell0, hcell1]
  exact Finset.pair_comm _ _


/-- Actual heavy-hex data-cell support selected by a parameterized row.  The
last local position on a positive (negative) diagonal is the bottom (top)
boundary gauge; every other row is the surface plaquette whose odd diagonal
edge is that row. -/
def hhZActualSupport (r : Nat) (row : HHRow r) :
    Finset (HeavyHexGeneralData (2 * r + 1)) :=
  match row with
  | ⟨(m, true), p⟩ =>
      if _h : p.val + 1 = hhZDiagSize r (m, true) then
        hhZBoundaryBottomSupport (2 * r + 1) (hhZBotIdx r m).val
          (by omega) (by omega)
      else
        hhSurfaceSupport (2 * r + 1) (hhZPosI r m p) (hhZPosJ r m p)
          (by
            have hp : p.val + 1 < 2 * (r - m.val) := by
              have hp' := p.isLt
              have hne := _h
              simp [hhZDiagSize] at hp' hne ⊢
              omega
            simp [hhZPosI]
            omega)
          (by
            have hp : p.val + 1 < 2 * (r - m.val) := by
              have hp' := p.isLt
              have hne := _h
              simp [hhZDiagSize] at hp' hne ⊢
              omega
            simp [hhZPosJ]
            omega)
  | ⟨(m, false), p⟩ =>
      if _h : p.val + 1 = hhZDiagSize r (m, false) then
        hhZBoundaryTopSupport (2 * r + 1) m.val
          (by omega) (by omega)
      else
        let pn : Fin (hhZDiagSize r (m, false)) := ⟨p.val + 1, by omega⟩
        hhSurfaceSupport (2 * r + 1) (hhZNegI r m pn) (hhZNegJ r m pn)
          (by
            have hp : pn.val < 2 * (r - m.val) := by
              simpa only [hhZDiagSize] using pn.isLt
            simp [hhZNegI, hhZDiagSize]
            omega)
          (by
            simp [hhZNegJ]
            exact ⟨Nat.lt_of_le_of_lt (Nat.zero_le m.val) m.isLt,
              by simp [pn]⟩)


/-- Source contract for `QecReproduction.hhZBotIdx_involutive` with the stated hypotheses. -/
lemma hhZBotIdx_involutive (r : Nat) (m : Fin r) :
    hhZBotIdx r (hhZBotIdx r m) = m := by
  apply Fin.ext
  simp [hhZBotIdx]
  omega

/-- Source contract for `QecReproduction.hhZRowSupport_eq_actual` with the stated hypotheses. -/
lemma hhZRowSupport_eq_actual (r : Nat) (row : HHRow r) :
    hhZRowSupport r row =
      hhOddSupport r (hhZActualSupport r row) := by
  rcases row with ⟨⟨m, b⟩, p⟩
  cases b
  · -- negative diagonal: top boundary is the last row, otherwise the
    -- surface plaquette at local position p+1.
    dsimp only [hhZActualSupport]
    by_cases hlast : p.val + 1 = hhZDiagSize r (m, false)
    · rw [dite_eq_left hlast]
      have hp_eq : p = hhZNegLast r m := by
        apply Fin.ext
        simp [hhZNegLast, hhZDiagSize] at hlast ⊢
        omega
      rw [hp_eq]
      exact hhZBoundaryTop_rowSupport r m
    · rw [dite_eq_right hlast]
      have hp : p.val + 1 < hhZDiagSize r (m, false) := by omega
      let pn : Fin (hhZDiagSize r (m, false)) := ⟨p.val + 1, hp⟩
      have hrow : hhZRowSupport r ⟨(m, false), p⟩ =
          hhZRowSupport r ⟨(m, false), ⟨pn.val - 1, by omega⟩⟩ := by
        congr 1
      rw [hrow]
      exact (hhOddSupport_surface_row_neg r m pn (by simp [pn]) (by
        simpa only [hhZDiagSize] using hp)).symm
  · -- positive diagonal: bottom boundary is the last row, otherwise the
    -- surface plaquette at the local position itself.
    dsimp only [hhZActualSupport]
    by_cases hlast : p.val + 1 = hhZDiagSize r (m, true)
    · rw [dite_eq_left hlast]
      have hp_eq : p = hhZPosLast r m := by
        apply Fin.ext
        simp [hhZPosLast, hhZDiagSize] at hlast ⊢
        omega
      rw [hp_eq]
      have hleft :
          hhZRowSupport r
            ⟨(hhZBotIdx r (hhZBotIdx r m), true),
              hhZPosLast r (hhZBotIdx r (hhZBotIdx r m))⟩ =
          hhZRowSupport r ⟨(m, true), hhZPosLast r m⟩ := by
        rw [hhZBotIdx_involutive]
      rw [← hleft]
      exact hhZBoundaryBottom_rowSupport r (hhZBotIdx r m)
    · rw [dite_eq_right hlast]
      have hp : p.val + 1 < hhZDiagSize r (m, true) := by omega
      exact (hhOddSupport_surface_row r m p hp).symm


/-- Source contract for `QecReproduction.hhZCell_ne_of_diag_ne` with the stated hypotheses. -/
lemma hhZCell_ne_of_diag_ne (r : Nat) (k k' : HHDiag r)
    (p : Fin (hhZDiagSize r k)) (q : Fin (hhZDiagSize r k'))
    (h : k' ≠ k) :
    hhZCell r k' q ≠ hhZCell r k p := by
  intro heq
  have heq' : (fun x : HHRow r => hhZCell r x.1 x.2) ⟨k', q⟩ =
      (fun x : HHRow r => hhZCell r x.1 x.2) ⟨k, p⟩ := heq
  have hrow := hhZCell_injective r heq'
  have hk : k' = k := by
    simpa using congrArg Sigma.fst hrow
  exact h hk

/-- Source contract for `QecReproduction.hhZCell_eq_of_same_diag` with the stated hypotheses. -/
lemma hhZCell_eq_of_same_diag (r : Nat) (k : HHDiag r)
    (p q : Fin (hhZDiagSize r k))
    (h : hhZCell r k q = hhZCell r k p) : q = p := by
  have h' : (fun x : HHRow r => hhZCell r x.1 x.2) ⟨k, q⟩ =
      (fun x : HHRow r => hhZCell r x.1 x.2) ⟨k, p⟩ := h
  have hrow := hhZCell_injective r h'
  cases hrow
  rfl

noncomputable def hhZParamOddFamily (r : Nat) :
    Finset (Finset (HHOddCell r)) :=
  Finset.univ.image (hhZRowSupport r)

noncomputable def hhZActualOddFamily (r : Nat) :
    Finset (Finset (HHOddCell r)) :=
  Finset.univ.image (fun row => hhOddSupport r (hhZActualSupport r row))

/-- Source contract for `QecReproduction.hhZActualOddFamily_eq` with the stated hypotheses. -/
lemma hhZActualOddFamily_eq (r : Nat) :
    hhZActualOddFamily r = hhZParamOddFamily r := by
  ext s
  simp only [hhZActualOddFamily, hhZParamOddFamily, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨row, hs⟩
    exact ⟨row, by rw [hhZRowSupport_eq_actual, hs]⟩
  · rintro ⟨row, hs⟩
    exact ⟨row, by rwa [← hhZRowSupport_eq_actual]⟩


/-- Source contract for `QecReproduction.hhZCell_eq_same_diag_iff` with the stated hypotheses. -/
lemma hhZCell_eq_same_diag_iff (r : Nat) (k : HHDiag r)
    (p q : Fin (hhZDiagSize r k)) :
    hhZCell r k q = hhZCell r k p ↔ q = p := by
  constructor
  · exact hhZCell_eq_of_same_diag r k p q
  · intro h
    rw [h]

/-- Source contract for `QecReproduction.hhZGaugeMatrix_indicator` with the stated hypotheses. -/
lemma hhZGaugeMatrix_indicator (r : Nat) (row x : HHRow r) :
    hhZGaugeMatrix (R := ZMod 2) r row x =
      if hhZCell r x.1 x.2 ∈ hhZRowSupport r row then 1 else 0 := by
  rcases row with ⟨k, p⟩
  rcases x with ⟨k', q⟩
  by_cases hk : k = k'
  · subst hk
    by_cases hp : p.val + 1 = hhZDiagSize r k
    · simp [hhZRowSupport, hp, hhZGaugeMatrix, hhZPathMatrix,
        hhZCell_eq_same_diag_iff, Fin.ext_iff]
    · simp [hhZRowSupport, hp, hhZGaugeMatrix, hhZPathMatrix,
        hhZCell_eq_same_diag_iff, Fin.ext_iff]
  · have hne_all : ∀ p' : Fin (hhZDiagSize r k),
        hhZCell r k' q ≠ hhZCell r k p' :=
      fun p' => hhZCell_ne_of_diag_ne r k k' p' q (fun h => hk h.symm)
    have hnotmem : hhZCell r k' q ∉ hhZRowSupport r ⟨k, p⟩ := by
      intro hmem
      by_cases hp : p.val + 1 = hhZDiagSize r k
      · rw [hhZRowSupport, dite_eq_left hp] at hmem
        simp only [Finset.mem_singleton] at hmem
        exact hne_all p (by simpa using hmem)
      · rw [hhZRowSupport, dite_eq_right hp] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h
        · exact hne_all p (by simpa using h)
        · exact hne_all ⟨p.val + 1, by omega⟩ (by simpa using h)
    rw [ite_eq_right hnotmem]
    rw [hhZGaugeMatrix, Matrix.blockDiagonal'_apply_ne _ _ _ hk]

/-- The actual selected-cell incidence matrix, with columns pulled back along
the bridge-1 cell bijection. -/
def hhZActualMatrix (r : Nat) : Matrix (HHRow r) (HHRow r) (ZMod 2) :=
  fun row x =>
    if hhZCell r x.1 x.2 ∈ hhOddSupport r (hhZActualSupport r row) then 1 else 0

/-- The same actual support rows with the physical odd-cell columns. -/
def hhZPhysicalMatrix (r : Nat) : Matrix (HHRow r) (HHOddCell r) (ZMod 2) :=
  fun row c =>
    if c ∈ hhOddSupport r (hhZActualSupport r row) then 1 else 0

/-- Source contract for `QecReproduction.hhZPhysicalMatrix_submatrix_equiv` with the stated hypotheses. -/
lemma hhZPhysicalMatrix_submatrix_equiv (r : Nat) :
    (hhZPhysicalMatrix r).submatrix (Equiv.refl (HHRow r)) (hhZCellEquivFull r) =
      hhZActualMatrix r := by
  ext row x
  simp [hhZPhysicalMatrix, hhZActualMatrix, hhZCellEquivFull_apply]

/-- Source contract for `QecReproduction.hhZActualMatrix_eq_gauge` with the stated hypotheses. -/
lemma hhZActualMatrix_eq_gauge (r : Nat) :
    hhZActualMatrix r = hhZGaugeMatrix (R := ZMod 2) r := by
  ext row x
  simp only [hhZActualMatrix]
  have hmem : hhZCell r x.1 x.2 ∈ hhOddSupport r (hhZActualSupport r row) ↔
      hhZCell r x.1 x.2 ∈ hhZRowSupport r row := by
    rw [← hhZRowSupport_eq_actual]
  by_cases h : hhZCell r x.1 x.2 ∈ hhZRowSupport r row
  · have h' : hhZCell r x.1 x.2 ∈
        hhOddSupport r (hhZActualSupport r row) := hmem.mpr h
    rw [ite_eq_left h', hhZGaugeMatrix_indicator, ite_eq_left h]
  · have h' : hhZCell r x.1 x.2 ∉
        hhOddSupport r (hhZActualSupport r row) :=
      fun hh => h (hmem.mp hh)
    rw [ite_eq_right h', hhZGaugeMatrix_indicator, ite_eq_right h]

/-- Source contract for `QecReproduction.hhZActualMatrix_rows_linearIndependent` with the stated hypotheses. -/
lemma hhZActualMatrix_rows_linearIndependent (r : Nat) :
    LinearIndependent (ZMod 2) (hhZActualMatrix r).row := by
  rw [hhZActualMatrix_eq_gauge]
  exact hhZGaugeMatrix_rows_linearIndependent (R := ZMod 2) r

/-- Source contract for `QecReproduction.hhZActualRow_count` with the stated hypotheses. -/
lemma hhZActualRow_count (r : Nat) :
    Fintype.card (HHRow r) = 2 * r * (r + 1) := by
  rw [Fintype.card_sigma]
  simpa using hhZDiagSize_sum r

/-- Source contract for `QecReproduction.hhZActualMatrix_rank` with the stated hypotheses. -/
theorem hhZActualMatrix_rank (r : Nat) :
    (hhZActualMatrix r).rank = 2 * r * (r + 1) := by
  rw [hhZActualMatrix_eq_gauge]
  exact hhZGaugeMatrix_rank (R := ZMod 2) r

/-- Source contract for `QecReproduction.hhZPhysicalMatrix_rank` with the stated hypotheses. -/
theorem hhZPhysicalMatrix_rank (r : Nat) :
    (hhZPhysicalMatrix r).rank = 2 * r * (r + 1) := by
  have h := Matrix.rank_submatrix (hhZPhysicalMatrix r)
    (Equiv.refl (HHRow r)) (hhZCellEquivFull r)
  rw [hhZPhysicalMatrix_submatrix_equiv] at h
  rw [← h]
  exact hhZActualMatrix_rank r

/-- Source contract for `QecReproduction.hhZActualMatrix_rank_odd` with the stated hypotheses. -/
theorem hhZActualMatrix_rank_odd (d r : Nat) (hd : d = 2 * r + 1) :
    (hhZActualMatrix r).rank = (d * d - 1) / 2 := by
  rw [hhZActualMatrix_eq_gauge]
  exact hhZGaugeMatrix_rank_odd d r hd

/-- Source contract for `QecReproduction.hhZPhysicalMatrix_rank_odd` with the stated hypotheses. -/
theorem hhZPhysicalMatrix_rank_odd (d r : Nat) (hd : d = 2 * r + 1) :
    (hhZPhysicalMatrix r).rank = (d * d - 1) / 2 := by
  have h := Matrix.rank_submatrix (hhZPhysicalMatrix r)
    (Equiv.refl (HHRow r)) (hhZCellEquivFull r)
  rw [hhZPhysicalMatrix_submatrix_equiv] at h
  rw [← h]
  exact hhZActualMatrix_rank_odd d r hd


/-- Source contract for `QecReproduction.hhZPhysicalMatrix_rows_linearIndependent` with the stated hypotheses. -/
lemma hhZPhysicalMatrix_rows_linearIndependent (r : Nat) :
    LinearIndependent (ZMod 2) (hhZPhysicalMatrix r).row := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  apply (Fintype.linearIndependent_iff.mp
    (hhZActualMatrix_rows_linearIndependent r)) c
  funext x
  have h := congr_fun hc (hhZCellEquivFull r x)
  simpa [hhZActualMatrix, hhZPhysicalMatrix, hhZCellEquivFull_apply,
    Matrix.submatrix, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h

/-- Source contract for `QecReproduction.hhZActualRows_rank_eq_count` with the stated hypotheses. -/
theorem hhZActualRows_rank_eq_count (r : Nat) :
    (hhZPhysicalMatrix r).rank = Fintype.card (HHRow r) := by
  rw [hhZActualRow_count, hhZPhysicalMatrix_rank]



end QecReproduction
