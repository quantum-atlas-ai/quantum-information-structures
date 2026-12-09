module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic

/-!
# Pivot-column rank lemma

A reusable finite linear-algebra lemma: if every row `i` of a matrix has a
column `p i` with entry `1`, and every other row vanishes in that column, then
the rows are linearly independent.  This file is independent of the Frozen
coding API.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace QecReproduction

open Matrix

variable {R m n : Type*} [Field R] [Fintype m] [Fintype n]

/-- A matrix with a private pivot column in every row has full row rank. -/
theorem rank_eq_card_of_private_pivots (M : Matrix m n R) (p : m → n)
    (hrow : ∀ i, M i (p i) = 1)
    (hcol : ∀ i j, i ≠ j → M i (p j) = 0) :
    M.rank = Fintype.card m := by
  have hli : LinearIndependent R M.row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h := congr_fun hc (p i)
    rw [Finset.sum_apply] at h
    rw [Finset.sum_eq_single i] at h
    · simpa [hrow i] using h
    · intro j _ hji
      simp [Matrix.row, hcol j i hji]
    · intro hi
      simp at hi
  rw [Matrix.rank_eq_finrank_span_row]
  rw [finrank_span_eq_card hli]

end QecReproduction
