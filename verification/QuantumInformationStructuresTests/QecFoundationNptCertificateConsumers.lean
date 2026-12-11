module

import QuantumInformationStructures.Foundations.QecReproduction.PivotRank
import Qatlib.Papers.ErikssonNPT26.ScalarKernel

/-!
# Public consumers of the QEC foundation and NPT certificate modules

These examples use ordinary imports to check theorem applications and
definition reduction.
-/

open scoped BigOperators

example {R m n : Type*} [Field R] [Fintype m] [Fintype n]
    (M : Matrix m n R) (p : m → n)
    (hrow : ∀ i, M i (p i) = 1)
    (hcol : ∀ i j, i ≠ j → M i (p j) = 0) :
    M.rank = Fintype.card m :=
  QecReproduction.rank_eq_card_of_private_pivots M p hrow hcol

example :
    23 * 64 - 3 * 8 = 1448 ∧ 0 < 23 - 3 ∧ 0 < 23 + 3 ∧ (23 : Int) - 3 * 8 = -1 :=
  Qatlib.Papers.ErikssonNPT26.lemma1_werner_trace_and_spectrum
