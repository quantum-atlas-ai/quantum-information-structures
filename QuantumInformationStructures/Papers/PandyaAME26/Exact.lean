module

public import QuantumInformationStructures.Papers.PandyaAME26.Data
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases

/-!

# Exact contractions over ℤ[√2]

Under the real embedding, Hilbert-space conjugation fixes every amplitude
numerator. Thus the contraction here multiplies the numerators directly.
-/

@[expose] public section

open scoped BigOperators

namespace QuantumInformationStructures.AmeFourSixLevels

/-- Gram entry of two rows with the named pair retained, before normalization. -/
def exactGram (p : Retained) (x y : Pair) : Zsqrtd 2 :=
  ∑ z : Pair, numerator (assemble p x z) * numerator (assemble p y z)

/-- The expected Gram entry for numerators in units of `1/√72`. -/
def exactDelta (x y : Pair) : Zsqrtd 2 :=
  if x = y then 2 else 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
/-- All 7,776 entries of the six two-party Gram matrices, checked in the kernel. -/
theorem exactGram_eq (p : Retained) (x y : Pair) :
    exactGram p x y = exactDelta x y := by
  obtain ⟨i, j⟩ := x
  suffices ∀ j : Level, ∀ y : Pair, exactGram p (i, j) y = exactDelta (i, j) y
    from this j y
  -- Each decision checks a cut and one value of the first retained index.
  cases p <;> fin_cases i <;> decide +kernel

end QuantumInformationStructures.AmeFourSixLevels
