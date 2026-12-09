module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic

/-!
# Tolerant syndrome extraction toy

This file contains a finite Boolean model of repeated syndrome extraction:
three measurements of each syndrome bit are followed by majority vote.  If at
most one measurement per bit is wrong, the majority returns the true bit.

It is not a fault-tolerant quantum circuit, a decoder, a distance statement, a
threshold theorem, or a model of simultaneous data and measurement errors.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace QecReproduction

namespace TolerantSyndromeExtraction

/-- Majority vote on three Boolean measurement outcomes. -/
def majority3 (b : Fin 3 → Bool) : Bool :=
  (b 0 && b 1) || (b 0 && b 2) || (b 1 && b 2)

/-- A two-bit syndrome repeated three times per bit. -/
def tolerantSyndrome (m1 m2 : Fin 3 → Bool) : Bool × Bool :=
  (majority3 m1, majority3 m2)

/-- With no measurement error, majority vote returns the constant bit. -/
theorem majority3_const (b : Bool) : majority3 (fun _ => b) = b := by
  cases b <;> rfl

/-- Source contract for `QecReproduction.TolerantSyndromeExtraction.other_eq_of_unique_error` with the stated hypotheses. -/
lemma other_eq_of_unique_error (val : Bool) {b : Fin 3 → Bool} {i : Fin 3}
    (huniq : ∀ j, b j ≠ val → j = i) {j : Fin 3} (hji : j ≠ i) :
    b j = val := by
  by_contra h
  exact hji (huniq j h)

/-- If exactly one of the three measurements differs from `trueVal`, majority
vote returns `trueVal`. -/
theorem majority3_tolerates_one_error
    (trueVal : Bool) (b : Fin 3 → Bool)
    (h : ∃! i, b i ≠ trueVal) : majority3 b = trueVal := by
  rcases h with ⟨i, hi, huniq⟩
  have hother : ∀ j, j ≠ i → b j = trueVal :=
    fun j hji => other_eq_of_unique_error trueVal huniq hji
  fin_cases trueVal
  · fin_cases i
    · have h1 := hother 1 (by decide)
      have h2 := hother 2 (by decide)
      have h0 : b 0 = false := Bool.eq_false_iff.mpr hi
      simp [majority3, h0, h1, h2]
    · have h0 := hother 0 (by decide)
      have h2 := hother 2 (by decide)
      have h1 : b 1 = false := Bool.eq_false_iff.mpr hi
      simp [majority3, h0, h1, h2]
    · have h0 := hother 0 (by decide)
      have h1 := hother 1 (by decide)
      have h2 : b 2 = false := Bool.eq_false_iff.mpr hi
      simp [majority3, h0, h1, h2]
  · fin_cases i
    · have h1 := hother 1 (by decide)
      have h2 := hother 2 (by decide)
      have h0 : b 0 = true := by
        simpa [Bool.not_eq_false] using hi
      simp [majority3, h0, h1, h2]
    · have h0 := hother 0 (by decide)
      have h2 := hother 2 (by decide)
      have h1 : b 1 = true := by
        simpa [Bool.not_eq_false] using hi
      simp [majority3, h0, h1, h2]
    · have h0 := hother 0 (by decide)
      have h1 := hother 1 (by decide)
      have h2 : b 2 = true := by
        simpa [Bool.not_eq_false] using hi
      simp [majority3, h0, h1, h2]

/-- Zero or one measurement error among three outcomes. -/
def AtMostOneError (trueVal : Bool) (b : Fin 3 → Bool) : Prop :=
  (∀ i, b i = trueVal) ∨ ∃! i, b i ≠ trueVal

/-- Majority vote also tolerates zero measurement errors. -/
theorem majority3_tolerates_at_most_one_error
    (trueVal : Bool) (b : Fin 3 → Bool) (h : AtMostOneError trueVal b) :
    majority3 b = trueVal := by
  rcases h with h0 | h1
  · have hb : b = fun _ => trueVal := funext h0
    rw [hb, majority3_const]
  · exact majority3_tolerates_one_error trueVal b h1

/-- Componentwise tolerant extraction of a two-bit syndrome. -/
theorem tolerantSyndrome_correct
    (true1 true2 : Bool) (m1 m2 : Fin 3 → Bool)
    (h1 : ∃! i, m1 i ≠ true1) (h2 : ∃! i, m2 i ≠ true2) :
    tolerantSyndrome m1 m2 = (true1, true2) := by
  simp [tolerantSyndrome,
    majority3_tolerates_one_error true1 m1 h1,
    majority3_tolerates_one_error true2 m2 h2]

/-- Componentwise tolerant extraction when each bit has at most one error. -/
theorem tolerantSyndrome_correct_at_most_one
    (true1 true2 : Bool) (m1 m2 : Fin 3 → Bool)
    (h1 : AtMostOneError true1 m1) (h2 : AtMostOneError true2 m2) :
    tolerantSyndrome m1 m2 = (true1, true2) := by
  simp [tolerantSyndrome,
    majority3_tolerates_at_most_one_error true1 m1 h1,
    majority3_tolerates_at_most_one_error true2 m2 h2]

end TolerantSyndromeExtraction

end QecReproduction
