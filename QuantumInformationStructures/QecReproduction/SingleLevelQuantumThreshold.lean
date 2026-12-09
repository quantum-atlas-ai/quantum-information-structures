module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic
public import QuantumInformationStructures.QecReproduction.RepetitionThresholdInequality

/-!
# Single-level threshold improvement for the 3-qubit bit-flip code

This file gives a completely specified, finite, **single-level** quantum
statement.  The code is the 3-qubit bit-flip code with ideal syndrome
extraction and correction of at most one X error.  Under independent X noise,
each qubit is corrupted with probability `p`, so the probability of a
logical failure is exactly

`3 p^2 (1-p) + p^3 = P3(p)`.

For `0 < p < 1/2`, this is strictly less than `p`.

This is **not** a quantum threshold theorem: there is no code family, no
concatenation or exponential suppression with distance, no fault-tolerant
circuit, no measurement or multi-qubit error model, and no decoder-correctness
proof.  It is only a single-layer idealised instance, together with the
separate mathematical recurrence kernel in `ThresholdRecursion.lean`.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace QecReproduction

namespace SingleLevelQuantumThreshold

/-- An X-error pattern: `true` means that the corresponding qubit is flipped. -/
abbrev ErrPattern := Fin 3 → Bool

/-- Number of qubits flipped in a pattern. -/
def errWeight (e : ErrPattern) : Nat :=
  (Finset.univ.filter (fun i : Fin 3 => e i = true)).card

/-- A pattern is a logical failure exactly when at least two X errors occur. -/
def logicalFail (e : ErrPattern) : Prop := 2 ≤ errWeight e

/-- Probability of one independent-X error pattern at physical error rate `p`. -/
def errProb (p : ℝ) (e : ErrPattern) : ℝ :=
  p ^ errWeight e * (1 - p) ^ (3 - errWeight e)

/-- Total failure probability after ideal single-error correction. -/
noncomputable def failProb3 (p : ℝ) : ℝ := by
  classical
  exact ∑ e : ErrPattern, if 2 ≤ errWeight e then errProb p e else 0

/-- Source contract for `QecReproduction.SingleLevelQuantumThreshold.errWeight_le_three` with the stated hypotheses. -/
lemma errWeight_le_three (e : ErrPattern) : errWeight e ≤ 3 := by
  unfold errWeight
  simpa using Finset.card_filter_le
    (s := (Finset.univ : Finset (Fin 3))) (p := fun i => e i = true)

/-- Source contract for `QecReproduction.SingleLevelQuantumThreshold.sum_weight_two` with the stated hypotheses. -/
lemma sum_weight_two (p : ℝ) :
    Finset.sum (Finset.univ.filter (fun e : ErrPattern => errWeight e = 2))
      (fun e => errProb p e) = 3 * (p ^ 2 * (1 - p)) := by
  have hcard : (Finset.univ.filter (fun e : ErrPattern => errWeight e = 2)).card = 3 := by
    decide
  have hconst : ∀ e ∈ Finset.univ.filter (fun e : ErrPattern => errWeight e = 2),
      errProb p e = p ^ 2 * (1 - p) := by
    intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    simp [errProb, he]
  rw [Finset.sum_congr rfl hconst]
  simp [Finset.sum_const, hcard]

/-- Source contract for `QecReproduction.SingleLevelQuantumThreshold.sum_weight_three` with the stated hypotheses. -/
lemma sum_weight_three (p : ℝ) :
    Finset.sum (Finset.univ.filter (fun e : ErrPattern => errWeight e = 3))
      (fun e => errProb p e) = p ^ 3 := by
  have hcard : (Finset.univ.filter (fun e : ErrPattern => errWeight e = 3)).card = 1 := by
    decide
  have hconst : ∀ e ∈ Finset.univ.filter (fun e : ErrPattern => errWeight e = 3),
      errProb p e = p ^ 3 := by
    intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    simp [errProb, he]
  rw [Finset.sum_congr rfl hconst]
  simp [Finset.sum_const, hcard]

/-- The finite logical failure probability is exactly the classical
majority-vote failure probability `P3(p)`. -/
theorem failProb3_eq_P3 (p : ℝ) : failProb3 p = RepetitionThreshold.P3 p := by
  classical
  unfold failProb3 RepetitionThreshold.P3
  rw [← Finset.sum_filter]
  let s : Finset ErrPattern :=
    Finset.univ.filter (fun e => 2 ≤ errWeight e)
  have hmap : ∀ e ∈ s, errWeight e ∈ ({2, 3} : Finset Nat) := by
    intro e he
    simp [s] at he
    have hle := errWeight_le_three e
    interval_cases errWeight e <;> simp
  have hfiber := Finset.sum_fiberwise_of_maps_to (s := s) (t := ({2, 3} : Finset Nat))
    (g := errWeight) (f := errProb p) hmap
  rw [← hfiber]
  rw [show ({2, 3} : Finset Nat) = insert 2 {3} by rfl]
  rw [Finset.sum_insert (by norm_num)]
  rw [Finset.sum_singleton]
  have hs2 : s.filter (fun e => errWeight e = 2) =
      Finset.univ.filter (fun e => errWeight e = 2) := by
    ext e
    simp [s]
    omega
  have hs3 : s.filter (fun e => errWeight e = 3) =
      Finset.univ.filter (fun e => errWeight e = 3) := by
    ext e
    simp [s]
    omega
  rw [hs2, hs3, sum_weight_two, sum_weight_three]
  ring

/-- Single-level threshold improvement: under ideal independent X noise and
ideal correction of at most one error, the logical failure probability is
strictly below the physical error probability for `0 < p < 1/2`. -/
theorem single_level_logical_error_below_physical {p : ℝ}
    (h0 : 0 < p) (h1 : p < 1 / 2) : failProb3 p < p := by
  rw [failProb3_eq_P3]
  exact RepetitionThreshold.repetition3_improves_below_half h0 h1

end SingleLevelQuantumThreshold

end QecReproduction
