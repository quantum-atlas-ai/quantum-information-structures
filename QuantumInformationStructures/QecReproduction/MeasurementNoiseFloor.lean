module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic
public import QuantumInformationStructures.QecReproduction.MeasurementFailureBound
public import QuantumInformationStructures.QecReproduction.RepetitionThresholdInequality
public import QuantumInformationStructures.QecReproduction.TwoLevelQuantumThreshold

/-!
# A failure-probability floor under constant measurement noise

The noiseless repetition-code recurrence `iterFail` tends to zero below the
finite-code threshold.  This file adds a fixed per-level measurement failure
probability `m`:

`noisyFail m 0 p = p`
`noisyFail m (k+1) p = m + (1 - m) * P3 (noisyFail m k p)`.

The second line is the independent union of a measurement failure and an
idealised data failure.  For `0 ≤ p ≤ 1` and `0 ≤ m ≤ 1` the file proves:

* `noisyFail_nonneg` and `noisyFail_le_one`;
* every level after the first satisfies `m ≤ noisyFail m (k+1) p`;
* if additionally `m ≤ p`, then `m ≤ noisyFail m k p` at every level;
* for `0 < m`, the sequence cannot tend to zero:
  `no_threshold_with_constant_measurement_noise`;
* at `m = 0`, `noisyFail 0 k p = iterFail k p`, recovering the existing
  noiseless convergence theorem.

The floor statement needs `m ≤ p` at level zero, because the definition starts
from the physical failure probability `p`; without that hypothesis the floor
still holds from level one onward.  This is a deliberately small recurrence
model: it is not a quantum threshold theorem and contains no circuit, decoder,
code family, or independent-error probability space.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

open scoped BigOperators

namespace QecReproduction

namespace MeasurementNoiseFloor

open RepetitionThreshold
open TwoLevelQuantumThreshold

noncomputable def noisyFail (m : ℝ) : ℕ → ℝ → ℝ
  | 0, p => p
  | k + 1, p => m + (1 - m) * P3 (noisyFail m k p)

/-- Source contract for `QecReproduction.MeasurementNoiseFloor.P3_nonneg_of_mem` with the stated hypotheses. -/
lemma P3_nonneg_of_mem {q : ℝ} (_h0 : 0 ≤ q) (h1 : q ≤ 1) : 0 ≤ P3 q := by
  have h : P3 q = q ^ 2 * (3 - 2 * q) := by
    unfold P3
    ring
  rw [h]
  exact mul_nonneg (sq_nonneg q) (by linarith)

/-- Source contract for `QecReproduction.MeasurementNoiseFloor.P3_le_one_of_mem` with the stated hypotheses. -/
lemma P3_le_one_of_mem {q : ℝ} (h0 : 0 ≤ q) (_h1 : q ≤ 1) : P3 q ≤ 1 := by
  have h : 1 - P3 q = (1 - q) ^ 2 * (1 + 2 * q) := by
    unfold P3
    ring
  have hnonneg : 0 ≤ (1 - q) ^ 2 * (1 + 2 * q) :=
    mul_nonneg (sq_nonneg (1 - q)) (by linarith)
  linarith

/-- Source contract for `QecReproduction.MeasurementNoiseFloor.noisyFail_mem` with the stated hypotheses. -/
lemma noisyFail_mem {p m : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    ∀ k : ℕ, 0 ≤ noisyFail m k p ∧ noisyFail m k p ≤ 1 := by
  intro k
  induction k with
  | zero => simpa [noisyFail] using And.intro hp0 hp1
  | succ k ih =>
      have hP0 := P3_nonneg_of_mem ih.1 ih.2
      have hP1 := P3_le_one_of_mem ih.1 ih.2
      have hcoef : 0 ≤ 1 - m := by linarith
      constructor
      · have hprod : 0 ≤ (1 - m) * P3 (noisyFail m k p) :=
          mul_nonneg hcoef hP0
        simpa [noisyFail] using add_nonneg hm0 hprod
      · have hprod : (1 - m) * P3 (noisyFail m k p) ≤ (1 - m) * 1 :=
          mul_le_mul_of_nonneg_left hP1 hcoef
        have : m + (1 - m) * P3 (noisyFail m k p) ≤ m + (1 - m) * 1 := by
          linarith
        simpa [noisyFail] using (by linarith : m + (1 - m) * P3 (noisyFail m k p) ≤ 1)

/-- Source contract for `QecReproduction.MeasurementNoiseFloor.noisyFail_nonneg` with the stated hypotheses. -/
theorem noisyFail_nonneg {p m : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    ∀ k : ℕ, 0 ≤ noisyFail m k p := by
  intro k
  exact (noisyFail_mem hp0 hp1 hm0 hm1 k).1

/-- Source contract for `QecReproduction.MeasurementNoiseFloor.noisyFail_le_one` with the stated hypotheses. -/
theorem noisyFail_le_one {p m : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    ∀ k : ℕ, noisyFail m k p ≤ 1 := by
  intro k
  exact (noisyFail_mem hp0 hp1 hm0 hm1 k).2

/-- Source contract for `QecReproduction.MeasurementNoiseFloor.noisyFail_succ_ge` with the stated hypotheses. -/
theorem noisyFail_succ_ge {p m : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    ∀ k : ℕ, m ≤ noisyFail m (k + 1) p := by
  intro k
  have hmem := noisyFail_mem hp0 hp1 hm0 hm1 k
  have hP0 := P3_nonneg_of_mem hmem.1 hmem.2
  have hcoef : 0 ≤ 1 - m := by linarith
  have hprod : 0 ≤ (1 - m) * P3 (noisyFail m k p) := mul_nonneg hcoef hP0
  simp only [noisyFail]
  linarith

/-- Source contract for `QecReproduction.MeasurementNoiseFloor.noisyFail_ge_of_initial` with the stated hypotheses. -/
theorem noisyFail_ge_of_initial {p m : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hmp : m ≤ p) :
    ∀ k : ℕ, m ≤ noisyFail m k p := by
  intro k
  induction k with
  | zero => simpa [noisyFail] using hmp
  | succ k _ =>
      exact noisyFail_succ_ge hp0 hp1 hm0 hm1 k

/-- The floor statement at every level.  The extra hypothesis `m ≤ p` is
needed at level zero; without it the floor still starts at level one
(`noisyFail_succ_ge`). -/
theorem noisyFail_floor {p m : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hmp : m ≤ p) :
    ∀ k : ℕ, m ≤ noisyFail m k p :=
  noisyFail_ge_of_initial hp0 hp1 hm0 hm1 hmp

/-- Source contract for `QecReproduction.MeasurementNoiseFloor.no_threshold_with_constant_measurement_noise` with the stated hypotheses. -/
theorem no_threshold_with_constant_measurement_noise {p m : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hmpos : 0 < m) :
    ¬ Filter.Tendsto (fun k : ℕ => noisyFail m k p) Filter.atTop (nhds 0) := by
  intro h
  have hlt : ∀ᶠ k : ℕ in Filter.atTop, noisyFail m k p < m / 2 := by
    exact (tendsto_order.mp h).2 (m / 2) (by linarith)
  have hge : ∀ᶠ k : ℕ in Filter.atTop, m ≤ noisyFail m k p := by
    refine Filter.eventually_atTop.2 ⟨1, ?_⟩
    intro k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    exact noisyFail_succ_ge hp0 hp1 hm0 hm1 j
  obtain ⟨k, hklt, hkge⟩ := (hlt.and hge).exists
  linarith

/-- Source contract for `QecReproduction.MeasurementNoiseFloor.noisyFail_zero_eq_iterFail` with the stated hypotheses. -/
theorem noisyFail_zero_eq_iterFail (k : ℕ) (p : ℝ) :
    noisyFail 0 k p = iterFail k p := by
  induction k with
  | zero => simp [noisyFail, iterFail]
  | succ k ih => simp [noisyFail, iterFail, ih]

/-- Source contract for `QecReproduction.MeasurementNoiseFloor.noisyFail_zero_tendsto_zero` with the stated hypotheses. -/
theorem noisyFail_zero_tendsto_zero {p : ℝ} (hp : 0 < p) (h1 : p < 1 / 2) :
    Filter.Tendsto (fun k : ℕ => noisyFail 0 k p) Filter.atTop (nhds 0) := by
  simpa [noisyFail_zero_eq_iterFail] using iterFail_tendsto_zero hp h1

end MeasurementNoiseFloor

end QecReproduction
