module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith.Frontend

@[expose] public section

/-! The scalar consequences of the general-state entropy estimate in
the source note on necessary structure. -/

namespace QuantumInformationStructures.StrongEntropyDecomposition

/-- Turn a fixed deficit in the decomposition ratio into a bound on the entropy
lost under conditioning and under discarding the fourth subsystem. -/
theorem concentration_bounds {Ffull Facd Fd N C h δ : ℝ}
    (hFd : 0 ≤ Fd) (htraceD : Fd ≤ Facd) (htraceB : Facd ≤ Ffull)
    (hG : 0 < Ffull - Fd) (hδ : 0 < δ) (hC : 0 ≤ C)
    (hdeficit : N / (Ffull - Fd) ≤ 1 - δ)
    (hestimate : (Ffull - Facd) - C * Real.sqrt h * Facd ≤ N - (Ffull - Fd)) :
    δ * (Ffull - Fd) + (Ffull - Facd) ≤ C * Real.sqrt h * Facd ∧
      0 ≤ (Ffull - Fd) / Ffull ∧
      (Ffull - Fd) / Ffull ≤ C * Real.sqrt h / δ ∧
      0 ≤ (Facd - Fd) / Facd ∧
      (Facd - Fd) / Facd ≤ C * Real.sqrt h / δ := by
  have hN := (div_le_iff₀ hG).mp hdeficit
  rw [sub_mul, one_mul] at hN
  have hcost : δ * (Ffull - Fd) + (Ffull - Facd) ≤ C * Real.sqrt h * Facd := by
    linarith only [hN, hestimate]
  have hpositive : 0 < C * Real.sqrt h * Facd := by
    have := mul_pos hδ hG
    linarith only [this, htraceB, hcost]
  have hFacd : 0 < Facd :=
    pos_of_mul_pos_right hpositive (mul_nonneg hC (Real.sqrt_nonneg h))
  have hFfull : 0 < Ffull := lt_of_le_of_lt hFd (sub_pos.mp hG)
  refine ⟨hcost, div_nonneg hG.le hFfull.le, ?_,
    div_nonneg (sub_nonneg.mpr htraceD) hFacd.le, ?_⟩
  · apply (div_le_div_iff₀ hFfull hδ).mpr
    have hmono := mul_le_mul_of_nonneg_left htraceB (mul_nonneg hC (Real.sqrt_nonneg h))
    rw [mul_comm (Ffull - Fd) δ]
    linarith only [hcost, hmono, htraceB]
  · apply (div_le_div_iff₀ hFacd hδ).mpr
    have hmono := mul_le_mul_of_nonneg_left (sub_le_sub_right htraceB Fd) hδ.le
    rw [mul_comm (Facd - Fd) δ]
    linarith only [hcost, hmono, htraceB]

end QuantumInformationStructures.StrongEntropyDecomposition
