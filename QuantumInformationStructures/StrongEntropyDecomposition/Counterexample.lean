module

public import QuantumInformationStructures.StrongEntropyDecomposition.Counterexample.Defect

/-!

A four-qubit counterexample to strong entropy decomposition controlled by
the matrix-valued CMI norm alone. -/

@[expose] public section

set_option autoImplicit false

open Filter Set
open scoped Topology ComplexOrder

namespace QuantumInformationStructures.StrongEntropyDecomposition.Counterexample

noncomputable section

/-- The finite-matrix states satisfy strict ratio bounds on a punctured right neighbourhood. -/
theorem four_qubit_strict :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      0 < t ∧ |t| ≤ 1/256 ∧
      rho.PosDef ∧ rho.trace = 1 ∧ (sigma t).PosDef ∧ (sigma t).trace = 1 ∧
      rho * sigma t ≠ sigma t * rho ∧
      0 < defect t ∧ 0 < Dabc t ∧
      13/16 < (Dab t + Dbc t) / Dabc t ∧
      (Dab t + Dbc t) / Dabc t < 409/500 := by
  filter_upwards [eventually_strict_ratio, eventually_small, eventually_defect_pos] with t hr ht hh
  refine ⟨ht.1, ht.2, rho_posDef, rho_trace, sigma_posDef ht.2, sigma_trace t,
    noncommuting ht.1, hh, ?_⟩
  simpa only [Dabc_eq ht.2, Dab_add_Dbc_eq ht.2] using hr

/-- The frozen strong-factorization inequality fails for every correction with right limit zero. -/
theorem no_vanishing_cmi_correction (f : ℝ → ℝ)
    (hf : Tendsto f (𝓝[>] 0) (𝓝 0)) :
    ∃ t : ℝ, 0 < t ∧ |t| ≤ 1/256 ∧
      rho.PosDef ∧ rho.trace = 1 ∧ (sigma t).PosDef ∧ (sigma t).trace = 1 ∧
      rho * sigma t ≠ sigma t * rho ∧
      0 < defect t ∧ 0 < Dabc t ∧
      Dab t + Dbc t < (1 - f (defect t)) * Dabc t := by
  have hsmall := (hf.comp defect_tendsto_right).eventually
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 91/500))
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      0 < t ∧ |t| ≤ 1/256 ∧
      rho.PosDef ∧ rho.trace = 1 ∧ (sigma t).PosDef ∧ (sigma t).trace = 1 ∧
      rho * sigma t ≠ sigma t * rho ∧
      0 < defect t ∧ 0 < Dabc t ∧
      Dab t + Dbc t < (1 - f (defect t)) * Dabc t := by
    filter_upwards [four_qubit_strict, hsmall] with t H h
    rcases H with ⟨ht,hT,hρ,hρtr,hσ,hσtr,hNC,hh,hG,_,hR⟩
    refine ⟨ht,hT,hρ,hρtr,hσ,hσtr,hNC,hh,hG,(div_lt_iff₀ hG).mp ?_⟩
    exact hR.trans (by change f (defect t) < (91/500 : ℝ) at h; linarith)
  exact he.exists

end

end QuantumInformationStructures.StrongEntropyDecomposition.Counterexample
