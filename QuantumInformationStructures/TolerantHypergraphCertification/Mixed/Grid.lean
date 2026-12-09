module

public import QuantumInformationStructures.TolerantHypergraphCertification.Mixed.Local
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace HypergraphS147

/-- Every local A and C score lies on F44's corrected 1/52 grid. -/
theorem weights_grid :
    readouts.all (fun r => decide ((52 * r.A).den = 1 ∧ (52 * r.C).den = 1)) = true := by
  decide +kernel

/-- Rejection yields the score -11/13, which does not lie on the proposed 1/56 grid. -/
theorem rejected_grid_correction :
    (56 * (-11 / 13 : ℚ)).den = 13 ∧ (52 * (-11 / 13 : ℚ)).den = 1 := by
  decide +kernel

/-- If the tail uses denominator D, the next (P,L) uses denominator 52D. -/
theorem grid_prepend (a c p l D : ℤ) :
    ((a : ℚ) / 52) * ((p : ℚ) / D) = ((a * p : ℤ) : ℚ) / (52 * (D : ℚ)) ∧
    ((a : ℚ) / 52) * ((l : ℚ) / D) + ((c : ℚ) / 52) * ((p : ℚ) / D) =
      ((a * l + c * p : ℤ) : ℚ) / (52 * (D : ℚ)) := by
  push_cast
  simp only [div_eq_mul_inv, mul_inv_rev]
  constructor <;> ring

end HypergraphS147
