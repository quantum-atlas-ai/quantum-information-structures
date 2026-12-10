import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# One-qubit score for noisy fixed-Bell Pauli discrimination


This module records a deliberately restricted formal consumer for `n = 1`.
A Bell record at the single qubit is summarized by counts of the four
outcomes. For attenuation `a = (1-λ)^2`, `noisyPauliOneQubitScore` is the
unnormalized sum of the Eq.-(159) likelihood ratios over the three
non-identity local Paulis.

The current file proves exact one-round values used by the rational
experiment. It does not formalize the Eq.-(159) probability bridge, the
general-`n` subset expansion, finite-risk sums, arbitrary POVMs, or the
paper's learning-tree model. In particular, multiplying this one-qubit score
across sites is **not** the general-`n` Eq.-(159) likelihood.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumInformationStructures.NoisyPauliTesting

/-- The three non-identity local Pauli labels in `F_2^2`. -/
def localPauliLabel : Fin 3 → Bool × Bool
  | 0 => (true, false)
  | 1 => (false, true)
  | 2 => (true, true)

/-- The F_2 pairing between a local Pauli label and Bell label. -/
def localPairing (u v : Bool × Bool) : Bool :=
  xor (u.1 && v.1) (u.2 && v.2)

/-- The character `(-1)^{u·v}` as a rational sign. -/
def localCharacter (u v : Bool × Bool) : ℚ :=
  if localPairing u v then -1 else 1

/-- The four local Bell labels in `F_2^2`. -/
def bellOutcome : Fin 4 → Bool × Bool
  | 0 => (false, false)
  | 1 => (true, false)
  | 2 => (false, true)
  | _ => (true, true)

/-- The exact one-qubit score `1 + Σ_{u≠0} ∏_v (1+aχ_u(v))^{c_v}`. -/
def noisyPauliOneQubitScore (a : ℚ) (c : Fin 4 → ℕ) : ℚ :=
  1 + ∑ u : Fin 3, ∏ v : Fin 4, (1 + a * localCharacter (localPauliLabel u) (bellOutcome v)) ^ c v

/-- The one-qubit non-identity mixture likelihood ratio. -/
def noisyPauliOneQubitMixtureLR (a : ℚ) (c : Fin 4 → ℕ) : ℚ :=
  (noisyPauliOneQubitScore a c - 1) / 3

theorem noisyPauliOneQubitMixtureLR_eq (a : ℚ) (c : Fin 4 → ℕ) :
    noisyPauliOneQubitMixtureLR a c =
      (noisyPauliOneQubitScore a c - 1) / 3 := by
  rfl

theorem noisyPauliOneQubitScore_one_round_zero (a : ℚ) :
    noisyPauliOneQubitScore a (fun v => if v = 0 then 1 else 0) = 4 + 3 * a := by
  simp [noisyPauliOneQubitScore, localPauliLabel, localPairing, localCharacter, bellOutcome]
  ring

theorem noisyPauliOneQubitScore_one_round_nonzero (a : ℚ) (v : Fin 4) (hv : v ≠ 0) :
    noisyPauliOneQubitScore a (fun w => if w = v then 1 else 0) = 4 - a := by
  fin_cases v
  all_goals
    first
    | exact absurd rfl hv
    | (simp only [noisyPauliOneQubitScore];
        rw [Fin.sum_univ_three];
        simp [localPauliLabel, localPairing, localCharacter, bellOutcome];
        ring)

theorem noisyPauliOneQubitScore_one_round_lambda_one_tenth_zero :
    noisyPauliOneQubitScore (81 / 100 : ℚ) (fun v => if v = 0 then 1 else 0) = 643 / 100 := by
  rw [noisyPauliOneQubitScore_one_round_zero]
  norm_num

theorem noisyPauliOneQubitScore_one_round_lambda_one_tenth_nonzero (v : Fin 4) (hv : v ≠ 0) :
    noisyPauliOneQubitScore (81 / 100 : ℚ) (fun w => if w = v then 1 else 0) = 319 / 100 := by
  rw [noisyPauliOneQubitScore_one_round_nonzero _ v hv]
  norm_num

end QuantumInformationStructures.NoisyPauliTesting
