module

/-!

# One-copy likelihood gap between product POVMs and a joint measurement

This module formalizes the integer inequality behind the two-qubit certificate
in the research draft.

The null state is `I/4`. The alternatives are `ρ_XX = (I + XX/2)/4` and
`ρ_ZZ = (I + ZZ/2)/4`, each at Schatten 1-norm `1/2` from the null, hence
at trace distance `1/4` under the half-norm convention. A product
effect pair is written `M = (t I + r·σ)/2` and `N = (u I + s·σ)/2`. Positivity
is the Bloch constraint `rx^2 + ry^2 + rz^2 ≤ t^2`, and likewise for `N`.
For `t > 0` and `u > 0`, the uniform mixture of the two alternatives has
outcome likelihood ratio satisfying `|q/p - 1| = |rx sx + rz sz| / (4 t u)`.
`productLikelihoodDeviation` is the bound `|rx sx + rz sz| ≤ |t u|`, hence
`|q/p - 1| ≤ 1/4`.

The Bell likelihood ratios `3/2` and `1/2` lie outside the closed interval
`[3/4, 5/4]`. Those comparisons are `copyLikelihoodOutsideProductBand`.
The same outcome tables give classical `χ²` values `1/16` and `1/8`.

No Hilbert-space operator is constructed here. The Born bridge, the trace-distance
calculation, and the non-projective numerical check live in the experiment
`copy_vs_qubit_likelihood.py`. Multi-copy adaptivity, a non-maximally-mixed
target, and entangled measurements across copies are not claimed.
-/

set_option autoImplicit false

namespace PovmMixednessCertification

/-- A square of an integer is nonnegative. -/
public theorem intMulSelfNonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n =>
    change 0 ≤ (n : Int) * (n : Int)
    rw [← Int.natCast_mul]
    exact Int.natCast_nonneg (n * n)
  | negSucc n =>
    rw [Int.negSucc_eq, Int.neg_mul_neg]
    have h1 : ((n : Int) + 1) = ((n + 1 : Nat) : Int) := by
      rw [Int.natCast_add]
      rfl
    rw [h1, ← Int.natCast_mul]
    exact Int.natCast_nonneg ((n + 1) * (n + 1))

/-- Integer squaring is multiplication by the same integer. -/
public theorem intPowTwo (x : Int) : x ^ 2 = x * x := by
  grind

/-- The two-coordinate Cauchy difference expands to a square. -/
public theorem cauchyDiff (a b c d : Int) :
    (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) - (a * c + b * d) ^ 2
      = (a * d - b * c) ^ 2 := by
  grind

/-- A squared integer cross term is at most the product of the squared norms. -/
public theorem cauchyLe (a b c d : Int) :
    (a * c + b * d) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
  have hid := cauchyDiff a b c d
  have hsq := intPowTwo (a * d - b * c)
  have hnn : 0 ≤ (a * d - b * c) ^ 2 := by
    rw [hsq]
    exact intMulSelfNonneg (a * d - b * c)
  have hdiff :
      0 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) - (a * c + b * d) ^ 2 := by
    rw [hid]
    exact hnn
  exact (Int.sub_nonneg).mp hdiff

/-- A nonnegative square may be dropped from an integer upper bound. -/
public theorem ballDropY (rx ry rz t : Int)
    (hball : rx ^ 2 + ry ^ 2 + rz ^ 2 ≤ t ^ 2) :
    rx ^ 2 + rz ^ 2 ≤ t ^ 2 := by
  have hry : 0 ≤ ry ^ 2 := by
    rw [intPowTwo]
    exact intMulSelfNonneg ry
  omega

/-- Nonnegative factors preserve the product order on the two increasing coordinates. -/
public theorem mulMonotone (a b t u : Int) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (hat : a ≤ t) (hbu : b ≤ u) :
    a * b ≤ t * u := by
  have h1 : 0 ≤ t - a := (Int.sub_nonneg).mpr hat
  have h2 : 0 ≤ u - b := (Int.sub_nonneg).mpr hbu
  have hsplit : t * u - a * b = t * (u - b) + b * (t - a) := by
    grind
  have hnn := Int.add_nonneg (Int.mul_nonneg ht h2) (Int.mul_nonneg hb h1)
  rw [← hsplit] at hnn
  exact (Int.sub_nonneg).mp hnn

/-- Product single-qubit effects cannot move the one-copy likelihood ratio by more than `1/4`.

The Bloch hypotheses are the positivity constraints for
`M = (t I + r·σ)/2` and `N = (u I + s·σ)/2`. Whenever `t > 0` and `u > 0`,
the research note's mixture satisfies `q/p - 1 = (rx sx + rz sz) / (4 t u)`,
so this theorem is `|q/p - 1| ≤ 1/4`. -/
public theorem productLikelihoodDeviation
    (rx ry rz t sx sy sz u : Int)
    (hM : rx ^ 2 + ry ^ 2 + rz ^ 2 ≤ t ^ 2)
    (hN : sx ^ 2 + sy ^ 2 + sz ^ 2 ≤ u ^ 2) :
    (rx * sx + rz * sz) ^ 2 ≤ (t * u) ^ 2 := by
  have hxz : rx ^ 2 + rz ^ 2 ≤ t ^ 2 := ballDropY rx ry rz t hM
  have hsu : sx ^ 2 + sz ^ 2 ≤ u ^ 2 := ballDropY sx sy sz u hN
  have hcross := cauchyLe rx rz sx sz
  have hB : 0 ≤ sx ^ 2 + sz ^ 2 :=
    Int.add_nonneg (by rw [intPowTwo]; exact intMulSelfNonneg sx)
      (by rw [intPowTwo]; exact intMulSelfNonneg sz)
  have hT : 0 ≤ t ^ 2 := by rw [intPowTwo]; exact intMulSelfNonneg t
  have hprod := mulMonotone (rx ^ 2 + rz ^ 2) (sx ^ 2 + sz ^ 2) (t ^ 2) (u ^ 2)
    hB hT hxz hsu
  have hscale : (t * u) ^ 2 = t ^ 2 * u ^ 2 := by
    grind
  have hcrossGap :
      0 ≤ (rx ^ 2 + rz ^ 2) * (sx ^ 2 + sz ^ 2) - (rx * sx + rz * sz) ^ 2 :=
    (Int.sub_nonneg).mpr hcross
  have hprodGap :
      0 ≤ t ^ 2 * u ^ 2 - (rx ^ 2 + rz ^ 2) * (sx ^ 2 + sz ^ 2) :=
    (Int.sub_nonneg).mpr hprod
  have htelescope :
      t ^ 2 * u ^ 2 - (rx * sx + rz * sz) ^ 2
        = ((rx ^ 2 + rz ^ 2) * (sx ^ 2 + sz ^ 2) - (rx * sx + rz * sz) ^ 2)
          + (t ^ 2 * u ^ 2 - (rx ^ 2 + rz ^ 2) * (sx ^ 2 + sz ^ 2)) := by
    grind
  have hnn : 0 ≤ t ^ 2 * u ^ 2 - (rx * sx + rz * sz) ^ 2 := by
    rw [htelescope]
    exact Int.add_nonneg hcrossGap hprodGap
  rw [hscale]
  exact (Int.sub_nonneg).mp hnn

/-- The joint Bell ratios `3/2` and `1/2` lie strictly outside `[3/4, 5/4]`. -/
public theorem copyLikelihoodOutsideProductBand :
    3 * 4 > 5 * 2 ∧ 1 * 4 < 3 * 2 := by
  decide

/-- The eigenvalue deviations give Schatten 1-norm `4/8 = 1/2`. -/
public theorem schattenOneNormOneHalf :
    ((3 - 2) + (3 - 2) + (2 - 1) + (2 - 1)) * 2 = (8 : Int) := by
  decide

/-- Taking half the Schatten 1-norm gives trace distance `4/16 = 1/4`. -/
public theorem traceDistanceOneQuarter :
    ((3 - 2) + (3 - 2) + (2 - 1) + (2 - 1)) * 4 = (16 : Int) := by
  decide

/-- Scaled mixture `χ²`: `32 χ² = 2` for X parity and `32 χ² = 4` for the Bell measurement. -/
public theorem chiScaledSeparates :
    ((5 - 4) * (5 - 4) * 4 / 4 + (3 - 4) * (3 - 4) * 4 / 4 = (2 : Int))
      ∧ ((3 - 2) * (3 - 2) * 4 / 2 + (1 - 2) * (1 - 2) * 4 / 2 = (4 : Int))
      ∧ (2 : Int) < 4 := by
  decide

end PovmMixednessCertification
