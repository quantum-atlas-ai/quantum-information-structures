module

public import QuantumInformationStructures.AbsolutePptSpectrum.ConjunctionGap
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!

# Proper principal minors pass from `H₂` to the statement's second block

On a nonincreasing nonnegative spectrum, nonnegativity of the three diagonal
entries and the three `2×2` principal minors of `hildebrandSecond` implies the
same six inequalities for `cardSecond`. The determinant is not part of this
comparison: the quadratic-form update `2(λ₅-λ₆) y (y-z)` is indefinite, and
the bottom-minor difference

```text
minor23(C) - minor23(H₂) = (λ₅-λ₆)(4λ₄ + λ₅ + λ₆ - 2λ₃)
```

can be negative when the spectrum is not sorted. This module does not
formalize partial transposition, absolute PPT, or absolute separability.
-/

@[expose] public section

namespace QuantumInformationStructures.AbsolutePptSpectrum

/-- Bottom `2×2` comparison. Here `a = λ₄`, `b = λ₆`, `d = λ₅-λ₆`,
`s = λ₃-λ₅`, and `4ab - s²` is the corresponding minor of `H₂`. -/
theorem cardBottom_of_sorted_slack {a b d s : ℚ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (hs : 0 ≤ s)
    (hord : d ≤ a - b) (hH : s ^ 2 ≤ 4 * a * b) :
    (s + d) ^ 2 ≤ 4 * a * (b + d) := by
  have hgap : 0 ≤ a - b - d := by linarith
  have hden : 0 ≤ 4 * a - d := by linarith
  have hpoly : 0 ≤ (4 * a - d) ^ 2 - 16 * a * b := by
    have hrewrite :
        (4 * a - d) ^ 2 - 16 * a * b
          = 16 * a * (a - b - d) + 8 * a * d + d ^ 2 := by ring
    rw [hrewrite]
    refine add_nonneg (add_nonneg ?_ ?_) (sq_nonneg d)
    · exact mul_nonneg (mul_nonneg (by norm_num) ha) hgap
    · exact mul_nonneg (mul_nonneg (by norm_num) ha) hd
  have h16 : 16 * a * b ≤ (4 * a - d) ^ 2 := by linarith
  have h4s : 4 * s ^ 2 ≤ (4 * a - d) ^ 2 := by
    have hmul : 4 * s ^ 2 ≤ 4 * (4 * a * b) :=
      mul_le_mul_of_nonneg_left hH (by norm_num : (0 : ℚ) ≤ 4)
    have hassoc : 4 * (4 * a * b) = 16 * a * b := by ring
    linarith
  have hsq : (2 * s) ^ 2 ≤ (4 * a - d) ^ 2 := by
    have hpow : (2 * s) ^ 2 = 4 * s ^ 2 := by ring
    linarith
  have htwo : 2 * s ≤ 4 * a - d := by
    have habs : |2 * s| ≤ |4 * a - d| := (sq_le_sq).mp hsq
    have hleft : |2 * s| = 2 * s := abs_of_nonneg (mul_nonneg (by norm_num) hs)
    have hright : |4 * a - d| = 4 * a - d := abs_of_nonneg hden
    linarith
  have hcoef : 0 ≤ 4 * a - 2 * s - d := by linarith
  have hslack : 0 ≤ 4 * a * b - s ^ 2 := by linarith
  have hsum : 0 ≤ 4 * a * b - s ^ 2 + d * (4 * a - 2 * s - d) :=
    add_nonneg hslack (mul_nonneg hd hcoef)
  have hident :
      4 * a * (b + d) - (s + d) ^ 2
        = 4 * a * b - s ^ 2 + d * (4 * a - 2 * s - d) := by ring
  linarith

theorem card_minor12_gap (lam : Fin 9 → ℚ) :
    minor12 (cardSecond lam) - minor12 (hildebrandSecond lam)
      = 4 * lam 8 * (lam 4 - lam 5) := by
  simp [minor12, cardSecond, hildebrandSecond]
  ring

theorem card_minor13_eq (lam : Fin 9 → ℚ) :
    minor13 (cardSecond lam) = minor13 (hildebrandSecond lam) := by
  simp [minor13, cardSecond, hildebrandSecond]

theorem card_minor23_gap (lam : Fin 9 → ℚ) :
    minor23 (cardSecond lam) - minor23 (hildebrandSecond lam)
      = (lam 4 - lam 5) * (4 * lam 3 + lam 4 + lam 5 - 2 * lam 2) := by
  simp [minor23, cardSecond, hildebrandSecond]
  ring

theorem card_proper_minors_of_second {lam : Fin 9 → ℚ}
    (hmono : ∀ i j : Fin 9, i ≤ j → lam j ≤ lam i) (hnn : ∀ i, 0 ≤ lam i)
    (h12 : 0 ≤ minor12 (hildebrandSecond lam))
    (h13 : 0 ≤ minor13 (hildebrandSecond lam))
    (h23 : 0 ≤ minor23 (hildebrandSecond lam)) :
    0 ≤ cardSecond lam 0 0 ∧ 0 ≤ cardSecond lam 1 1 ∧ 0 ≤ cardSecond lam 2 2 ∧
      0 ≤ minor12 (cardSecond lam) ∧ 0 ≤ minor13 (cardSecond lam) ∧
      0 ≤ minor23 (cardSecond lam) := by
  have h45 : lam 5 ≤ lam 4 := hmono 4 5 (by simp)
  have h24 : lam 4 ≤ lam 2 := hmono 2 4 (by simp)
  have h34 : lam 4 ≤ lam 3 := hmono 3 4 (by simp)
  have hdiag0 : 0 ≤ cardSecond lam 0 0 := by
    simp [cardSecond]
    linarith [hnn 8]
  have hdiag1 : 0 ≤ cardSecond lam 1 1 := by
    simp [cardSecond]
    linarith [hnn 4]
  have hdiag2 : 0 ≤ cardSecond lam 2 2 := by
    simp [cardSecond]
    linarith [hnn 3]
  have hmin12 : 0 ≤ minor12 (cardSecond lam) := by
    have hgap : 0 ≤ 4 * lam 8 * (lam 4 - lam 5) :=
      mul_nonneg (mul_nonneg (by norm_num) (hnn 8)) (by linarith)
    linarith [card_minor12_gap lam, h12]
  have hmin13 : 0 ≤ minor13 (cardSecond lam) := by
    rw [card_minor13_eq]
    exact h13
  have hmin23 : 0 ≤ minor23 (cardSecond lam) := by
    have hform :
        minor23 (cardSecond lam) = 4 * lam 3 * lam 4 - (lam 5 - lam 2) ^ 2 := by
      simp [minor23, cardSecond]
      ring
    have hHform :
        minor23 (hildebrandSecond lam)
          = 4 * lam 3 * lam 5 - (lam 2 - lam 4) ^ 2 := by
      simp [minor23, hildebrandSecond]
      ring
    have hslack : (lam 2 - lam 4) ^ 2 ≤ 4 * lam 3 * lam 5 := by linarith
    have hbottom :=
      cardBottom_of_sorted_slack (hnn 3) (hnn 5) (by linarith : 0 ≤ lam 4 - lam 5)
        (by linarith : 0 ≤ lam 2 - lam 4) (by linarith : lam 4 - lam 5 ≤ lam 3 - lam 5)
        hslack
    have hsq :
        (lam 5 - lam 2) ^ 2 = ((lam 2 - lam 4) + (lam 4 - lam 5)) ^ 2 := by ring
    have hscale : lam 5 + (lam 4 - lam 5) = lam 4 := by ring
    rw [hform, hsq]
    have hrew :
        4 * lam 3 * lam 4 = 4 * lam 3 * (lam 5 + (lam 4 - lam 5)) := by rw [hscale]
    linarith
  exact ⟨hdiag0, hdiag1, hdiag2, hmin12, hmin13, hmin23⟩

end QuantumInformationStructures.AbsolutePptSpectrum
