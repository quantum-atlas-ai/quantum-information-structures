module

public import QuantumInformationStructures.AbsolutePptSpectrum.CardProperMinors
public import Mathlib.Algebra.Order.GroupWithZero.Defs
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!

# The statement's second block inherits positive-semidefiniteness from `H₂`

On a nonincreasing nonnegative spectrum, nonnegative principal minors of
`hildebrandSecond` imply the same for `cardSecond`, including the determinant.
The argument is the identity `det C = 2(R + d Ψ)` together with `Ψ ≥ 0`, where
`q ≥ p` makes the comparison polynomial `Diff` nondecreasing. The opposite
inclusion is already false at `gapSpectrum`. This module does not formalize
partial transposition, absolute PPT, or absolute separability.
-/

@[expose] public section

namespace QuantumInformationStructures.AbsolutePptSpectrum

/-- `b p² + s p q + a q²`, the quadratic form paired with the `H₂` data. -/
def quadCoupling (a b s p q : ℚ) : ℚ :=
  b * p ^ 2 + s * p * q + a * q ^ 2

/-- Comparison polynomial whose nonnegativity bounds `p(p+q)` by the `H₂` form. -/
def diffCoupling (a b s d p q : ℚ) : ℚ :=
  (4 * a - 2 * s - d) * quadCoupling a b s p q -
    (4 * a * b - s ^ 2) * (p ^ 2 + p * q)

theorem shift_nonneg {a b d s : ℚ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (hs : 0 ≤ s)
    (hord : d ≤ a - b) (hH : s ^ 2 ≤ 4 * a * b) :
    2 * s ≤ 4 * a - d := by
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
  have habs : |2 * s| ≤ |4 * a - d| := (sq_le_sq).mp hsq
  have hleft : |2 * s| = 2 * s := abs_of_nonneg (mul_nonneg (by norm_num) hs)
  have hright : |4 * a - d| = 4 * a - d := abs_of_nonneg hden
  linarith

theorem diffCoupling_increment (a b s d p q : ℚ) :
    diffCoupling a b s d p q - diffCoupling a b s d p p =
      (q - p) * ((4 * a - 2 * s - d) * (s * p + a * (q + p)) -
        (4 * a * b - s ^ 2) * p) := by
  simp [diffCoupling, quadCoupling]
  ring

theorem diffCoupling_at_p (a b s d p : ℚ) :
    diffCoupling a b s d p p =
      p ^ 2 * ((a - b) * (4 * a + 2 * s) - d * (a + b + s)) := by
  simp [diffCoupling, quadCoupling]
  ring

theorem diffCoupling_nonneg {a b s d p q : ℚ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (hs : 0 ≤ s)
    (hord : d ≤ a - b) (hH : s ^ 2 ≤ 4 * a * b) (hp : 0 ≤ p) (hpq : p ≤ q) :
    0 ≤ diffCoupling a b s d p q := by
  have hcoef : 0 ≤ 4 * a - 2 * s - d := by
    have := shift_nonneg ha hb hd hs hord hH
    linarith
  have hab : 0 ≤ a - b := by linarith
  have hs2 : s ^ 2 ≤ (2 * a) ^ 2 := by
    have hba : b ≤ a := by linarith
    have hmul : 4 * a * b ≤ 4 * a * a :=
      mul_le_mul_of_nonneg_left hba (mul_nonneg (by norm_num) ha)
    have hsq : (2 * a) ^ 2 = 4 * a * a := by ring
    linarith
  have hsle : s ≤ 2 * a := le_of_sq_le_sq hs2 (mul_nonneg (by norm_num) ha)
  have hexpr : 0 ≤ (4 * a - 2 * s - d) * (2 * a + s) - (4 * a * b - s ^ 2) := by
    have hbase : 0 ≤ 8 * a * (a - b) - d * (2 * a + s) := by
      have hdiff : 8 * a * (a - b) - d * (2 * a + s) - (a - b) * (6 * a - s)
          = (a - b - d) * (2 * a + s) := by ring
      have hgap : 0 ≤ a - b - d := by linarith
      have hpos : 0 ≤ 2 * a + s := by linarith
      have hsix : 0 ≤ 6 * a - s := by linarith
      linarith [mul_nonneg hgap hpos, mul_nonneg hab hsix]
    have hslack : (4 * a - 2 * s - d) * (2 * a + s) - (4 * a * b - s ^ 2)
        - (8 * a * (a - b) - d * (2 * a + s)) = 4 * a * b - s ^ 2 := by ring
    linarith
  have hAt : 0 ≤ diffCoupling a b s d p p := by
    rw [diffCoupling_at_p]
    have hfac : (a - b) * (4 * a + 2 * s) - d * (a + b + s)
        = (a - b) * (3 * a + s - b) + (a - b - d) * (a + b + s) := by ring
    have h3 : 0 ≤ 3 * a + s - b := by linarith
    have hsum : 0 ≤ a + b + s := by linarith
    have hgap : 0 ≤ a - b - d := by linarith
    rw [hfac]
    exact mul_nonneg (sq_nonneg p)
      (add_nonneg (mul_nonneg hab h3) (mul_nonneg hgap hsum))
  have hbr : 0 ≤ (4 * a - 2 * s - d) * (s * p + a * (q + p)) -
      (4 * a * b - s ^ 2) * p := by
    have hlow : (4 * a - 2 * s - d) * (s * p + 2 * a * p) -
        (4 * a * b - s ^ 2) * p =
        p * ((4 * a - 2 * s - d) * (2 * a + s) - (4 * a * b - s ^ 2)) := by ring
    have hstep : (4 * a - 2 * s - d) * (s * p + a * (q + p)) -
        (4 * a * b - s ^ 2) * p -
        ((4 * a - 2 * s - d) * (s * p + 2 * a * p) -
          (4 * a * b - s ^ 2) * p) =
        (4 * a - 2 * s - d) * a * (q - p) := by ring
    have hextra : 0 ≤ (4 * a - 2 * s - d) * a * (q - p) :=
      mul_nonneg (mul_nonneg hcoef ha) (by linarith)
    have hplow : 0 ≤ p * ((4 * a - 2 * s - d) * (2 * a + s) -
        (4 * a * b - s ^ 2)) := mul_nonneg hp hexpr
    linarith
  have hinc := diffCoupling_increment a b s d p q
  have hgapq : 0 ≤ q - p := by linarith
  have hprod : 0 ≤ (q - p) * ((4 * a - 2 * s - d) * (s * p + a * (q + p)) -
      (4 * a * b - s ^ 2) * p) := mul_nonneg hgapq hbr
  linarith

/-- `p(p+q) ≤ c(4a - 2s - d)` when the `H₂` form is at most `c(4ab - s²)`. -/
theorem coupling_bound {a b c d s p q : ℚ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hcb : c ≤ b)
    (hd : 0 ≤ d) (hdb : d ≤ a - b)
    (hs : 0 ≤ s) (hsq : s ^ 2 ≤ 4 * a * b)
    (hp : 0 ≤ p) (hpq : p ≤ q)
    (hpA : p ^ 2 ≤ 4 * c * a)
    (hQ : quadCoupling a b s p q ≤ c * (4 * a * b - s ^ 2)) :
    p * (p + q) ≤ c * (4 * a - 2 * s - d) := by
  have hcoef : 0 ≤ 4 * a - 2 * s - d := by
    have := shift_nonneg ha hb hd hs hdb hsq
    linarith
  have hdiff : 0 ≤ diffCoupling a b s d p q :=
    diffCoupling_nonneg ha hb hd hs hdb hsq hp hpq
  have hγ : 0 ≤ 4 * a * b - s ^ 2 := by linarith
  have hq : 0 ≤ q := le_trans hp hpq
  by_cases hγ0 : 4 * a * b - s ^ 2 = 0
  · have hQle : quadCoupling a b s p q ≤ 0 := by simpa [hγ0] using hQ
    have hbpp : 0 ≤ b * p ^ 2 := mul_nonneg hb (sq_nonneg p)
    have hspq : 0 ≤ s * p * q := mul_nonneg (mul_nonneg hs hp) hq
    have haqq : 0 ≤ a * q ^ 2 := mul_nonneg ha (sq_nonneg q)
    have hQ0 : quadCoupling a b s p q = 0 := by
      have hge : 0 ≤ quadCoupling a b s p q := by
        simp [quadCoupling]
        linarith
      linarith
    have hbpp0 : b * p ^ 2 = 0 := by
      have : b * p ^ 2 ≤ quadCoupling a b s p q := by
        simp [quadCoupling]
        linarith
      linarith
    have haqq0 : a * q ^ 2 = 0 := by
      have : a * q ^ 2 ≤ quadCoupling a b s p q := by
        simp [quadCoupling]
        linarith
      linarith
    by_cases ha0 : a = 0
    · have hb0 : b = 0 := by linarith
      have hc0 : c = 0 := by linarith
      have hp0 : p = 0 := by
        have hp2 : p ^ 2 ≤ 0 := by simpa [ha0, hc0] using hpA
        exact (sq_eq_zero_iff).mp (le_antisymm hp2 (sq_nonneg p))
      simp [hp0, hc0]
    · have hq0 : q = 0 :=
        (sq_eq_zero_iff).mp ((mul_eq_zero.mp haqq0).resolve_left ha0)
      by_cases hb0 : b = 0
      · have hc0 : c = 0 := by linarith
        have hp0 : p = 0 := by
          have hp2 : p ^ 2 ≤ 0 := by simpa [hb0, hc0] using hpA
          exact (sq_eq_zero_iff).mp (le_antisymm hp2 (sq_nonneg p))
        simp [hp0, hc0, hq0]
      · have hp0 : p = 0 :=
          (sq_eq_zero_iff).mp ((mul_eq_zero.mp hbpp0).resolve_left hb0)
        have : 0 ≤ c * (4 * a - 2 * s - d) := mul_nonneg hc hcoef
        simp [hp0, hq0]
        linarith
  · have hγpos : 0 < 4 * a * b - s ^ 2 := hγ.lt_of_ne (Ne.symm hγ0)
    have hleft : (4 * a * b - s ^ 2) * (p ^ 2 + p * q) ≤
        (4 * a - 2 * s - d) * quadCoupling a b s p q := by
      have hdef : diffCoupling a b s d p q =
          (4 * a - 2 * s - d) * quadCoupling a b s p q -
            (4 * a * b - s ^ 2) * (p ^ 2 + p * q) := rfl
      linarith
    have hright : (4 * a - 2 * s - d) * quadCoupling a b s p q ≤
        (4 * a - 2 * s - d) * (c * (4 * a * b - s ^ 2)) :=
      mul_le_mul_of_nonneg_left hQ hcoef
    have hprod : (4 * a * b - s ^ 2) * (p * (p + q)) ≤
        (4 * a * b - s ^ 2) * (c * (4 * a - 2 * s - d)) := by
      have hcomm : p ^ 2 + p * q = p * (p + q) := by ring
      have hassoc : (4 * a - 2 * s - d) * (c * (4 * a * b - s ^ 2)) =
          (4 * a * b - s ^ 2) * (c * (4 * a - 2 * s - d)) := by ring
      linarith
    exact (mul_le_mul_iff_of_pos_left hγpos).mp hprod

theorem hildebrandSecond_det (lam : Fin 9 → ℚ) :
    det3 (hildebrandSecond lam) =
      2 * (lam 8 * (4 * lam 3 * lam 5 - (lam 2 - lam 4) ^ 2) -
        (lam 5 * (lam 1 - lam 6) ^ 2 +
          (lam 2 - lam 4) * (lam 1 - lam 6) * (lam 0 - lam 7) +
          lam 3 * (lam 0 - lam 7) ^ 2)) := by
  simp [det3, hildebrandSecond]
  ring

theorem cardSecond_det (lam : Fin 9 → ℚ) :
    det3 (cardSecond lam) =
      2 * (lam 8 * (4 * lam 3 * lam 4 - (lam 2 - lam 5) ^ 2) -
        lam 3 * (lam 0 - lam 7) ^ 2 -
        (lam 2 - lam 5) * (lam 1 - lam 6) * (lam 0 - lam 7) -
        lam 4 * (lam 1 - lam 6) ^ 2) := by
  simp [det3, cardSecond]
  ring

theorem card_det_split (lam : Fin 9 → ℚ) :
    lam 8 * (4 * lam 3 * lam 4 - (lam 2 - lam 5) ^ 2) -
        lam 3 * (lam 0 - lam 7) ^ 2 -
        (lam 2 - lam 5) * (lam 1 - lam 6) * (lam 0 - lam 7) -
        lam 4 * (lam 1 - lam 6) ^ 2 =
      (lam 8 * (4 * lam 3 * lam 5 - (lam 2 - lam 4) ^ 2) -
          (lam 5 * (lam 1 - lam 6) ^ 2 +
            (lam 2 - lam 4) * (lam 1 - lam 6) * (lam 0 - lam 7) +
            lam 3 * (lam 0 - lam 7) ^ 2)) +
        (lam 4 - lam 5) *
          (lam 8 * (4 * lam 3 - 2 * (lam 2 - lam 4) - (lam 4 - lam 5)) -
            (lam 1 - lam 6) * ((lam 1 - lam 6) + (lam 0 - lam 7))) := by
  ring

theorem minor13_second (lam : Fin 9 → ℚ) :
    minor13 (hildebrandSecond lam) =
      4 * lam 8 * lam 3 - (lam 1 - lam 6) ^ 2 := by
  simp [minor13, hildebrandSecond]
  ring

theorem minor23_second (lam : Fin 9 → ℚ) :
    minor23 (hildebrandSecond lam) =
      4 * lam 3 * lam 5 - (lam 2 - lam 4) ^ 2 := by
  simp [minor23, hildebrandSecond]
  ring

theorem card_det_nonneg {lam : Fin 9 → ℚ}
    (hmono : ∀ i j : Fin 9, i ≤ j → lam j ≤ lam i) (hnn : ∀ i, 0 ≤ lam i)
    (h13 : 0 ≤ minor13 (hildebrandSecond lam))
    (h23 : 0 ≤ minor23 (hildebrandSecond lam))
    (hdet : 0 ≤ det3 (hildebrandSecond lam)) :
    0 ≤ det3 (cardSecond lam) := by
  have h45 : lam 5 ≤ lam 4 := hmono 4 5 (by simp)
  have h35 : lam 5 ≤ lam 3 := hmono 3 5 (by simp)
  have h34 : lam 4 ≤ lam 3 := hmono 3 4 (by simp)
  have h24 : lam 4 ≤ lam 2 := hmono 2 4 (by simp)
  have h85 : lam 8 ≤ lam 5 := hmono 5 8 (by simp)
  have h16 : lam 6 ≤ lam 1 := hmono 1 6 (by simp)
  have h01 : lam 1 ≤ lam 0 := hmono 0 1 (by simp)
  have h67 : lam 7 ≤ lam 6 := hmono 6 7 (by simp)
  have hbound := coupling_bound (hnn 3) (hnn 5) (hnn 8) h85
    (by linarith : 0 ≤ lam 4 - lam 5) (by linarith : lam 4 - lam 5 ≤ lam 3 - lam 5)
    (by linarith : 0 ≤ lam 2 - lam 4)
    (by linarith [minor23_second lam] : (lam 2 - lam 4) ^ 2 ≤ 4 * lam 3 * lam 5)
    (by linarith : 0 ≤ lam 1 - lam 6)
    (by linarith : lam 1 - lam 6 ≤ lam 0 - lam 7)
    (by linarith [minor13_second lam] : (lam 1 - lam 6) ^ 2 ≤ 4 * lam 8 * lam 3)
    (by
      have hQ : quadCoupling (lam 3) (lam 5) (lam 2 - lam 4) (lam 1 - lam 6)
          (lam 0 - lam 7) ≤
          lam 8 * (4 * lam 3 * lam 5 - (lam 2 - lam 4) ^ 2) := by
        have hR : 0 ≤ lam 8 * (4 * lam 3 * lam 5 - (lam 2 - lam 4) ^ 2) -
            quadCoupling (lam 3) (lam 5) (lam 2 - lam 4) (lam 1 - lam 6)
              (lam 0 - lam 7) := by
          have hform : det3 (hildebrandSecond lam) =
              2 * (lam 8 * (4 * lam 3 * lam 5 - (lam 2 - lam 4) ^ 2) -
                quadCoupling (lam 3) (lam 5) (lam 2 - lam 4) (lam 1 - lam 6)
                  (lam 0 - lam 7)) := by
            simpa [quadCoupling] using hildebrandSecond_det lam
          linarith
        linarith
      exact hQ)
  rw [cardSecond_det, card_det_split]
  have hd : 0 ≤ lam 4 - lam 5 := by linarith
  have hR : 0 ≤ lam 8 * (4 * lam 3 * lam 5 - (lam 2 - lam 4) ^ 2) -
      (lam 5 * (lam 1 - lam 6) ^ 2 +
        (lam 2 - lam 4) * (lam 1 - lam 6) * (lam 0 - lam 7) +
        lam 3 * (lam 0 - lam 7) ^ 2) := by
    have hform := hildebrandSecond_det lam
    linarith
  have hpsi : 0 ≤ lam 8 * (4 * lam 3 - 2 * (lam 2 - lam 4) - (lam 4 - lam 5)) -
      (lam 1 - lam 6) * ((lam 1 - lam 6) + (lam 0 - lam 7)) := by
    have hgoal := hbound
    linarith
  have hcross : 0 ≤ (lam 4 - lam 5) *
      (lam 8 * (4 * lam 3 - 2 * (lam 2 - lam 4) - (lam 4 - lam 5)) -
        (lam 1 - lam 6) * ((lam 1 - lam 6) + (lam 0 - lam 7))) :=
    mul_nonneg hd hpsi
  linarith

/-- Proper minors and the determinant pass from `H₂` to the statement's second block. -/
theorem card_principal_of_second {lam : Fin 9 → ℚ}
    (hmono : ∀ i j : Fin 9, i ≤ j → lam j ≤ lam i) (hnn : ∀ i, 0 ≤ lam i)
    (h12 : 0 ≤ minor12 (hildebrandSecond lam))
    (h13 : 0 ≤ minor13 (hildebrandSecond lam))
    (h23 : 0 ≤ minor23 (hildebrandSecond lam))
    (hdet : 0 ≤ det3 (hildebrandSecond lam)) :
    0 ≤ cardSecond lam 0 0 ∧ 0 ≤ cardSecond lam 1 1 ∧ 0 ≤ cardSecond lam 2 2 ∧
      0 ≤ minor12 (cardSecond lam) ∧ 0 ≤ minor13 (cardSecond lam) ∧
      0 ≤ minor23 (cardSecond lam) ∧ 0 ≤ det3 (cardSecond lam) := by
  have hproper := card_proper_minors_of_second hmono hnn h12 h13 h23
  have hdetC := card_det_nonneg hmono hnn h13 h23 hdet
  rcases hproper with ⟨h0, h1, h2, h12c, h13c, h23c⟩
  exact ⟨h0, h1, h2, h12c, h13c, h23c, hdetC⟩

end QuantumInformationStructures.AbsolutePptSpectrum
