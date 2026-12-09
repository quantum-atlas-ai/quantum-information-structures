module

public import QuantumInformationStructures.AbsolutePptSpectrum.BoundaryCertificate
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!

# A zero eigenvalue forces the Gurvits–Barnum sphere

If a nonincreasing nonnegative spectrum sums to one and the leading principal
minor of `hildebrandSecond` is nonnegative, then `λ₉ = 0` forces
`λ₁ = ⋯ = λ₈ = 1/8`. The squared norm is exactly `1/8`, so the spectrum is not
strictly outside the Gurvits–Barnum ball. This module does not formalize
absolute PPT, absolute separability, or an entanglement witness.
-/

@[expose] public section

namespace QuantumInformationStructures.AbsolutePptSpectrum

theorem hildebrandSecond_minor12 (lam : Fin 9 → ℚ) :
    minor12 (hildebrandSecond lam) =
      4 * lam 8 * lam 5 - (lam 7 - lam 0) ^ 2 := by
  simp [minor12, hildebrandSecond]
  ring

theorem zero_tail_on_sphere {lam : Fin 9 → ℚ}
    (hmono : ∀ i j : Fin 9, i ≤ j → lam j ≤ lam i)
    (hsum : ∑ i : Fin 9, lam i = 1) (h8 : lam 8 = 0)
    (h12 : 0 ≤ minor12 (hildebrandSecond lam)) :
    lam 0 = 1 / 8 ∧ lam 1 = 1 / 8 ∧ lam 2 = 1 / 8 ∧ lam 3 = 1 / 8 ∧
      lam 4 = 1 / 8 ∧ lam 5 = 1 / 8 ∧ lam 6 = 1 / 8 ∧ lam 7 = 1 / 8 ∧
      ∑ i : Fin 9, lam i ^ 2 = 1 / 8 := by
  have hminor := hildebrandSecond_minor12 lam
  have hsq : (lam 0 - lam 7) ^ 2 ≤ 0 := by
    have hsym : (lam 7 - lam 0) ^ 2 = (lam 0 - lam 7) ^ 2 := by ring
    rw [hminor, h8, hsym] at h12
    have hneg : 0 ≤ -((lam 0 - lam 7) ^ 2) := by simpa using h12
    linarith
  have hflat : lam 0 = lam 7 := by
    have h0 : (lam 0 - lam 7) ^ 2 = 0 := le_antisymm hsq (sq_nonneg _)
    have := (sq_eq_zero_iff).mp h0
    linarith
  have h1 : lam 1 = lam 0 := by
    have ha := hmono 0 1 (by simp)
    have hb := hmono 1 7 (by simp)
    linarith
  have h2 : lam 2 = lam 0 := by
    have ha := hmono 0 2 (by simp)
    have hb := hmono 2 7 (by simp)
    linarith
  have h3 : lam 3 = lam 0 := by
    have ha := hmono 0 3 (by simp)
    have hb := hmono 3 7 (by simp)
    linarith
  have h4 : lam 4 = lam 0 := by
    have ha := hmono 0 4 (by simp)
    have hb := hmono 4 7 (by simp)
    linarith
  have h5 : lam 5 = lam 0 := by
    have ha := hmono 0 5 (by simp)
    have hb := hmono 5 7 (by simp)
    linarith
  have h6 : lam 6 = lam 0 := by
    have ha := hmono 0 6 (by simp)
    have hb := hmono 6 7 (by simp)
    linarith
  have h7 : lam 7 = lam 0 := by linarith
  have height : 8 * lam 0 = 1 := by
    rw [sum_fin9] at hsum
    linarith
  have hhead : lam 0 = 1 / 8 := by linarith
  have hss : ∑ i : Fin 9, lam i ^ 2 = 1 / 8 := by
    rw [sum_fin9, h1, h2, h3, h4, h5, h6, h7, h8, hhead]
    norm_num
  exact ⟨hhead, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, hss⟩

end QuantumInformationStructures.AbsolutePptSpectrum
