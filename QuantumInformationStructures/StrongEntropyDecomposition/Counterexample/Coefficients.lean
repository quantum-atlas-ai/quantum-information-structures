module

public import QuantumInformationStructures.StrongEntropyDecomposition.Counterexample.LogBlock
public import Mathlib.Tactic.FinCases

@[expose] public section

set_option autoImplicit false

open Filter Set
open scoped Topology BigOperators

namespace QuantumInformationStructures.StrongEntropyDecomposition.Counterexample

noncomputable section

abbrev Bit := Fin 2

structure Block where
  a : ℝ
  b : ℝ
  x : ℝ

def q : ℝ := 127 / 128

def joint : Bit → Bit → Block :=
  ![![⟨961/1024, 64/1024, -705/1024⟩, ⟨31/1024, 192/1024, -31/1024⟩],
    ![⟨31/1024, 192/1024, -31/1024⟩, ⟨1/1024, 576/1024, 767/1024⟩]]

def marginal : Bit → Block := ![⟨31/32, 1/4, -23/32⟩, ⟨1/32, 3/4, 23/32⟩]

def amount (p : Block) (t : ℝ) : ℝ := blockLoss q p.a p.b ((t*p.x)^2)

def leading (p : Block) : ℝ := coeff q p.a p.b * p.x^2

def G (t : ℝ) : ℝ := ∑ i : Bit, ∑ j : Bit, amount (joint i j) t

def U (t : ℝ) : ℝ := ∑ i : Bit, amount (marginal i) t

def N (t : ℝ) : ℝ := 2 * G t - 2 * U t

def J : ℝ := ∑ i : Bit, ∑ j : Bit, leading (joint i j)

def L : ℝ := ∑ i : Bit, leading (marginal i)

/-- A finite rational enclosure from the odd-power expansion of the logarithm. -/
private theorem log_interval (x r : ℝ) (hx₀ : 0 ≤ x) (hx₁ : x < 1)
    (hr : (1+x)/(1-x) = r) :
    let s := ∑ i ∈ Finset.range 6, x ^ (2*i+1) / (↑(2*i+1) : ℝ)
    2*s ≤ Real.log r ∧ Real.log r ≤ 2*(s + x^13/(1-x^2)) := by
  have h₀ := Real.sum_range_le_log_div hx₀ hx₁ 6
  have h₁ := Real.log_div_le_sum_range_add hx₀ hx₁ 6
  rw [hr] at h₀ h₁
  dsimp
  push_cast
  exact ⟨by linarith, by linarith⟩

/-- The five block ratios are reduced to inputs at most two before interval evaluation. -/
private theorem log_bounds :
    let l₀ := Real.log (64/961)
    let l₁ := Real.log (192/31)
    let l₂ := Real.log 576
    let l₃ := Real.log (8/31)
    let l₄ := Real.log 24
    (-270914/100000 < l₀ ∧ l₀ < -270908/100000) ∧
    (182350/100000 < l₁ ∧ l₁ < 182352/100000) ∧
    (635610/100000 < l₂ ∧ l₂ < 635613/100000) ∧
    (-135456/100000 < l₃ ∧ l₃ < -135453/100000) ∧
    (317805/100000 < l₄ ∧ l₄ < 317807/100000) := by
  have h₂ := log_interval (1/3) 2 (by norm_num) (by norm_num) (by norm_num)
  have h₀ := log_interval (63/1985) (1024/961) (by norm_num) (by norm_num) (by norm_num)
  have h₁ := log_interval (17/79) (48/31) (by norm_num) (by norm_num) (by norm_num)
  have h₃ := log_interval (1/17) (9/8) (by norm_num) (by norm_num) (by norm_num)
  have h₄ := log_interval (1/63) (32/31) (by norm_num) (by norm_num) (by norm_num)
  have h₅ := log_interval (1/5) (3/2) (by norm_num) (by norm_num) (by norm_num)
  norm_num [Finset.sum_range_succ] at h₂ h₀ h₁ h₃ h₄ h₅
  have e₀ : Real.log (64/961) = Real.log (1024/961) - 4 * Real.log 2 := by
    rw [show (64/961 : ℝ) = (1024/961)/(2^4) by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have e₁ : Real.log (192/31) = Real.log (48/31) + 2 * Real.log 2 := by
    rw [show (192/31 : ℝ) = (48/31)*(2^2) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have e₂ : Real.log 576 = Real.log (9/8) + 9 * Real.log 2 := by
    rw [show (576 : ℝ) = (9/8)*(2^9) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have e₃ : Real.log (8/31) = Real.log (32/31) - 2 * Real.log 2 := by
    rw [show (8/31 : ℝ) = (32/31)/(2^2) by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have e₄ : Real.log 24 = Real.log (3/2) + 4 * Real.log 2 := by
    rw [show (24 : ℝ) = (3/2)*(2^4) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rcases h₂ with ⟨h₂l, h₂u⟩
  rcases h₀ with ⟨h₀l, h₀u⟩
  rcases h₁ with ⟨h₁l, h₁u⟩
  rcases h₃ with ⟨h₃l, h₃u⟩
  rcases h₄ with ⟨h₄l, h₄u⟩
  rcases h₅ with ⟨h₅l, h₅u⟩
  dsimp
  rw [e₀, e₁, e₂, e₃, e₄]
  repeat' constructor
  all_goals linarith

/-- Rational bounds for the actual joint and marginal leading coefficients. -/
theorem coefficient_bounds :
    20546/10000 < J ∧ J < 20547/10000 ∧ 12193/10000 < L ∧ L < 12195/10000 := by
  rcases log_bounds with ⟨⟨h₀l,h₀u⟩,⟨h₁l,h₁u⟩,⟨h₂l,h₂u⟩,⟨h₃l,h₃u⟩,h₄l,h₄u⟩
  have hlog (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
      Real.log b - Real.log a = Real.log (b/a) := (Real.log_div hb ha).symm
  simp only [J, L, Fin.sum_univ_two]
  norm_num [leading, coeff, logSlope, q, joint, marginal, hlog]
  repeat' constructor
  all_goals linarith

/-- The joint denominator has a strictly positive limiting coefficient. -/
theorem J_pos : 0 < J := lt_trans (by norm_num) coefficient_bounds.1

/-- The limiting ratio lies strictly inside the certified rational interval. -/
theorem limit_ratio_bounds : 13/16 < 2 - 2*L/J ∧ 2 - 2*L/J < 409/500 := by
  rcases coefficient_bounds with ⟨hJ₀,hJ₁,hL₀,hL₁⟩
  constructor
  · rw [lt_sub_iff_add_lt, ← lt_sub_iff_add_lt', div_lt_iff₀ J_pos]
    linarith
  · rw [sub_lt_iff_lt_add, ← sub_lt_iff_lt_add', lt_div_iff₀ J_pos]
    linarith

/-- The joint conditional entropy divided by the squared coupling tends to `J`. -/
theorem G_scaled_tendsto :
    Tendsto (fun t : ℝ => G t / t^2) (𝓝[>] 0) (𝓝 J) := by
  have h (i j : Bit) : Tendsto (fun t : ℝ => amount (joint i j) t / t^2)
      (𝓝[>] 0) (𝓝 (leading (joint i j))) := by
    apply scaled_blockLoss_tendsto
    all_goals fin_cases i <;> fin_cases j <;> norm_num [joint]
  simp only [G, J, Fin.sum_univ_two, add_div]
  exact ((h 0 0).add (h 0 1)).add ((h 1 0).add (h 1 1))

/-- Each marginal conditional entropy divided by the squared coupling tends to `L`. -/
theorem U_scaled_tendsto :
    Tendsto (fun t : ℝ => U t / t^2) (𝓝[>] 0) (𝓝 L) := by
  have h (i : Bit) : Tendsto (fun t : ℝ => amount (marginal i) t / t^2)
      (𝓝[>] 0) (𝓝 (leading (marginal i))) := by
    apply scaled_blockLoss_tendsto
    all_goals fin_cases i <;> norm_num [marginal]
  simp only [U, L, Fin.sum_univ_two, add_div]
  exact (h 0).add (h 1)

/-- The conditional denominator is positive for all sufficiently small positive parameters. -/
theorem eventually_G_pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < G t := by
  filter_upwards [G_scaled_tendsto.eventually (eventually_gt_nhds J_pos),
    self_mem_nhdsWithin] with t hG ht
  have ht' : 0 < t := ht
  exact (div_pos_iff_of_pos_right (sq_pos_of_pos ht')).mp hG

/-- The ratio uses the actual conditional denominator, which vanishes at the base point. -/
theorem ratio_tendsto : Tendsto (fun t : ℝ => N t / G t) (𝓝[>] 0) (𝓝 (2 - 2*L/J)) := by
  have h := ((tendsto_const_nhds (x := (2 : ℝ))).sub
    ((U_scaled_tendsto.const_mul 2).div G_scaled_tendsto J_pos.ne'))
  refine h.congr' ?_
  filter_upwards [eventually_G_pos, self_mem_nhdsWithin] with t hG ht
  have ht' : 0 < t := ht
  dsimp [N]
  field_simp [hG.ne', ht'.ne']

/-- Both strict rational bounds hold on a punctured right neighbourhood. -/
theorem eventually_strict_ratio :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < G t ∧ 13/16 < N t / G t ∧ N t / G t < 409/500 :=
  eventually_G_pos.and ((ratio_tendsto.eventually (eventually_gt_nhds limit_ratio_bounds.1)).and
    (ratio_tendsto.eventually (eventually_lt_nhds limit_ratio_bounds.2)))

end

end QuantumInformationStructures.StrongEntropyDecomposition.Counterexample
