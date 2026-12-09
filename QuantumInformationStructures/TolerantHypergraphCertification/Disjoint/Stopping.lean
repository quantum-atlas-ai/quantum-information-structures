module

public import QuantumInformationStructures.TolerantHypergraphCertification.Disjoint.Protocol
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace HypergraphCert

noncomputable section

open Filter Topology
open scoped ENNReal

inductive Action (m : ℕ) (xs : List (Copy m)) : Type
  | stop (yes : Bool)
  | draw
  | measure {ls rs : List (Copy m)} (legal : Interleave xs ls rs)
  | coin (p : ℝ) (nonneg : 0 ≤ p) (le_one : p ≤ 1)

/-- A policy can depend on its entire classical observation history. The input
is the same under both hypotheses. A draw records a deterministic false token. -/
abbrev Policy (m : ℕ) := (xs : List (Copy m)) → List Bool → Action m xs

def Policy.truncate {m : ℕ} (π : Policy m) (fallback : Bool) :
    ℕ → (xs : List (Copy m)) → List Bool → Protocol m xs
  | 0, _, _ => .stop fallback
  | k + 1, xs, past =>
    match π xs past with
    | .stop b => .stop b
    | .draw => .draw (π.truncate fallback k (Copy.initial m :: xs) (false :: past))
    | .measure h => .measure h
        (π.truncate fallback k _ (true :: past)) (π.truncate fallback k _ (false :: past))
    | .coin p hp hq => .coin p hp hq
        (π.truncate fallback k xs (true :: past)) (π.truncate fallback k xs (false :: past))

abbrev Policy.cap {m : ℕ} (π : Policy m) (b : Bool) (k : ℕ) : Protocol m [] :=
  π.truncate b k [] []

/-- The terminal fallback verdict cannot change the truncated draw expectation. -/
theorem Policy.truncate_cost_eq {m : ℕ} (π : Policy m) (k : ℕ)
    (xs : List (Copy m)) (past : List Bool) :
    (π.truncate true k xs past).run.cost = (π.truncate false k xs past).run.cost := by
  induction k generalizing xs past with
  | zero => rfl
  | succ k ih =>
    cases h : π xs past <;> simp [Policy.truncate, h, Protocol.run, Decision.add, Decision.scale, ih]

/-- The truncated draw expectation grows monotonically with the depth limit. -/
theorem Policy.truncate_cost_mono {m : ℕ} (hm : 0 < m) (π : Policy m) (b : Bool)
    (k : ℕ) (xs : List (Copy m)) (past : List Bool) :
    (π.truncate b k xs past).run.cost ≤ (π.truncate b (k + 1) xs past).run.cost := by
  induction k generalizing xs past with
  | zero =>
    cases b <;> exact ((π.truncate _ 1 xs past).valid hm).cost_nonneg
  | succ k ih =>
    cases h : π xs past with
    | stop c => simp [Policy.truncate, h]
    | draw => simpa [Policy.truncate, h, Protocol.run] using ih (Copy.initial m :: xs) (false :: past)
    | measure legal =>
      simp only [Policy.truncate, h, Protocol.run, Decision.add]
      exact add_le_add (ih _ _) (ih _ _)
    | coin p hp hq =>
      simp only [Policy.truncate, h, Protocol.run, Decision.add, Decision.scale]
      exact add_le_add (mul_le_mul_of_nonneg_left (ih _ _) hp)
        (mul_le_mul_of_nonneg_left (ih _ _) (sub_nonneg.mpr hq))

/-- The expected draw count, allowing infinity. At depth k the only costs
charged are draws before the cut. These partial expectations increase with k. -/
def Policy.expectedCopies {m : ℕ} (π : Policy m) : ℝ≥0∞ :=
  ⨆ k : ℕ, ENNReal.ofReal (π.cap false k).run.cost

def Policy.StopsAlmostSurely {m : ℕ} (π : Policy m) : Prop :=
  Tendsto (fun k => (π.cap false k).run.y + (π.cap true k).run.ry) atTop (𝓝 1) ∧
  Tendsto (fun k => (π.cap false k).run.n + (π.cap true k).run.rn) atTop (𝓝 1)

/-- Success probabilities are limits of the genuine YES or NO stop events by
depth k. The fallback values exclude unhalted paths in the respective limits. -/
theorem stopping_copy_lower_bound {m : ℕ} (hm : 0 < m) (π : Policy m)
    (_halt : π.StopsAlmostSurely) {yes no : ℝ}
    (hy : Tendsto (fun k => (π.cap false k).run.y) atTop (𝓝 yes))
    (hn : Tendsto (fun k => (π.cap true k).run.rn) atTop (𝓝 no))
    (hy₂ : 2 / 3 ≤ yes) (hn₂ : 2 / 3 ≤ no) :
    ENNReal.ofReal (1175 * (m : ℝ) / 16) ≤ π.expectedCopies := by
  by_cases htop : π.expectedCopies = ⊤
  · rw [htop]
    exact le_top
  have hne : Tendsto (fun k => (π.cap false k).run.n) atTop (𝓝 (1 - no)) := by
    have h' := _halt.2.sub hn
    apply h'.congr'
    exact Filter.Eventually.of_forall (fun k => by ring)
  have hd := hy.sub hne
  have hg : (1 / 3 : ℝ) ≤ yes - (1 - no) := by linarith
  have hev : ∀ᶠ k in atTop, 0 < (π.cap false k).run.y - (π.cap false k).run.n :=
    hd.eventually_const_lt (by linarith)
  have hi : 2 * (yes - (1 - no)) ^ 2 ≤ rate m * π.expectedCopies.toReal := by
    apply le_of_tendsto ((hd.pow 2).const_mul 2)
    filter_upwards [hev] with k hk
    have hC : ENNReal.ofReal (π.cap false k).run.cost ≤ π.expectedCopies :=
      le_iSup (fun j : ℕ => ENNReal.ofReal (π.cap false j).run.cost) k
    have hc := ENNReal.toReal_mono htop hC
    rw [ENNReal.toReal_ofReal (((π.cap false k).valid hm).cost_nonneg)] at hc
    exact ((π.cap false k).gap_bound hm (sub_pos.mp hk).le).trans
      (mul_le_mul_of_nonneg_left hc (rate_pos hm).le)
  have hl := copy_lower_bound_of_gap hm hg hi
  rw [← ENNReal.ofReal_toReal htop]
  exact ENNReal.ofReal_le_ofReal hl

end
end HypergraphCert
