module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NoncommRing

/-!

# The dyadic witness and the finite-precision error ledger for S107.
-/

@[expose] public section

namespace QuantumInformationStructures.JointControlRobustnessComplexity

open scoped BigOperators

/-- Squared Euclidean norm of a shared perturbation. -/
def normSq {m : ℕ} (x : Fin m → ℝ) : ℝ := ∑ i, x i ^ 2

/-- The signed integer obtained by rounding towards zero at binary precision b. -/
noncomputable def truncate (b : ℕ) (x : ℝ) : ℤ :=
  if 0 ≤ x then ⌊(2 : ℝ)^b * x⌋ else -⌊(2 : ℝ)^b * (-x)⌋

/-- Read one coordinate of the signed integer certificate as a dyadic real. -/
noncomputable def decode (b : ℕ) (u : ℤ) : ℝ := (u : ℝ) / (2 : ℝ)^b

/-- Nonnegative floor rounding remains nonnegative, contracts, and misses by at most one unit. -/
private theorem floor_unit (s : ℝ) (hs : 0 < s) (x : ℝ) (hx : 0 ≤ x) :
    let y := (⌊s*x⌋ : ℝ) / s
    0 ≤ y ∧ y ≤ x ∧ x-y ≤ 1/s := by
  dsimp
  have h₀ : (0 : ℤ) ≤ ⌊s*x⌋ := Int.le_floor.mpr (by simpa using mul_nonneg hs.le hx)
  have h₁ := Int.floor_le (s*x)
  have h₂ := Int.lt_floor_add_one (s*x)
  refine ⟨div_nonneg (by exact_mod_cast h₀) hs.le, ?_, ?_⟩
  · exact (div_le_iff₀ hs).2 (by simpa [mul_comm] using h₁)
  · apply (le_div_iff₀ hs).2
    rw [sub_mul, div_mul_cancel₀ _ hs.ne']
    nlinarith

/-- Rounding towards zero contracts each coordinate in absolute value. -/
theorem truncation_bounds (b : ℕ) (x : ℝ) :
    |decode b (truncate b x)| ≤ |x| ∧
      |decode b (truncate b x) - x| ≤ 1/(2 : ℝ)^b := by
  unfold decode truncate
  by_cases hx : 0 ≤ x
  · rw [ite_eq_left hx]
    have h := floor_unit ((2 : ℝ)^b) (by positivity) x hx
    rw [abs_of_nonneg h.1, abs_of_nonneg hx, abs_of_nonpos (sub_nonpos.mpr h.2.1)]
    exact ⟨h.2.1, by linarith [h.2.2]⟩
  · rw [ite_eq_right hx, Int.cast_neg, neg_div, abs_neg, abs_of_neg (lt_of_not_ge hx)]
    have h := floor_unit ((2 : ℝ)^b) (by positivity) (-x) (by linarith)
    rw [abs_of_nonneg h.1, abs_of_nonneg (by linarith [h.2.1] :
      0 ≤ -((⌊2 ^ b * -x⌋ : ℝ) / 2 ^ b) - x)]
    exact ⟨h.2.1, by linarith [h.2.2]⟩

/-- The real squared ball check for the dyadic point is an integer inequality. -/
theorem rational_ball_check {m b : ℕ} (u : Fin m → ℤ) (p q : ℤ) (hq : 0 < q) :
    normSq (fun i => decode b (u i)) ≤ ((p : ℝ)/(q : ℝ))^2 ↔
      q^2 * (∑ i, u i ^ 2) ≤ p^2 * (2 : ℤ)^(2*b) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hq2 : (0 : ℝ) < (q : ℝ)^2 := by positivity
  have hb : (0 : ℝ) < ((2 : ℝ)^b)^2 := by positivity
  simp only [normSq, decode, div_pow, ← Finset.sum_div]
  rw [div_le_div_iff₀ hb hq2, ← pow_mul, mul_comm b 2, mul_comm _ ((q : ℝ)^2)]
  exact_mod_cast (Iff.rfl : (q^2 * ∑ i, u i ^ 2 ≤ p^2 * (2 : ℤ)^(2*b)) ↔ _)

/-- The dyadic witness preserves the ball and uses at most b+1 magnitude bits per coordinate. -/
theorem shared_dyadic_rounding {m : ℕ} (b : ℕ) (x : Fin m → ℝ) (r : ℝ)
    (hr₀ : 0 ≤ r) (hr : r ≤ 1) (hx : normSq x ≤ r^2) :
    ∃ u : Fin m → ℤ,
      normSq (fun i => decode b (u i)) ≤ r^2 ∧
      (∀ i, (u i).natAbs < 2^(b+1)) ∧
      (∑ i, |decode b (u i) - x i|) ≤ (m : ℝ)/(2 : ℝ)^b := by
  refine ⟨fun i => truncate b (x i), ?_, ?_, ?_⟩
  · apply le_trans _ hx
    unfold normSq
    apply Finset.sum_le_sum
    intro i _
    have h := (truncation_bounds b (x i)).1
    calc
      (decode b (truncate b (x i)))^2 = |decode b (truncate b (x i))|^2 := (sq_abs _).symm
      _ ≤ |x i|^2 := by gcongr
      _ = (x i)^2 := sq_abs _
  · intro i
    change (truncate b (x i)).natAbs < 2^(b+1)
    have hcoord : (x i)^2 ≤ r^2 := by
      apply le_trans _ hx
      unfold normSq
      exact Finset.single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    have h : |x i| ≤ 1 := by
      nlinarith [sq_abs (x i), abs_nonneg (x i), mul_nonneg hr₀ (sub_nonneg.mpr hr)]
    have hh := (truncation_bounds b (x i)).1.trans h
    simp only [decode, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ)^b),
      ← Int.cast_abs, ← Nat.cast_natAbs] at hh
    have hm : ((truncate b (x i)).natAbs : ℝ) ≤ (2 : ℝ)^b := by
      have hh' := (div_le_iff₀ (by positivity : (0 : ℝ) < 2^b)).1 hh
      simpa using hh'
    have hu : (truncate b (x i)).natAbs ≤ 2^b := by exact_mod_cast hm
    rw [pow_succ]
    have : 0 < (2 : ℕ)^b := by positivity
    omega
  · calc
      _ ≤ ∑ _i : Fin m, 1/(2 : ℝ)^b :=
        Finset.sum_le_sum (fun i _ => (truncation_bounds b (x i)).2)
      _ = _ := by simp [div_eq_mul_inv]

/-- A Lipschitz shared objective retains at least three quarters of the UNSAFE margin. -/
theorem dyadic_unsafe_witness_at {m : ℕ} (F : (Fin m → ℝ) → ℝ)
    (r T f γ : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (hT : 0 ≤ T)
    (b : ℕ) (hprec : T*(m : ℝ)/(2 : ℝ)^b ≤ γ/4)
    (hLip : ∀ x y, normSq x ≤ r^2 → normSq y ≤ r^2 →
      |F y - F x| ≤ T * (∑ i, |y i - x i|))
    (hbad : ∃ x, normSq x ≤ r^2 ∧ F x ≤ f-γ) :
    ∃ u : Fin m → ℤ,
      normSq (fun i => decode b (u i)) ≤ r^2 ∧
      (∀ i, (u i).natAbs < 2^(b+1)) ∧ F (fun i => decode b (u i)) ≤ f-3*γ/4 := by
  obtain ⟨x, hx, hf⟩ := hbad
  obtain ⟨u, hy, hu, he⟩ := shared_dyadic_rounding b x r hr₀ hr₁ hx
  refine ⟨u, hy, hu, ?_⟩
  have h := hLip x (fun i => decode b (u i)) hx hy
  have hle := (le_abs_self _).trans (h.trans (mul_le_mul_of_nonneg_left he hT))
  rw [← mul_div_assoc] at hle
  linarith

/-- Choose a sufficient binary precision for any strictly positive promise margin. -/
theorem dyadic_unsafe_witness {m : ℕ} (F : (Fin m → ℝ) → ℝ)
    (r T f γ : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (hT : 0 ≤ T) (hγ : 0 < γ)
    (hLip : ∀ x y, normSq x ≤ r^2 → normSq y ≤ r^2 →
      |F y - F x| ≤ T * (∑ i, |y i - x i|))
    (hbad : ∃ x, normSq x ≤ r^2 ∧ F x ≤ f-γ) :
    ∃ (b : ℕ) (u : Fin m → ℤ), T*(m : ℝ)/(2 : ℝ)^b ≤ γ/4 ∧
      normSq (fun i => decode b (u i)) ≤ r^2 ∧
      (∀ i, (u i).natAbs < 2^(b+1)) ∧ F (fun i => decode b (u i)) ≤ f-3*γ/4 := by
  obtain ⟨b, hb⟩ := pow_unbounded_of_one_lt (4*T*(m : ℝ)/γ) (by norm_num : (1 : ℝ) < 2)
  have hprec : T*(m : ℝ)/(2 : ℝ)^b ≤ γ/4 := by
    have hb' := (div_lt_iff₀ hγ).1 hb
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ)^b)).2
    nlinarith
  obtain ⟨u, hu, hb, hf⟩ := dyadic_unsafe_witness_at F r T f γ hr₀ hr₁ hT b hprec hLip hbad
  exact ⟨b, u, hprec, hu, hb, hf⟩

/-- Given the declared bit-length bounds on the fields, b = 4N+2 suffices.
The precision depends on the bit length of the segment duration. -/
theorem precision_from_input_bits (N K m : ℕ) (Δ γ : ℝ)
    (hK : K ≤ 2^N) (hm : m ≤ 2^N) (hΔ₀ : 0 ≤ Δ) (hΔ : Δ ≤ (2 : ℝ)^N)
    (hγ : 1/(2 : ℝ)^N ≤ γ) :
    (K : ℝ)*Δ*(m : ℝ)/(2 : ℝ)^(4*N+2) ≤ γ/4 := by
  have hK' : (K : ℝ) ≤ (2 : ℝ)^N := by exact_mod_cast hK
  have hm' : (m : ℝ) ≤ (2 : ℝ)^N := by exact_mod_cast hm
  calc
    _ ≤ (2 : ℝ)^N*(2 : ℝ)^N*(2 : ℝ)^N/(2 : ℝ)^(4*N+2) := by gcongr
    _ = (1/(2 : ℝ)^N)/4 := by
      rw [pow_add, mul_comm 4 N, pow_mul]
      norm_num
      field_simp
    _ ≤ _ := by gcongr

/-- The magnitude of either component of a Gaussian dot product is at most
twice the dimension times the two component bounds. -/
theorem guarded_dot_product {D : ℕ} (a b c d : Fin D → ℤ) (B C : ℤ)
    (hB : 0 ≤ B)
    (ha : ∀ j, |a j| ≤ B) (hb : ∀ j, |b j| ≤ B)
    (hc : ∀ j, |c j| ≤ C) (hd : ∀ j, |d j| ≤ C) :
    |∑ j, (a j*c j-b j*d j)| ≤ 2*(D : ℤ)*B*C ∧
    |∑ j, (a j*d j+b j*c j)| ≤ 2*(D : ℤ)*B*C := by
  have h (f : Fin D → ℤ) (hf : ∀ j, |f j| ≤ 2*B*C) :
      |∑ j, f j| ≤ 2*(D : ℤ)*B*C := by
    calc
      _ ≤ ∑ j, |f j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin D, 2*B*C := Finset.sum_le_sum (fun j _ => hf j)
      _ = _ := by simp; ring
  constructor
  · apply h
    intro j
    have hp : |a j*c j| ≤ B*C := by
      rw [abs_mul]
      exact mul_le_mul (ha j) (hc j) (abs_nonneg _) hB
    have hq : |b j*d j| ≤ B*C := by
      rw [abs_mul]
      exact mul_le_mul (hb j) (hd j) (abs_nonneg _) hB
    have ht := abs_add_le (a j*c j) (-(b j*d j))
    rw [← sub_eq_add_neg, abs_neg] at ht
    linarith
  · apply h
    intro j
    have hp : |a j*d j| ≤ B*C := by
      rw [abs_mul]
      exact mul_le_mul (ha j) (hd j) (abs_nonneg _) hB
    have hq : |b j*c j| ≤ B*C := by
      rw [abs_mul]
      exact mul_le_mul (hb j) (hc j) (abs_nonneg _) hB
    linarith [abs_add_le (a j*d j) (b j*c j)]

/-- The numerical acceptance cutoff separates the two promises with a quarter-margin evaluator. -/
theorem approximate_threshold (trueValue approx f γ : ℝ)
    (hγ : 0 < γ) (herr : |approx - trueValue| ≤ γ/4) :
    (trueValue ≤ f-3*γ/4 → approx ≤ f-γ/2) ∧
    (f+γ ≤ trueValue → f < approx) := by
  have h := abs_le.mp herr
  constructor <;> intro hf <;> linarith [h.1, h.2]

/-- The fully real scalar check agrees with the squared-modulus check for a positive cutoff. -/
theorem square_threshold (z f : ℝ) (hz : 0 ≤ z) (hf : 0 ≤ f) : z ≤ f ↔ z^2 ≤ f^2 := by
  constructor <;> intro h <;> nlinarith

/-- Binary rounding over a unit-norm exact square incurs the S107 factor-three recurrence. -/
theorem square_error_step {R : Type*} [NormedRing R] (x v next : R) (ρ : ℝ)
    (hv : ‖v‖ ≤ 1) (hx : ‖x-v‖ ≤ 1) (hr : ‖next-x*x‖ ≤ ρ) :
    ‖next-v*v‖ ≤ 3*‖x-v‖ + ρ := by
  have hnv : ‖x‖ ≤ ‖x-v‖ + ‖v‖ := by
    simpa using norm_add_le (x-v) v
  have hdiff : x*x - v*v = (x-v)*x+v*(x-v) := by noncomm_ring
  have hxbound : ‖x‖ ≤ 2 := by linarith
  calc
    ‖next-v*v‖ ≤ ‖next-x*x‖+‖x*x-v*v‖ := by
      simpa using norm_add_le (next-x*x) (x*x-v*v)
    _ ≤ ρ + (‖(x-v)*x‖ + ‖v*(x-v)‖) := by
      rw [hdiff]
      exact add_le_add hr (norm_add_le _ _)
    _ ≤ ρ + (‖x-v‖*‖x‖ + ‖v‖*‖x-v‖) := by
      gcongr <;> exact norm_mul_le _ _
    _ ≤ 3*‖x-v‖ + ρ := by
      nlinarith [mul_le_mul_of_nonneg_left hxbound (norm_nonneg (x-v)),
        mul_le_mul_of_nonneg_right hv (norm_nonneg (x-v))]

/-- Every rounded squaring stage preserves the norm guard and fits the prescribed final budget. -/
theorem scaling_squaring_error {R : Type*} [NormedRing R] (X V : ℕ → R)
    (s : ℕ) (ρ ε : ℝ) (hρ : 0 ≤ ρ) (hε : ε < 1)
    (hbudget : 2 * (3 : ℝ)^s * ρ ≤ ε)
    (hinit : ‖X 0 - V 0‖ ≤ ρ) (hV : ∀ j, ‖V j‖ ≤ 1)
    (hVs : ∀ j, V (j+1) = V j * V j)
    (hround : ∀ j < s, ‖X (j+1) - X j * X j‖ ≤ ρ) :
    ∀ j ≤ s, ‖X j - V j‖ ≤ ε ∧ ‖X j‖ < 2 := by
  have hgeo : ∀ j ≤ s, (3 : ℝ)^j ≤ (3 : ℝ)^s :=
    fun _ hj => pow_le_pow_right₀ (by norm_num) hj
  have hcap : ∀ j ≤ s, ((3 : ℝ)^(j+1)-1)/2 * ρ ≤ ε := by
    intro j hj
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right (hgeo j hj) hρ, mul_nonneg (by positivity : 0 ≤ (3 : ℝ)^j) hρ]
  have hind : ∀ j ≤ s, ‖X j - V j‖ ≤ ((3 : ℝ)^(j+1)-1)/2 * ρ := by
    intro j
    induction j with
    | zero => intro _; norm_num; exact hinit
    | succ j ih =>
      intro hj
      have hk : j ≤ s := by omega
      have ht := (ih hk).trans (hcap j hk)
      rw [hVs j]
      have he := square_error_step (X j) (V j) (X (j+1)) ρ (hV j)
        (ht.trans hε.le) (hround j (by omega))
      rw [pow_succ]
      linarith [ih hk]
  intro j hj
  have hj' := (hind j hj).trans (hcap j hj)
  have hn : ‖X j‖ ≤ ‖X j - V j‖ + ‖V j‖ := by
    simpa using norm_add_le (X j - V j) (V j)
  exact ⟨hj', by linarith [hV j]⟩

/-- Ordered multiplication left-multiplies the next segment onto the current product. -/
def leftProduct {R : Type*} [Monoid R] (A : ℕ → R) : ℕ → R
  | 0 => 1
  | j+1 => A j * leftProduct A j

/-- The error of the ordered noncommutative product is at most twice the sum of segment budgets. -/
theorem left_product_error {R : Type*} [NormedRing R] [NormOneClass R] (X V : ℕ → R)
    (K : ℕ) (ε : ℝ) (hε : 0 ≤ ε) (hbudget : 2*(K : ℝ)*ε ≤ 1)
    (hV : ∀ j < K, ‖V j‖ ≤ 1) (hX : ∀ j < K, ‖X j-V j‖ ≤ ε) :
    ‖leftProduct X K - leftProduct V K‖ ≤ 2*(K : ℝ)*ε := by
  have hExact : ∀ j ≤ K, ‖leftProduct V j‖ ≤ 1 := by
    intro j
    induction j with
    | zero => simp [leftProduct]
    | succ j ih =>
      intro hj
      rw [leftProduct]
      exact (norm_mul_le _ _).trans (by
        simpa using mul_le_mul (hV j (by omega)) (ih (by omega)) (norm_nonneg _) zero_le_one)
  suffices h : ∀ j ≤ K, ‖leftProduct X j - leftProduct V j‖ ≤ 2*(j : ℝ)*ε by
    exact h K le_rfl
  intro j
  induction j with
  | zero => simp [leftProduct]
  | succ j ih =>
    intro hj
    have hk : j < K := by omega
    have hprev := ih hk.le
    have hex := hExact j hk.le
    have hxnorm : ‖X j‖ ≤ 1+ε := by
      have h := norm_add_le (X j-V j) (V j)
      rw [sub_add_cancel] at h
      linarith [hX j hk, hV j hk]
    have hn : (j : ℝ) ≤ K := by exact_mod_cast hk.le
    have hsmall : 2*(j : ℝ)*ε ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hn) hε]
    rw [leftProduct, leftProduct, Nat.cast_succ]
    have hdiff : X j * leftProduct X j - V j * leftProduct V j =
        X j * (leftProduct X j - leftProduct V j) + (X j-V j) * leftProduct V j := by
      noncomm_ring
    rw [hdiff]
    calc
      _ ≤ ‖X j * (leftProduct X j-leftProduct V j)‖ + ‖(X j-V j)*leftProduct V j‖ :=
        norm_add_le _ _
      _ ≤ ‖X j‖ * ‖leftProduct X j-leftProduct V j‖ + ‖X j-V j‖ * ‖leftProduct V j‖ :=
        add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ (1+ε) * (2*(j : ℝ)*ε) + ε * 1 := by
        gcongr
        exact hX j hk
      _ ≤ 2*((j : ℝ)+1)*ε := by
        nlinarith [mul_le_mul_of_nonneg_right hsmall hε]

end QuantumInformationStructures.JointControlRobustnessComplexity
