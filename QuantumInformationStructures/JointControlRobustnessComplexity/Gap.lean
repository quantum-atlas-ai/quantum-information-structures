module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!

# Formal core of S107 for the four-vertex star and path.
-/

@[expose] public section

namespace QuantumInformationStructures.JointControlRobustnessComplexity

open scoped Matrix.Norms.Operator

/-- A function with nonnegative derivative on the positive half line is at least its value at zero. -/
private theorem from_derivative {f g : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (g x) x)
    (hg : ∀ x ≥ 0, 0 ≤ g x) {x : ℝ} (hx : 0 ≤ x) : f 0 ≤ f x := by
  have hm : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_iff_continuousAt.mpr fun y => (hd y).continuousAt).continuousOn
    · exact fun y _ => (hd y).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [(hd y).deriv]
      exact hg y (interior_subset hy)
  exact hm (by simp) hx hx

/-- Cosine lies below its quartic truncation on the real line. -/
theorem cos_le_quartic (x : ℝ) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have hp : ∀ t ≥ 0, 0 ≤ -t + t ^ 3 / 6 + Real.sin t := by
    intro t ht
    linarith [Real.sin_ge_sub_cube ht]
  have h : ∀ t ≥ 0, Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
    intro t ht
    have hd (y : ℝ) : HasDerivAt (fun z : ℝ => 1 - z ^ 2 / 2 + z ^ 4 / 24 - Real.cos z)
        (-y + y ^ 3 / 6 + Real.sin y) y := by
      convert (((hasDerivAt_const y (1 : ℝ)).sub
        ((hasDerivAt_id y).pow 2 |>.div_const 2)).add
        ((hasDerivAt_id y).pow 4 |>.div_const 24)).sub (Real.hasDerivAt_cos y) using 1
      · funext z
        rfl
      · simp only [id_eq]
        ring
    have hh := from_derivative hd hp ht
    simp only [Real.cos_zero, zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 4 ≠ 0),
      zero_div, sub_zero, add_zero, sub_self] at hh
    linarith
  rcases le_total 0 x with hx | hx
  · exact h x hx
  · simpa only [Real.cos_neg, (by decide : Even 2).neg_pow, (by decide : Even 4).neg_pow]
      using h (-x) (neg_nonneg.mpr hx)

/-- Cosine lies above its sextic truncation on the real line. -/
theorem sextic_le_cos (x : ℝ) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  have hd₁ (y : ℝ) : HasDerivAt
      (fun z : ℝ => -Real.sin z + z - z ^ 3 / 6 + z ^ 5 / 120)
      (-Real.cos y + 1 - y ^ 2 / 2 + y ^ 4 / 24) y := by
    convert ((((Real.hasDerivAt_sin y).neg.add (hasDerivAt_id y)).sub
      ((hasDerivAt_id y).pow 3 |>.div_const 6)).add
      ((hasDerivAt_id y).pow 5 |>.div_const 120)) using 1
    · funext z
      rfl
    · simp only [id_eq]
      ring
  have hp : ∀ t ≥ 0, 0 ≤ -Real.sin t + t - t ^ 3 / 6 + t ^ 5 / 120 := by
    intro t ht
    have h := from_derivative hd₁ (fun y _ => by linarith [cos_le_quartic y]) ht
    simpa using h
  have h : ∀ t ≥ 0, 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 ≤ Real.cos t := by
    intro t ht
    have hd₂ (y : ℝ) : HasDerivAt
        (fun z : ℝ => Real.cos z - (1 - z ^ 2 / 2 + z ^ 4 / 24 - z ^ 6 / 720))
        (-Real.sin y + y - y ^ 3 / 6 + y ^ 5 / 120) y := by
      convert (Real.hasDerivAt_cos y).sub
        ((((hasDerivAt_const y (1 : ℝ)).sub
        ((hasDerivAt_id y).pow 2 |>.div_const 2)).add
        ((hasDerivAt_id y).pow 4 |>.div_const 24)).sub
        ((hasDerivAt_id y).pow 6 |>.div_const 720)) using 1
      · funext z
        rfl
      · simp only [id_eq]
        ring
    have hh := from_derivative hd₂ hp ht
    simp at hh
    linarith
  rcases le_total 0 x with hx | hx
  · exact h x hx
  · simpa only [Real.cos_neg, (by decide : Even 2).neg_pow, (by decide : Even 4).neg_pow,
      (by decide : Even 6).neg_pow] using h (-x) (neg_nonneg.mpr hx)

/-- The two four-vertex graphs with three edges. -/
inductive FourGraph
  | star
  | path
  deriving DecidableEq

/-- One phase from each sign pair. Edge pairs use sums and differences. The remaining
pairs use single vertices with the multiplicities required by the degree deficit. -/
def phaseReps {R : Type*} [Add R] [Sub R] (g : FourGraph) (a b c d : R) : List R :=
  match g with
  | .star => [a+b, a-b, a+c, a-c, a+d, a-d, b,b,b,b, c,c,c,c, d,d,d,d]
  | .path => [a+b, a-b, b+c, b-c, c+d, c-d, a,a,a,a, b,b, c,c, d,d,d,d]

/-- Both real phases of each conjugate pair. -/
def pairedPhases {R : Type*} [Neg R] (l : List R) : List R := l.flatMap (fun x => [x, -x])

/-- The diagonal skew-Hermitian generator at unit segment duration. -/
def generator (l : List ℝ) :
    Matrix (Fin (pairedPhases l).length) (Fin (pairedPhases l).length) ℂ :=
  Matrix.diagonal fun i => -((pairedPhases l).get i : ℂ) * Complex.I

/-- The normalized amplitude of the identity-target trace of the single-segment gate. -/
noncomputable def traceAmplitude (l : List ℝ) : ℝ :=
  ‖Matrix.trace (NormedSpace.exp (generator l))‖ / (pairedPhases l).length

/-- Normalize the real cosine sum by the number of representatives. -/
noncomputable def cosineAverage (l : List ℝ) : ℝ :=
  (l.map Real.cos).sum / l.length

/-- Conjugate exponential phases add to twice the real cosine. -/
private theorem paired_exp_sum (l : List ℝ) :
    ((pairedPhases l).map (fun x : ℝ => Complex.exp (-((x : ℂ)) * Complex.I))).sum =
      2 * (((l.map Real.cos).sum : ℝ) : ℂ) := by
  induction l with
  | nil => simp [pairedPhases]
  | cons x l ih =>
    simp only [pairedPhases, List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at ih ⊢
    rw [ih, Complex.ofReal_neg, neg_neg, add_comm (Complex.exp (-↑x * Complex.I))
      (Complex.exp (↑x * Complex.I)), ← Complex.two_cos, ← Complex.ofReal_cos,
      Complex.ofReal_add, mul_add]

/-- Pairing produces twice as many physical phases as representatives. -/
private theorem paired_length (l : List ℝ) :
    (pairedPhases l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [pairedPhases, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    omega

/-- On nonnegative cosine inputs the trace modulus is the real cosine average. -/
theorem traceAmplitude_eq_cosineAverage (l : List ℝ)
    (hn : ∀ x ∈ l, 0 ≤ Real.cos x) :
    traceAmplitude l = cosineAverage l := by
  have hsum : 0 ≤ (l.map Real.cos).sum := by
    apply List.sum_nonneg
    simpa using hn
  unfold traceAmplitude generator cosineAverage
  rw [Matrix.exp_diagonal, Matrix.trace_diagonal, Pi.exp_def, ← List.sum_ofFn]
  change ‖(List.ofFn fun i => NormedSpace.exp
    (-((pairedPhases l)[i.val] : ℂ) * Complex.I)).sum‖ / _ = _
  rw [← Complex.exp_eq_exp_ℂ, List.ofFn_getElem_eq_map (pairedPhases l)
    (fun x : ℝ => Complex.exp (-(x : ℂ) * Complex.I)), paired_exp_sum, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hsum, paired_length]
  push_cast
  norm_num
  ring

/-- Squared norm in the shared four-dimensional perturbation ball. -/
def squareNorm (a b c d : ℝ) : ℝ := a^2 + b^2 + c^2 + d^2

/-- Bounding the masses of every edge controls every row of the phase list. -/
private theorem phase_sq_bound (g : FourGraph) (a b c d x q : ℝ)
    (hq : 0 ≤ q) (ha : a^2 ≤ q) (hb : b^2 ≤ q) (hc : c^2 ≤ q) (hd : d^2 ≤ q)
    (hab : a^2+b^2 ≤ q) (hac : a^2+c^2 ≤ q) (had : a^2+d^2 ≤ q)
    (hbc : b^2+c^2 ≤ q) (hcd : c^2+d^2 ≤ q) (hx : x ∈ phaseReps g a b c d) :
    x^2 ≤ 2*q := by
  have hadd (u v : ℝ) (h : u^2+v^2 ≤ q) : (u+v)^2 ≤ 2*q := by
    nlinarith only [h, sq_nonneg (u-v)]
  have hsub (u v : ℝ) (h : u^2+v^2 ≤ q) : (u-v)^2 ≤ 2*q := by
    nlinarith only [h, sq_nonneg (u+v)]
  have hs (u : ℝ) (h : u^2 ≤ q) : u^2 ≤ 2*q := by linarith only [hq, h]
  cases g <;> simp only [phaseReps, List.mem_cons, List.not_mem_nil, or_false] at hx <;>
    rcases hx with hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx |
      hx | hx | hx | hx | hx | hx <;> rw [hx] <;>
    first | exact hadd _ _ hab | exact hadd _ _ hac | exact hadd _ _ had
          | exact hadd _ _ hbc | exact hadd _ _ hcd
          | exact hsub _ _ hab | exact hsub _ _ hac | exact hsub _ _ had
          | exact hsub _ _ hbc | exact hsub _ _ hcd
          | exact hs _ ha | exact hs _ hb | exact hs _ hc | exact hs _ hd

/-- Every representative phase squares to at most twice the squared shared norm. -/
theorem phase_sq_le_two_norm (g : FourGraph) (a b c d x : ℝ)
    (hx : x ∈ phaseReps g a b c d) : x^2 ≤ 2 * squareNorm a b c d := by
  refine phase_sq_bound g a b c d x (squareNorm a b c d) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hx <;>
    unfold squareNorm <;>
    linarith only [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]

/-- The graph objective is its actual normalized diagonal trace. -/
noncomputable def fidelity (g : FourGraph) (a b c d : ℝ) : ℝ :=
  traceAmplitude (phaseReps g a b c d)

/-- The cosine-average expression is valid throughout the closed unit ball. -/
theorem fidelity_eq_cosineAverage (g : FourGraph) (a b c d : ℝ)
    (h : squareNorm a b c d ≤ 1) :
    fidelity g a b c d = cosineAverage (phaseReps g a b c d) := by
  apply traceAmplitude_eq_cosineAverage
  intro x hx
  linarith [phase_sq_le_two_norm g a b c d x hx, Real.one_sub_sq_div_two_le_cos (x := x)]

/-- The four-vertex instances both have dimension 36. -/
theorem dimension (g : FourGraph) (a b c d : ℝ) :
    (pairedPhases (phaseReps g a b c d)).length = 36 := by
  cases g <;> rfl

/-- The graph quadratic form in coordinate masses. -/
def graphForm (g : FourGraph) (x y z w : ℝ) : ℝ :=
  x^2 + y^2 + z^2 + w^2 + 2 * (match g with
    | .star => x*y + x*z + x*w
    | .path => x*y + y*z + z*w)

/-- The list sum of powers of the phase representatives. -/
def moment (l : List ℝ) (k : ℕ) : ℝ := (l.map (· ^ k)).sum

/-- The second moment is independent of the graph. -/
theorem second_moment (g : FourGraph) (a b c d : ℝ) :
    moment (phaseReps g a b c d) 2 = 6 * squareNorm a b c d := by
  cases g <;> simp [moment, phaseReps, squareNorm] <;> ring

/-- The fourth moment recovers the graph quadratic form. -/
theorem fourth_moment (g : FourGraph) (a b c d : ℝ) :
    moment (phaseReps g a b c d) 4 = 6 * graphForm g (a^2) (b^2) (c^2) (d^2) := by
  cases g <;> simp [moment, phaseReps, graphForm] <;> ring

/-- Coordinate mass upper bounds imply the needed bound on every squared phase. -/
theorem phase_sq_le_four_max (g : FourGraph) (a b c d p x : ℝ)
    (ha : a^2 ≤ p) (hb : b^2 ≤ p) (hc : c^2 ≤ p) (hd : d^2 ≤ p)
    (hx : x ∈ phaseReps g a b c d) : x^2 ≤ 4 * p := by
  have h := phase_sq_bound g a b c d x (2*p) (by linarith only [ha, sq_nonneg a])
    (by linarith only [ha, sq_nonneg a]) (by linarith only [hb, sq_nonneg b])
    (by linarith only [hc, sq_nonneg c]) (by linarith only [hd, sq_nonneg d])
    (by linarith only [ha, hb]) (by linarith only [ha, hc]) (by linarith only [ha, hd])
    (by linarith only [hb, hc]) (by linarith only [hc, hd]) hx
  linarith only [h]

/-- Termwise second, fourth and sixth moment bounds for a cosine average. -/
private theorem sum_taylor (l : List ℝ) (p : ℝ)
    (hp : ∀ x ∈ l, x^2 ≤ 4*p) :
    (l.length : ℝ) - moment l 2 / 2 + moment l 4 / 24 - p * moment l 4 / 180 ≤
      (l.map Real.cos).sum ∧
    (l.map Real.cos).sum ≤ (l.length : ℝ) - moment l 2 / 2 + moment l 4 / 24 := by
  induction l with
  | nil => simp [moment]
  | cons x l ih =>
    have hx := hp x (by simp)
    have h := ih (fun y hy => hp y (by simp [hy]))
    have h6 : x^6 ≤ (4*p)*x^4 := by
      calc
        x^6 = x^2 * x^4 := by ring
        _ ≤ (4*p)*x^4 := mul_le_mul_of_nonneg_right hx (by positivity)
    simp only [List.length_cons, Nat.cast_succ, moment, List.map_cons, List.sum_cons] at h ⊢
    constructor
    · linarith [h.1, sextic_le_cos x]
    · linarith [h.2, cos_le_quartic x]

/-- At unit norm the moment enclosure uses the same constants as the S107 reduction. -/
theorem sphere_enclosure (g : FourGraph) (a b c d p : ℝ)
    (h : squareNorm a b c d = 1)
    (ha : a^2 ≤ p) (hb : b^2 ≤ p) (hc : c^2 ≤ p) (hd : d^2 ≤ p) :
    let B := graphForm g (a^2) (b^2) (c^2) (d^2)
    1 - 6/36 + B/72 - p*B/540 ≤ fidelity g a b c d ∧
    fidelity g a b c d ≤ 1 - 6/36 + B/72 := by
  dsimp
  have ht := sum_taylor (phaseReps g a b c d) p
    (fun x hx => phase_sq_le_four_max g a b c d p x ha hb hc hd hx)
  have hl : (phaseReps g a b c d).length = 18 := by cases g <;> rfl
  rw [second_moment, fourth_moment, h, hl] at ht
  rw [fidelity_eq_cosineAverage g a b c d h.le, cosineAverage, hl]
  constructor <;> push_cast at ht ⊢
  · linarith [ht.1]
  · linarith [ht.2]

/-- The witness threshold used in both four-vertex examples. -/
noncomputable def threshold : ℝ := 3623/4320

/-- The common separation margin. -/
noncomputable def margin : ℝ := 1/1440

/-- The exact midpoint and half-gap between the two rational proof bounds. -/
theorem exact_gap :
    threshold - margin = 1 - 6/36 + (1 : ℝ)/216 ∧
    threshold + margin = 1 - 6/36 + (1 : ℝ)/144 - 1/1080 := by
  norm_num [threshold, margin]

/-- The first segment has normalized trace one at the nominal point. -/
theorem nominal (g : FourGraph) : fidelity g 0 0 0 0 = 1 := by
  rw [fidelity_eq_cosineAverage g 0 0 0 0 (by norm_num [squareNorm])]
  cases g <;> norm_num [cosineAverage, phaseReps]

/-- Shared mass on the three independent leaves gives the star's UNSAFE witness. -/
theorem star_unsafe :
    ∃ a b c d : ℝ, squareNorm a b c d ≤ 1 ∧
      fidelity .star a b c d ≤ threshold - margin := by
  let t := Real.sqrt (1/3)
  have ht : t^2 = 1/3 := Real.sq_sqrt (by norm_num)
  have hs : squareNorm 0 t t t = 1 := by norm_num [squareNorm, ht]
  refine ⟨0, t, t, t, hs.le, ?_⟩
  have h := (sphere_enclosure .star 0 t t t (1/3) hs
    (by norm_num) ht.le ht.le ht.le).2
  rw [exact_gap.1]
  convert h using 1
  norm_num [graphForm, ht]

/-- The disjoint path edges give the first quadratic lower bound. -/
private theorem path_form_half (x y z w : ℝ)
    (hy : 0 ≤ y) (hz : 0 ≤ z) (hs : x+y+z+w = 1) :
    1/2 ≤ graphForm .path x y z w := by
  have hsum : z+w = 1-(x+y) := by linarith
  have h : (x+y)^2 + (z+w)^2 ≤ graphForm .path x y z w := by
    unfold graphForm
    dsimp
    nlinarith [mul_nonneg hy hz]
  rw [hsum] at h
  nlinarith [sq_nonneg (2*(x+y)-1)]

/-- For each candidate largest coordinate, deleting that mass leaves a path edge
and a singleton, which suffice for the second lower bound. -/
private theorem path_form_peel (x y z w p : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w)
    (hs : x+y+z+w = 1) (hp : p = x ∨ p = y ∨ p = z ∨ p = w) :
    p^2 + (1-p)^2/2 ≤ graphForm .path x y z w := by
  unfold graphForm
  dsimp
  rcases hp with hp | hp | hp | hp
  · rw [hp, show 1-x = y+(z+w) by linarith]
    nlinarith [sq_nonneg (y-(z+w)), mul_nonneg hx hy, mul_nonneg hy hz]
  · rw [hp, show 1-y = x+(z+w) by linarith]
    nlinarith [sq_nonneg (x-(z+w)), mul_nonneg hx hy, mul_nonneg hy hz]
  · rw [hp, show 1-z = (x+y)+w by linarith]
    nlinarith [sq_nonneg ((x+y)-w), mul_nonneg hy hz, mul_nonneg hz hw]
  · rw [hp, show 1-w = (x+y)+z by linarith]
    nlinarith [sq_nonneg ((x+y)-z), mul_nonneg hy hz, mul_nonneg hz hw]

/-- The strengthened lower bound eliminates the largest coordinate from the remainder. -/
theorem strengthened_gap (D a B p : ℝ) (hD : 0 < D) (ha : 0 < a)
    (hp : p ≤ 1) (hB : 1/a ≤ B)
    (hPeel : p^2 + (1-p)^2/a ≤ B) :
    1 - 6/D + 1/(2*D*a) - 2/(15*D*a^2) ≤ 1 - 6/D + B/(2*D) - p*B/(15*D) := by
  let d := B - 1/a
  have hd : 0 ≤ d := sub_nonneg.mpr hB
  have hB' : B = d+1/a := by dsimp [d]; ring
  have hp2 : (p-1/a)^2 ≤ d+1/a^2 := by
    rw [hB'] at hPeel
    have h : 0 ≤ (1-p)^2/a := by positivity
    have hh : 0 ≤ p^2/a := by positivity
    have he : (p-1/a)^2 + p^2/a + 1/a - 1/a^2 =
        p^2 + (1-p)^2/a := by ring
    linarith
  have hlin : p/a ≤ 2/a^2 + d/2 := by
    have he : (p-1/a)^2 + (1/a)^2 - (p-1/a-1/a)^2 = 2*(p-1/a)/a := by ring
    have he' : (1/a)^2 = 1/a^2 := by ring
    have he'' : 2*(p-1/a)/a = 2*(p/a-1/a^2) := by ring
    have hcross : 2*(p-1/a)/a ≤ (p-1/a)^2 + (1/a)^2 := by
      linarith only [he, sq_nonneg (p-1/a-1/a)]
    rw [he', he''] at hcross
    have hh := hcross.trans (add_le_add hp2 (le_refl (1/a^2)))
    ring_nf at hh ⊢
    linarith only [hh]
  have hpB : p*B ≤ (3/2)*d+2/a^2 := by
    have hpd := mul_le_mul_of_nonneg_right hp hd
    have he : p*B = p*d+p/a := by rw [hB']; ring
    linarith
  have hex : (1 - 6/D + B/(2*D) - p*B/(15*D)) -
      (1 - 6/D + 1/(2*D*a) - 2/(15*D*a^2)) =
      d*(2/(5*D)) + ((3/2)*d+2/a^2-p*B)/(15*D) := by
    rw [hB']
    field_simp
    ring
  have hn₁ : 0 ≤ d*(2/(5*D)) := by positivity
  have hn₂ : 0 ≤ ((3/2)*d+2/a^2-p*B)/(15*D) := by
    exact div_nonneg (sub_nonneg.mpr hpB) (by positivity)
  linarith

/-- The unit sphere satisfies the path's SAFE bound. -/
theorem path_sphere (a b c d : ℝ) (hs : squareNorm a b c d = 1) :
    threshold + margin ≤ fidelity .path a b c d := by
  let p := max (max (a^2) (b^2)) (max (c^2) (d^2))
  have ha : a^2 ≤ p := (le_max_left _ _).trans (le_max_left _ _)
  have hb : b^2 ≤ p := (le_max_right _ _).trans (le_max_left _ _)
  have hc : c^2 ≤ p := (le_max_left _ _).trans (le_max_right _ _)
  have hd : d^2 ≤ p := (le_max_right _ _).trans (le_max_right _ _)
  have hpn : p ≤ 1 := by
    dsimp [p, squareNorm] at *
    simp only [max_le_iff]
    constructor <;> constructor <;>
      nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
  have hp : p = a^2 ∨ p = b^2 ∨ p = c^2 ∨ p = d^2 := by
    dsimp [p]
    rcases max_cases (max (a^2) (b^2)) (max (c^2) (d^2)) with h | h
    · rw [h.1]
      rcases max_cases (a^2) (b^2) with h' | h'
      · exact Or.inl h'.1
      · exact Or.inr (Or.inl h'.1)
    · rw [h.1]
      rcases max_cases (c^2) (d^2) with h' | h'
      · exact Or.inr (Or.inr (Or.inl h'.1))
      · exact Or.inr (Or.inr (Or.inr h'.1))
  have hB := path_form_half (a^2) (b^2) (c^2) (d^2) (sq_nonneg b) (sq_nonneg c) hs
  have hP := path_form_peel (a^2) (b^2) (c^2) (d^2) p
    (sq_nonneg a) (sq_nonneg b) (sq_nonneg c) (sq_nonneg d) hs hp
  have hG := strengthened_gap 36 2 _ p (by norm_num) (by norm_num) hpn hB hP
  rw [exact_gap.2]
  apply le_trans _ (sphere_enclosure .path a b c d p hs ha hb hc hd).1
  convert hG using 1 <;> ring

/-- Uniform scaling distributes through each representative phase. -/
private theorem phase_scale (g : FourGraph) (s a b c d : ℝ) :
    phaseReps g (s*a) (s*b) (s*c) (s*d) =
      (phaseReps g a b c d).map (s * ·) := by
  cases g <;> simp [phaseReps, mul_add, mul_sub]

/-- Radially contracting a unit vector can only increase its objective. -/
theorem radial (g : FourGraph) (s a b c d : ℝ) (h₀ : 0 ≤ s) (h₁ : s ≤ 1)
    (h : squareNorm a b c d = 1) :
    fidelity g a b c d ≤ fidelity g (s*a) (s*b) (s*c) (s*d) := by
  have he : squareNorm (s*a) (s*b) (s*c) (s*d) = s^2 * squareNorm a b c d := by
    unfold squareNorm
    ring
  have hball : squareNorm (s*a) (s*b) (s*c) (s*d) ≤ 1 := by
    rw [he, h, mul_one]
    nlinarith [mul_nonneg h₀ (sub_nonneg.mpr h₁)]
  rw [fidelity_eq_cosineAverage g a b c d h.le, fidelity_eq_cosineAverage g _ _ _ _ hball,
    phase_scale, cosineAverage, cosineAverage, List.length_map, List.map_map]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hpoint : ∀ x ∈ phaseReps g a b c d, Real.cos x ≤ Real.cos (s*x) := by
    intro x hx
    have ht := phase_sq_le_two_norm g a b c d x hx
    rw [h] at ht
    have hpi : |x| ≤ Real.pi := by
      have hh : |x| ≤ 2 := by nlinarith [sq_abs x, abs_nonneg x]
      linarith [Real.pi_gt_three]
    rw [← Real.cos_abs x, ← Real.cos_abs (s*x), abs_mul, abs_of_nonneg h₀]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hpi
      (by simpa using mul_le_mul_of_nonneg_right h₁ (abs_nonneg x))
  generalize phaseReps g a b c d = l at hpoint ⊢
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, Function.comp_apply]
    exact add_le_add (hpoint x (by simp)) (ih (fun y hy => hpoint y (by simp [hy])))

/-- The path is SAFE for all perturbations in the shared unit ball. -/
theorem path_safe (a b c d : ℝ) (h : squareNorm a b c d ≤ 1) :
    threshold + margin ≤ fidelity .path a b c d := by
  have hn : 0 ≤ squareNorm a b c d := by unfold squareNorm; positivity
  by_cases hz : squareNorm a b c d = 0
  · have ha : a = 0 := by unfold squareNorm at hz; nlinarith [sq_nonneg b, sq_nonneg c, sq_nonneg d]
    have hb : b = 0 := by unfold squareNorm at hz; nlinarith [sq_nonneg a, sq_nonneg c, sq_nonneg d]
    have hc : c = 0 := by unfold squareNorm at hz; nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg d]
    have hd : d = 0 := by unfold squareNorm at hz; nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
    norm_num [ha, hb, hc, hd, nominal, threshold, margin]
  · let s := Real.sqrt (squareNorm a b c d)
    have hs₀ : 0 < s := Real.sqrt_pos.2 (lt_of_le_of_ne hn (Ne.symm hz))
    have hs₁ : s ≤ 1 := by simpa [s] using Real.sqrt_le_sqrt h
    have hs₂ : s^2 = squareNorm a b c d := Real.sq_sqrt hn
    have hu : squareNorm (a/s) (b/s) (c/s) (d/s) = 1 := by
      unfold squareNorm at hs₂ ⊢
      field_simp
      linarith
    have hr := radial .path s (a/s) (b/s) (c/s) (d/s) hs₀.le hs₁ hu
    have cancel (x : ℝ) : s*(x/s) = x := by field_simp
    simpa only [cancel] using (path_sphere _ _ _ _ hu).trans hr

/-- Coordinate (i) of a real scalar perturbation supported on axis (j). -/
def axis (j : Fin 4) (s : ℝ) (i : Fin 4) : ℝ := if i = j then s else 0

/-- Every axis trace is the same function for the star and the path. -/
theorem axis_formula (g : FourGraph) (j : Fin 4) (s : ℝ) (hs : s^2 ≤ 1) :
    fidelity g (axis j s 0) (axis j s 1) (axis j s 2) (axis j s 3) =
      1 - 12*(1 - Real.cos s)/36 := by
  have hb : squareNorm (axis j s 0) (axis j s 1) (axis j s 2) (axis j s 3) ≤ 1 := by
    fin_cases j <;> simpa [squareNorm, axis] using hs
  rw [fidelity_eq_cosineAverage g _ _ _ _ hb]
  cases g <;> fin_cases j <;> norm_num [cosineAverage, phaseReps, axis] <;> ring

/-- Each unit-ball axis value lies above the SAFE cutoff, even for the star. -/
theorem axis_above_gap (g : FourGraph) (j : Fin 4) (s : ℝ) (hs : s^2 ≤ 1) :
    threshold + margin ≤ fidelity g (axis j s 0) (axis j s 1) (axis j s 2) (axis j s 3) := by
  have habs : |s| ≤ 1 := by nlinarith [sq_abs s, abs_nonneg s]
  have hc : Real.cos 1 ≤ Real.cos s := by
    rw [← Real.cos_abs s]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg s) (by linarith [Real.pi_gt_three]) habs
  rw [axis_formula g j s hs]
  unfold threshold margin
  linarith [sextic_le_cos 1]

end QuantumInformationStructures.JointControlRobustnessComplexity
