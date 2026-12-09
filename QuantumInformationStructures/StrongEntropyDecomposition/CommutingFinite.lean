module

public import Qatlib.Concepts.FiniteProb.RelativeEntropy.FiniteConditionalEnergy
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!

# Commuting finite restriction of strong entropy factorization

Two proved restrictions of the classical claim in arXiv:2412.01732v1.
The global inequality for an arbitrary positive probability is not proved,
and neither is the noncommutative inequality with a nonempty conditioning system.

* `product_factorization`: on a finite product, a strictly positive joint is at
  least as far from a positive product reference as the sum of its marginal
  comparisons, once the reference factor is identically one. The formal
  statement is the resulting relative-entropy comparison.
* `conditionalEnergy_le`: if the reference density against the product of its
  marginals is `r` with `|r - 1| ≤ δ`, every mean-zero observable satisfies
  the quadratic bound with factor `1 + δ`.
* `conditionalEnergy_sharp`: that factor is achieved on a two-by-two family.
* `sym_tilt_factorization`: along the linear tilt that saturates the quadratic
  bound, the same factor controls the marginal relative entropies globally.
* `sinh_ratio_le_tanh`: for `0 ≤ γ ≤ 1` and `0 ≤ θ`,
  `sinh θ / (cosh θ + γ) ≤ tanh (θ / (1 + γ))`. This is the comparison used
  for the symmetric exponential family.
* `symExpL_nonneg`: the comparison `(1 + d) D(α_s ‖ β) ≥ 2 φ(x(s))`
  for `s ≥ 0` on that family. The reduction from an arbitrary
  equal-marginal joint to this family is in the research draft.
-/

@[expose] public section

namespace QuantumInformationStructures.StrongEntropyDecomposition

set_option autoImplicit false

open Finset Real
open Qatlib.Concepts.FiniteProb.RelativeEntropy

variable {A C : Type*} [Fintype A] [Fintype C]

/-- Diagonal defect factor on a two-point alphabet. -/
def symRatio (d : ℝ) (a c : Fin 2) : ℝ :=
  if a = c then 1 + d else 1 - d

/-- The equality witness `k(a) + k(c)` for the symmetric signs. -/
def symK (a c : Fin 2) : ℝ :=
  (if a = 0 then (1 : ℝ) else -1) + (if c = 0 then 1 else -1)

/-- Uniform marginals with diagonal defect `d`. -/
noncomputable def symRef (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) : PairRef (Fin 2) (Fin 2) where
  margA := fun _ => 1 / 2
  margC := fun _ => 1 / 2
  ratio := symRatio d
  defect := d
  margA_nonneg := fun _ => by norm_num
  margC_nonneg := fun _ => by norm_num
  ratio_nonneg := fun a c => by
    fin_cases a <;> fin_cases c
    · change 0 ≤ symRatio d 0 0
      unfold symRatio; rw [if_pos rfl]; linarith [hd0]
    · change 0 ≤ symRatio d 0 1
      unfold symRatio; rw [if_neg (by decide : (0 : Fin 2) ≠ 1)]; linarith [hd1]
    · change 0 ≤ symRatio d 1 0
      unfold symRatio; rw [if_neg (by decide : (1 : Fin 2) ≠ 0)]; linarith [hd1]
    · change 0 ≤ symRatio d 1 1
      unfold symRatio; rw [if_pos rfl]; linarith [hd0]
  sum_margA := by rw [Fin.sum_univ_two]; norm_num
  sum_margC := by rw [Fin.sum_univ_two]; norm_num
  ratio_center_A := fun a => by
    fin_cases a
    · rw [Fin.sum_univ_two]
      change 1 / 2 * (symRatio d 0 0 - 1) + 1 / 2 * (symRatio d 0 1 - 1) = 0
      have h00 : symRatio d 0 0 = 1 + d := by unfold symRatio; rw [if_pos rfl]
      have h01 : symRatio d 0 1 = 1 - d := by
        unfold symRatio; rw [if_neg (by decide : (0 : Fin 2) ≠ 1)]
      rw [h00, h01]
      have hz0 : (1 + d) - 1 = d := by ring
      have hz1 : (1 - d) - 1 = -d := by ring
      rw [hz0, hz1, ← mul_add, add_neg_cancel, mul_zero]
    · rw [Fin.sum_univ_two]
      change 1 / 2 * (symRatio d 1 0 - 1) + 1 / 2 * (symRatio d 1 1 - 1) = 0
      have h10 : symRatio d 1 0 = 1 - d := by
        unfold symRatio; rw [if_neg (by decide : (1 : Fin 2) ≠ 0)]
      have h11 : symRatio d 1 1 = 1 + d := by unfold symRatio; rw [if_pos rfl]
      rw [h10, h11]
      have hz0 : (1 + d) - 1 = d := by ring
      have hz1 : (1 - d) - 1 = -d := by ring
      rw [hz1, hz0, ← mul_add, neg_add_cancel, mul_zero]
  ratio_center_C := fun c => by
    fin_cases c
    · rw [Fin.sum_univ_two]
      change 1 / 2 * (symRatio d 0 0 - 1) + 1 / 2 * (symRatio d 1 0 - 1) = 0
      have h00 : symRatio d 0 0 = 1 + d := by unfold symRatio; rw [if_pos rfl]
      have h10 : symRatio d 1 0 = 1 - d := by
        unfold symRatio; rw [if_neg (by decide : (1 : Fin 2) ≠ 0)]
      rw [h00, h10]
      have hz0 : (1 + d) - 1 = d := by ring
      have hz1 : (1 - d) - 1 = -d := by ring
      rw [hz0, hz1, ← mul_add, add_neg_cancel, mul_zero]
    · rw [Fin.sum_univ_two]
      change 1 / 2 * (symRatio d 0 1 - 1) + 1 / 2 * (symRatio d 1 1 - 1) = 0
      have h01 : symRatio d 0 1 = 1 - d := by
        unfold symRatio; rw [if_neg (by decide : (0 : Fin 2) ≠ 1)]
      have h11 : symRatio d 1 1 = 1 + d := by unfold symRatio; rw [if_pos rfl]
      rw [h01, h11]
      have hz0 : (1 + d) - 1 = d := by ring
      have hz1 : (1 - d) - 1 = -d := by ring
      rw [hz1, hz0, ← mul_add, neg_add_cancel, mul_zero]
  defect_nonneg := hd0
  ratio_defect := fun a c => by
    fin_cases a <;> fin_cases c
    · change |symRatio d 0 0 - 1| ≤ d
      have h : symRatio d 0 0 - 1 = d := by unfold symRatio; rw [if_pos rfl]; ring
      rw [h, abs_of_nonneg hd0]
    · change |symRatio d 0 1 - 1| ≤ d
      have h : symRatio d 0 1 - 1 = -d := by
        unfold symRatio; rw [if_neg (by decide : (0 : Fin 2) ≠ 1)]; ring
      rw [h, abs_neg, abs_of_nonneg hd0]
    · change |symRatio d 1 0 - 1| ≤ d
      have h : symRatio d 1 0 - 1 = -d := by
        unfold symRatio; rw [if_neg (by decide : (1 : Fin 2) ≠ 0)]; ring
      rw [h, abs_neg, abs_of_nonneg hd0]
    · change |symRatio d 1 1 - 1| ≤ d
      have h : symRatio d 1 1 - 1 = d := by unfold symRatio; rw [if_pos rfl]; ring
      rw [h, abs_of_nonneg hd0]

/-- Mass at the agreeing corner `(0,0)`. -/
lemma sym_mass_00 (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    mass (symRef d hd0 hd1) 0 0 = (1 + d) / 4 := by
  have hr : symRatio d 0 0 = 1 + d := by unfold symRatio; rw [if_pos rfl]
  simp only [mass, symRef, hr]
  field_simp
  ring

/-- Mass at the disagreeing corner `(0,1)`. -/
lemma sym_mass_01 (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    mass (symRef d hd0 hd1) 0 1 = (1 - d) / 4 := by
  have hr : symRatio d 0 1 = 1 - d := by
    unfold symRatio; rw [if_neg (by decide : (0 : Fin 2) ≠ 1)]
  simp only [mass, symRef, hr]
  field_simp
  ring

/-- Mass at the disagreeing corner `(1,0)`. -/
lemma sym_mass_10 (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    mass (symRef d hd0 hd1) 1 0 = (1 - d) / 4 := by
  have hr : symRatio d 1 0 = 1 - d := by
    unfold symRatio; rw [if_neg (by decide : (1 : Fin 2) ≠ 0)]
  simp only [mass, symRef, hr]
  field_simp
  ring

/-- Mass at the agreeing corner `(1,1)`. -/
lemma sym_mass_11 (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    mass (symRef d hd0 hd1) 1 1 = (1 + d) / 4 := by
  have hr : symRatio d 1 1 = 1 + d := by unfold symRatio; rw [if_pos rfl]
  simp only [mass, symRef, hr]
  field_simp
  ring

/-- Value of the witness at `(0,0)`. -/
lemma symK_00 : symK 0 0 = 2 := by
  simp only [symK, if_pos rfl]
  norm_num

/-- Value of the witness at `(0,1)`. -/
lemma symK_01 : symK 0 1 = 0 := by
  simp only [symK, if_pos rfl, if_neg (by decide : (1 : Fin 2) ≠ 0)]
  norm_num

/-- Value of the witness at `(1,0)`. -/
lemma symK_10 : symK 1 0 = 0 := by
  simp only [symK, if_neg (by decide : (1 : Fin 2) ≠ 0), if_pos rfl]
  norm_num

/-- Value of the witness at `(1,1)`. -/
lemma symK_11 : symK 1 1 = -2 := by
  simp only [symK, if_neg (by decide : (1 : Fin 2) ≠ 0)]
  norm_num

/-- Conditional expectation of the witness given `A = 0`. -/
lemma sym_condA_0 (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    condA (symRef d hd0 hd1) symK 0 = 1 + d := by
  rw [condA, Fin.sum_univ_two]
  have hr0 : symRatio d 0 0 = 1 + d := by unfold symRatio; rw [if_pos rfl]
  have hr1 : symRatio d 0 1 = 1 - d := by
    unfold symRatio; rw [if_neg (by decide : (0 : Fin 2) ≠ 1)]
  simp only [symRef, hr0, hr1, symK_00, symK_01]
  field_simp
  ring

/-- Conditional expectation of the witness given `A = 1`. -/
lemma sym_condA_1 (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    condA (symRef d hd0 hd1) symK 1 = -(1 + d) := by
  rw [condA, Fin.sum_univ_two]
  have hr0 : symRatio d 1 0 = 1 - d := by
    unfold symRatio; rw [if_neg (by decide : (1 : Fin 2) ≠ 0)]
  have hr1 : symRatio d 1 1 = 1 + d := by unfold symRatio; rw [if_pos rfl]
  simp only [symRef, hr0, hr1, symK_10, symK_11]
  field_simp
  ring

/-- Conditional expectation of the witness given `C = 0`. -/
lemma sym_condC_0 (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    condC (symRef d hd0 hd1) symK 0 = 1 + d := by
  rw [condC, Fin.sum_univ_two]
  have hr0 : symRatio d 0 0 = 1 + d := by unfold symRatio; rw [if_pos rfl]
  have hr1 : symRatio d 1 0 = 1 - d := by
    unfold symRatio; rw [if_neg (by decide : (1 : Fin 2) ≠ 0)]
  simp only [symRef, hr0, hr1, symK_00, symK_10]
  field_simp
  ring

/-- Conditional expectation of the witness given `C = 1`. -/
lemma sym_condC_1 (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    condC (symRef d hd0 hd1) symK 1 = -(1 + d) := by
  rw [condC, Fin.sum_univ_two]
  have hr0 : symRatio d 0 1 = 1 - d := by
    unfold symRatio; rw [if_neg (by decide : (0 : Fin 2) ≠ 1)]
  have hr1 : symRatio d 1 1 = 1 + d := by unfold symRatio; rw [if_pos rfl]
  simp only [symRef, hr0, hr1, symK_01, symK_11]
  field_simp
  ring

/-- `A`-energy of the symmetric witness. -/
lemma sym_energyA (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    energyA (symRef d hd0 hd1) symK = (1 + d) ^ 2 := by
  rw [energyA, Fin.sum_univ_two, sym_condA_0 d hd0 hd1, sym_condA_1 d hd0 hd1]
  simp only [symRef]
  field_simp
  ring

/-- `C`-energy of the symmetric witness. -/
lemma sym_energyC (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    energyC (symRef d hd0 hd1) symK = (1 + d) ^ 2 := by
  rw [energyC, Fin.sum_univ_two, sym_condC_0 d hd0 hd1, sym_condC_1 d hd0 hd1]
  simp only [symRef]
  field_simp
  ring

/-- Total energy of the symmetric witness. -/
lemma sym_energy (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    energy (symRef d hd0 hd1) symK = 2 * (1 + d) := by
  rw [energy, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  rw [sym_mass_00 d hd0 hd1, sym_mass_01 d hd0 hd1, sym_mass_10 d hd0 hd1,
    sym_mass_11 d hd0 hd1, symK_00, symK_01, symK_10, symK_11]
  field_simp
  ring

/-- The witness is centered, so it lies in the hypothesis of the energy bound. -/
theorem sym_centered (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    ∑ a, ∑ c, mass (symRef d hd0 hd1) a c * symK a c = 0 := by
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  rw [sym_mass_00 d hd0 hd1, sym_mass_01 d hd0 hd1, sym_mass_10 d hd0 hd1,
    sym_mass_11 d hd0 hd1, symK_00, symK_01, symK_10, symK_11]
  field_simp
  ring

/-- The factor `1 + δ` is attained on the symmetric two-by-two family. -/
theorem conditionalEnergy_sharp (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    energyA (symRef d hd0 hd1) symK + energyC (symRef d hd0 hd1) symK =
      (1 + (symRef d hd0 hd1).defect) * energy (symRef d hd0 hd1) symK := by
  rw [sym_energyA d hd0 hd1, sym_energyC d hd0 hd1, sym_energy d hd0 hd1]
  simp only [symRef]
  ring

/-- Binary divergence of a two-point bias against the fair bit:
`φ(u) = ((1+u)/2) log(1+u) + ((1-u)/2) log(1-u)`. -/
noncomputable def halfLog (u : ℝ) : ℝ :=
  ((1 + u) / 2) * log (1 + u) + ((1 - u) / 2) * log (1 - u)

/-- `2u/(1-u²) - log(1+u) + log(1-u)`, nonnegative on `[0,1)`. -/
noncomputable def gapZ (u : ℝ) : ℝ :=
  2 * u / (1 - u ^ 2) - log (1 + u) + log (1 - u)

/-- `(2+u) log(1+u) + (2-u) log(1-u)`, nonpositive on `[0,1)`. -/
noncomputable def gapW (u : ℝ) : ℝ :=
  (2 + u) * log (1 + u) + (2 - u) * log (1 - u)

/-- `halfLog u / u²`, compared on `(0,1)`. -/
noncomputable def halfLogSq (u : ℝ) : ℝ :=
  halfLog u / u ^ 2

lemma halfLog_zero : halfLog 0 = 0 := by
  unfold halfLog
  simp [log_one]

lemma gapZ_zero : gapZ 0 = 0 := by
  unfold gapZ
  simp [log_one]

lemma gapW_zero : gapW 0 = 0 := by
  unfold gapW
  simp [log_one]

lemma hasDerivAt_gapZ {u : ℝ} (hu : |u| < 1) :
    HasDerivAt gapZ (4 * u ^ 2 / (1 - u ^ 2) ^ 2) u := by
  have hu1 : -1 < u := (abs_lt.mp hu).1
  have hu2 : u < 1 := (abs_lt.mp hu).2
  have hp : 1 + u ≠ 0 := ne_of_gt (by linarith)
  have hm : 1 - u ≠ 0 := ne_of_gt (by linarith)
  have hden : 1 - u ^ 2 ≠ 0 := ne_of_gt (by nlinarith [sq_nonneg u])
  have hnum : HasDerivAt (fun x : ℝ => 2 * x) 2 u := by
    simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
  have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * u) u := by
    simpa [pow_one] using hasDerivAt_pow 2 u
  have hdenf : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-(2 * u)) u := by
    have h := (hasDerivAt_const u (1 : ℝ)).sub hsq
    convert h using 1
    ring
  have hquot := hnum.div hdenf hden
  have hidp := (hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id u)
  have hlogp := hidp.log hp
  have hidm := (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)
  have hlogm := hidm.log hm
  have hraw := (hquot.sub hlogp).add hlogm
  refine (hraw.congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp only [Pi.add_apply, Pi.sub_apply, id_eq, zero_add, zero_sub]
    field_simp
    try ring_nf
    try rfl
  · apply Filter.EventuallyEq.of_eq
    funext y
    unfold gapZ
    simp only [Pi.add_apply, Pi.sub_apply, Pi.div_apply, id_eq]

lemma gapZ_nonneg {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) : 0 ≤ gapZ u := by
  rcases eq_or_lt_of_le hu0 with rfl | hu
  · simp [gapZ_zero]
  · have hcont : ContinuousOn gapZ (Set.Icc 0 u) := fun x hx =>
      (hasDerivAt_gapZ (by
        rw [abs_of_nonneg hx.1]
        exact lt_of_le_of_lt hx.2 hu1)).continuousAt.continuousWithinAt
    have hff : ∀ x ∈ Set.Ioo 0 u, HasDerivAt gapZ (4 * x ^ 2 / (1 - x ^ 2) ^ 2) x :=
      fun x hx => hasDerivAt_gapZ (by
        rw [abs_of_nonneg (le_of_lt hx.1)]
        exact lt_trans hx.2 hu1)
    obtain ⟨c, hc, hslope⟩ :=
      exists_hasDerivAt_eq_slope gapZ (fun x => 4 * x ^ 2 / (1 - x ^ 2) ^ 2) hu hcont hff
    have hnn : 0 ≤ 4 * c ^ 2 / (1 - c ^ 2) ^ 2 :=
      div_nonneg (mul_nonneg (by norm_num) (sq_nonneg c)) (sq_nonneg _)
    have hquot : 0 ≤ (gapZ u - gapZ 0) / (u - 0) := by simpa [hslope] using hnn
    have hmul : 0 ≤ (gapZ u - gapZ 0) / (u - 0) * (u - 0) :=
      mul_nonneg hquot (le_of_lt (sub_pos.mpr hu))
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hu.ne'), gapZ_zero, sub_zero] at hmul
    exact hmul

lemma hasDerivAt_gapW {u : ℝ} (hu : |u| < 1) : HasDerivAt gapW (-gapZ u) u := by
  have hu1 : -1 < u := (abs_lt.mp hu).1
  have hu2 : u < 1 := (abs_lt.mp hu).2
  have hp : 1 + u ≠ 0 := ne_of_gt (by linarith)
  have hm : 1 - u ≠ 0 := ne_of_gt (by linarith)
  have hidp := (hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id u)
  have hlogp := hidp.log hp
  have hlinp := (hasDerivAt_const u (2 : ℝ)).add (hasDerivAt_id u)
  have hidm := (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)
  have hlogm := hidm.log hm
  have hlinm := (hasDerivAt_const u (2 : ℝ)).sub (hasDerivAt_id u)
  have hraw := (hlinp.mul hlogp).add (hlinm.mul hlogm)
  refine (hraw.congr_deriv ?_).congr_of_eventuallyEq ?_
  · have hden : 1 - u ^ 2 ≠ 0 := ne_of_gt (by nlinarith [sq_nonneg u])
    simp only [Pi.add_apply, Pi.sub_apply, id_eq, zero_add, zero_sub]
    unfold gapZ
    field_simp [hp, hm, hden]
    ring
  · apply Filter.EventuallyEq.of_eq
    funext y
    unfold gapW
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, id_eq]

lemma gapW_nonpos {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) : gapW u ≤ 0 := by
  rcases eq_or_lt_of_le hu0 with rfl | hu
  · simp [gapW_zero]
  · have hcont : ContinuousOn gapW (Set.Icc 0 u) := fun x hx =>
      (hasDerivAt_gapW (by
        rw [abs_of_nonneg hx.1]
        exact lt_of_le_of_lt hx.2 hu1)).continuousAt.continuousWithinAt
    have hff : ∀ x ∈ Set.Ioo 0 u, HasDerivAt gapW (-gapZ x) x := fun x hx =>
      hasDerivAt_gapW (by
        rw [abs_of_nonneg (le_of_lt hx.1)]
        exact lt_trans hx.2 hu1)
    obtain ⟨c, hc, hslope⟩ :=
      exists_hasDerivAt_eq_slope gapW (fun x => -gapZ x) hu hcont hff
    have hnn : -gapZ c ≤ 0 := neg_nonpos.mpr (gapZ_nonneg (le_of_lt hc.1) (lt_trans hc.2 hu1))
    have hquot : (gapW u - gapW 0) / (u - 0) ≤ 0 := by simpa [hslope] using hnn
    have hden : 0 < u - 0 := sub_pos.mpr hu
    have hmul : (gapW u - gapW 0) / (u - 0) * (u - 0) ≤ 0 * (u - 0) :=
      mul_le_mul_of_nonneg_right hquot (le_of_lt hden)
    rw [div_mul_cancel₀ _ (ne_of_gt hden), gapW_zero, sub_zero, zero_mul] at hmul
    exact hmul

lemma halfLog_slope_gap {u : ℝ} (hu : |u| < 1) :
    u * ((1 / 2) * log ((1 + u) / (1 - u))) - 2 * halfLog u = -gapW u / 2 := by
  have hp : 1 + u ≠ 0 := ne_of_gt (by linarith [(abs_lt.mp hu).1])
  have hm : 1 - u ≠ 0 := ne_of_gt (by linarith [(abs_lt.mp hu).2])
  unfold halfLog gapW
  rw [log_div hp hm]
  ring

lemma hasDerivAt_halfLog {u : ℝ} (hu : |u| < 1) :
    HasDerivAt halfLog ((1 / 2) * log ((1 + u) / (1 - u))) u := by
  have hu1 : -1 < u := (abs_lt.mp hu).1
  have hu2 : u < 1 := (abs_lt.mp hu).2
  have hp : 1 + u ≠ 0 := ne_of_gt (by linarith)
  have hm : 1 - u ≠ 0 := ne_of_gt (by linarith)
  have hidp := (hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id u)
  have hlogp := hidp.log hp
  have hmulp := hidp.mul hlogp
  have hidm := (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)
  have hlogm := hidm.log hm
  have hmulm := hidm.mul hlogm
  have hsum := hmulp.add hmulm
  have hscaled := hsum.const_mul ((1 : ℝ) / 2)
  refine (hscaled.congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp only [Pi.add_apply, Pi.sub_apply, id_eq, zero_add, zero_sub]
    rw [log_div hp hm]
    field_simp
    try ring_nf
  · apply Filter.EventuallyEq.of_eq
    funext y
    unfold halfLog
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, id_eq]
    ring

lemma hasDerivAt_halfLogSq {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt halfLogSq
      ((u * ((1 / 2) * log ((1 + u) / (1 - u))) - 2 * halfLog u) / u ^ 3) u := by
  have habs : |u| < 1 := by rw [abs_of_pos hu0]; exact hu1
  have hh := hasDerivAt_halfLog habs
  have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * u) u := by
    simpa [pow_one] using hasDerivAt_pow 2 u
  have hne : u ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hu0)
  have hdiv := hh.div hp hne
  have hEq :
      ((1 / 2) * log ((1 + u) / (1 - u)) * u ^ 2 - halfLog u * (2 * u)) / (u ^ 2) ^ 2 =
        (u * ((1 / 2) * log ((1 + u) / (1 - u))) - 2 * halfLog u) / u ^ 3 := by
    field_simp [hne]
  rw [hEq] at hdiv
  convert hdiv using 1
  funext y
  simp only [halfLogSq, Pi.div_apply]

lemma halfLogSq_deriv_nonneg {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    0 ≤ (u * ((1 / 2) * log ((1 + u) / (1 - u))) - 2 * halfLog u) / u ^ 3 := by
  have habs : |u| < 1 := by rw [abs_of_pos hu0]; exact hu1
  have hnum : 0 ≤ u * ((1 / 2) * log ((1 + u) / (1 - u))) - 2 * halfLog u := by
    rw [halfLog_slope_gap habs]
    exact div_nonneg (neg_nonneg.mpr (gapW_nonpos hu0.le hu1)) (by norm_num)
  exact div_nonneg hnum (pow_nonneg hu0.le 3)

/-- `φ(lam * u) ≤ lam^2 * φ(u)` for `0 ≤ lam ≤ 1` and `0 ≤ u < 1`. -/
lemma halfLog_ratio {lam u : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hu0 : 0 ≤ u)
    (hu1 : u < 1) :
    halfLog (lam * u) ≤ lam ^ 2 * halfLog u := by
  rcases eq_or_lt_of_le hu0 with rfl | hu
  · simp [halfLog_zero]
  rcases eq_or_lt_of_le hlam0 with rfl | hlam
  · simp [halfLog_zero]
  rcases eq_or_lt_of_le hlam1 with rfl | hlamlt
  · simp
  · have hvpos : 0 < lam * u := mul_pos hlam hu
    have hv_lt_u : lam * u < u := by
      have hmul : lam * u < 1 * u := mul_lt_mul_of_pos_right hlamlt hu
      simpa using hmul
    have hv1 : lam * u < 1 := lt_trans hv_lt_u hu1
    let v : ℝ := lam * u
    have hv : 0 < v := hvpos
    have hvu : v < u := hv_lt_u
    have hcont : ContinuousOn halfLogSq (Set.Icc v u) := fun x hx =>
      (hasDerivAt_halfLogSq (lt_of_lt_of_le hv hx.1)
        (lt_of_le_of_lt hx.2 hu1)).continuousAt.continuousWithinAt
    have hff : ∀ x ∈ Set.Ioo v u, HasDerivAt halfLogSq
        ((x * ((1 / 2) * log ((1 + x) / (1 - x))) - 2 * halfLog x) / x ^ 3) x :=
      fun x hx => hasDerivAt_halfLogSq (lt_trans hv hx.1) (lt_trans hx.2 hu1)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope halfLogSq
      (fun x => (x * ((1 / 2) * log ((1 + x) / (1 - x))) - 2 * halfLog x) / x ^ 3)
      hvu hcont hff
    have hnn : 0 ≤ (c * ((1 / 2) * log ((1 + c) / (1 - c))) - 2 * halfLog c) / c ^ 3 :=
      halfLogSq_deriv_nonneg (lt_trans hv hc.1) (lt_trans hc.2 hu1)
    have hquot : 0 ≤ (halfLogSq u - halfLogSq v) / (u - v) := hnn.trans_eq hslope
    have hden : 0 < u - v := sub_pos.mpr hvu
    have hmul : 0 ≤ (halfLogSq u - halfLogSq v) / (u - v) * (u - v) :=
      mul_nonneg hquot (le_of_lt hden)
    rw [div_mul_cancel₀ _ (ne_of_gt hden)] at hmul
    have hsle : halfLogSq v ≤ halfLogSq u := by linarith
    have hvsq : 0 < v ^ 2 := pow_pos hv 2
    have husq : 0 < u ^ 2 := pow_pos hu 2
    have hcross : halfLog v ≤ halfLog u / u ^ 2 * v ^ 2 :=
      (div_le_iff₀ hvsq).mp (by simpa [halfLogSq] using hsle)
    have hrew : halfLog u / u ^ 2 * v ^ 2 = halfLog u * v ^ 2 / u ^ 2 := by ring
    rw [hrew] at hcross
    have hprod : halfLog v * u ^ 2 ≤ halfLog u * v ^ 2 :=
      (le_div_iff₀ husq).mp hcross
    have hvdef : v = lam * u := rfl
    have hscale : halfLog v * u ^ 2 ≤ lam ^ 2 * halfLog u * u ^ 2 := by
      calc
        halfLog v * u ^ 2 ≤ halfLog u * v ^ 2 := hprod
        _ = halfLog u * (lam * u) ^ 2 := by rw [hvdef]
        _ = lam ^ 2 * halfLog u * u ^ 2 := by ring
    exact le_of_mul_le_mul_right hscale husq

/-- Linear tilt `β(1 + t k)` of the symmetric two-point reference. -/
noncomputable def symTilt (d t : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1) (a c : Fin 2) : ℝ :=
  mass (symRef d hd0 (le_of_lt hd1)) a c * (1 + t * symK a c)

lemma symTilt_00 (d t : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1) :
    symTilt d t hd0 hd1 0 0 = (1 + d) * (1 + 2 * t) / 4 := by
  unfold symTilt
  rw [sym_mass_00 d hd0 (le_of_lt hd1), symK_00]
  ring

lemma symTilt_01 (d t : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1) :
    symTilt d t hd0 hd1 0 1 = (1 - d) / 4 := by
  unfold symTilt
  rw [sym_mass_01 d hd0 (le_of_lt hd1), symK_01]
  ring

lemma symTilt_10 (d t : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1) :
    symTilt d t hd0 hd1 1 0 = (1 - d) / 4 := by
  unfold symTilt
  rw [sym_mass_10 d hd0 (le_of_lt hd1), symK_10]
  ring

lemma symTilt_11 (d t : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1) :
    symTilt d t hd0 hd1 1 1 = (1 + d) * (1 - 2 * t) / 4 := by
  unfold symTilt
  rw [sym_mass_11 d hd0 (le_of_lt hd1), symK_11]
  ring

lemma symTilt_row0 (d t : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1) :
    ∑ c, symTilt d t hd0 hd1 0 c = (1 + t * (1 + d)) / 2 := by
  rw [Fin.sum_univ_two, symTilt_00 d t hd0 hd1, symTilt_01 d t hd0 hd1]
  ring

lemma symTilt_row1 (d t : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1) :
    ∑ c, symTilt d t hd0 hd1 1 c = (1 - t * (1 + d)) / 2 := by
  rw [Fin.sum_univ_two, symTilt_10 d t hd0 hd1, symTilt_11 d t hd0 hd1]
  ring

lemma symTilt_col0 (d t : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1) :
    ∑ a, symTilt d t hd0 hd1 a 0 = (1 + t * (1 + d)) / 2 := by
  rw [Fin.sum_univ_two, symTilt_00 d t hd0 hd1, symTilt_10 d t hd0 hd1]
  ring

lemma symTilt_col1 (d t : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1) :
    ∑ a, symTilt d t hd0 hd1 a 1 = (1 - t * (1 + d)) / 2 := by
  rw [Fin.sum_univ_two, symTilt_01 d t hd0 hd1, symTilt_11 d t hd0 hd1]
  ring

lemma symTilt_klMarginal (d t : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1) (ht0 : 0 ≤ t) (ht1 : t < 1 / 2) :
    (∑ a, (∑ c, symTilt d t hd0 hd1 a c) *
        log ((∑ c, symTilt d t hd0 hd1 a c) / (1 / 2))) =
      halfLog (t * (1 + d)) := by
  have hs : t * (1 + d) < 1 := by
    have h1 : t * (1 + d) < (1 / 2) * (1 + d) :=
      mul_lt_mul_of_pos_right ht1 (by linarith)
    have h2 : (1 / 2) * (1 + d) < 1 := by linarith
    exact lt_trans h1 h2
  rw [Fin.sum_univ_two, symTilt_row0 d t hd0 hd1, symTilt_row1 d t hd0 hd1]
  have h0 : ((1 + t * (1 + d)) / 2) / (1 / 2) = 1 + t * (1 + d) := by
    field_simp
  have h1 : ((1 - t * (1 + d)) / 2) / (1 / 2) = 1 - t * (1 + d) := by
    field_simp
  rw [h0, h1]
  unfold halfLog
  ring

lemma symTilt_klColumn (d t : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1) (ht0 : 0 ≤ t) (ht1 : t < 1 / 2) :
    (∑ c, (∑ a, symTilt d t hd0 hd1 a c) *
        log ((∑ a, symTilt d t hd0 hd1 a c) / (1 / 2))) =
      halfLog (t * (1 + d)) := by
  have hs : t * (1 + d) < 1 := by
    have h1 : t * (1 + d) < (1 / 2) * (1 + d) :=
      mul_lt_mul_of_pos_right ht1 (by linarith)
    have h2 : (1 / 2) * (1 + d) < 1 := by linarith
    exact lt_trans h1 h2
  rw [Fin.sum_univ_two, symTilt_col0 d t hd0 hd1, symTilt_col1 d t hd0 hd1]
  have h0 : ((1 + t * (1 + d)) / 2) / (1 / 2) = 1 + t * (1 + d) := by
    field_simp
  have h1 : ((1 - t * (1 + d)) / 2) / (1 / 2) = 1 - t * (1 + d) := by
    field_simp
  rw [h0, h1]
  unfold halfLog
  ring

lemma symTilt_klJoint (d t : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1) (ht0 : 0 ≤ t) :
    ∑ a, ∑ c, symTilt d t hd0 hd1 a c *
        log (symTilt d t hd0 hd1 a c / mass (symRef d hd0 (le_of_lt hd1)) a c) =
      (1 + d) / 2 * halfLog (2 * t) := by
  have hd1' : d ≤ 1 := le_of_lt hd1
  have hm00 : mass (symRef d hd0 hd1') 0 0 ≠ 0 := by
    rw [sym_mass_00 d hd0 hd1']
    exact div_ne_zero (by linarith) (by norm_num)
  have hm01 : mass (symRef d hd0 hd1') 0 1 ≠ 0 := by
    rw [sym_mass_01 d hd0 hd1']
    exact div_ne_zero (by linarith) (by norm_num)
  have hm10 : mass (symRef d hd0 hd1') 1 0 ≠ 0 := by
    rw [sym_mass_10 d hd0 hd1']
    exact div_ne_zero (by linarith) (by norm_num)
  have hm11 : mass (symRef d hd0 hd1') 1 1 ≠ 0 := by
    rw [sym_mass_11 d hd0 hd1']
    exact div_ne_zero (by linarith) (by norm_num)
  have r00 : symTilt d t hd0 hd1 0 0 / mass (symRef d hd0 hd1') 0 0 = 1 + 2 * t := by
    unfold symTilt
    rw [symK_00]
    field_simp [hm00]
  have r01 : symTilt d t hd0 hd1 0 1 / mass (symRef d hd0 hd1') 0 1 = 1 := by
    unfold symTilt
    rw [symK_01]
    field_simp [hm01]
    ring
  have r10 : symTilt d t hd0 hd1 1 0 / mass (symRef d hd0 hd1') 1 0 = 1 := by
    unfold symTilt
    rw [symK_10]
    field_simp [hm10]
    ring
  have r11 : symTilt d t hd0 hd1 1 1 / mass (symRef d hd0 hd1') 1 1 = 1 - 2 * t := by
    unfold symTilt
    rw [symK_11]
    field_simp [hm11]
    ring
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, r00, r01, r10, r11, log_one,
    mul_zero, mul_zero, symTilt_00 d t hd0 hd1, symTilt_11 d t hd0 hd1]
  unfold halfLog
  ring

/-- On the symmetric family, the tilt that saturates the quadratic bound obeys the
global factor `1 + d`. -/
theorem sym_tilt_factorization (d t : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1) (ht0 : 0 ≤ t)
    (ht1 : t < 1 / 2) :
    let R := symRef d hd0 (le_of_lt hd1)
    let α := fun a c => mass R a c * (1 + t * symK a c)
    (∑ a, (∑ c, α a c) * log ((∑ c, α a c) / R.margA a)) +
        (∑ c, (∑ a, α a c) * log ((∑ a, α a c) / R.margC c)) ≤
      (1 + d) * ∑ a, ∑ c, α a c * log (α a c / mass R a c) := by
  change (∑ a, (∑ c, symTilt d t hd0 hd1 a c) *
      log ((∑ c, symTilt d t hd0 hd1 a c) /
        (symRef d hd0 (le_of_lt hd1)).margA a)) +
      (∑ c, (∑ a, symTilt d t hd0 hd1 a c) *
        log ((∑ a, symTilt d t hd0 hd1 a c) /
          (symRef d hd0 (le_of_lt hd1)).margC c)) ≤
    (1 + d) * ∑ a, ∑ c, symTilt d t hd0 hd1 a c *
      log (symTilt d t hd0 hd1 a c / mass (symRef d hd0 (le_of_lt hd1)) a c)
  have hmarg : ∀ a : Fin 2, (symRef d hd0 (le_of_lt hd1)).margA a = 1 / 2 := by
    intro a
    simp [symRef]
  have hmargC : ∀ c : Fin 2, (symRef d hd0 (le_of_lt hd1)).margC c = 1 / 2 := by
    intro c
    simp [symRef]
  simp_rw [hmarg, hmargC]
  rw [symTilt_klMarginal d t hd0 hd1 ht0 ht1, symTilt_klColumn d t hd0 hd1 ht0 ht1,
    symTilt_klJoint d t hd0 hd1 ht0]
  have hu : 2 * t < 1 := by linarith
  have hlam : (1 + d) / 2 ≤ 1 := by linarith
  have hphi := halfLog_ratio (by linarith : 0 ≤ (1 + d) / 2) hlam (by linarith : 0 ≤ 2 * t) hu
  have harg : (1 + d) / 2 * (2 * t) = t * (1 + d) := by ring
  rw [harg] at hphi
  calc
    halfLog (t * (1 + d)) + halfLog (t * (1 + d))
        = 2 * halfLog (t * (1 + d)) := by ring
    _ ≤ 2 * (((1 + d) / 2) ^ 2 * halfLog (2 * t)) :=
      mul_le_mul_of_nonneg_left hphi (by norm_num)
    _ = (1 + d) * ((1 + d) / 2 * halfLog (2 * t)) := by ring

/-- The bias of the symmetric exponential tilt is at most the hyperbolic tangent
of `(1 + d) s`. For `0 ≤ γ ≤ 1` and `0 ≤ θ`,
`sinh θ / (cosh θ + γ) ≤ tanh (θ / (1 + γ))`. -/
lemma sinh_ratio_le_tanh {γ θ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hθ : 0 ≤ θ) :
    sinh θ / (cosh θ + γ) ≤ tanh (θ / (1 + γ)) := by
  have hγden : 0 < 1 + γ := by linarith
  set η : ℝ := 1 / (1 + γ) with hη
  have hηpos : 0 < η := by rw [hη]; exact div_pos one_pos hγden
  have hηhalf : 1 / 2 ≤ η := by
    rw [hη, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hγden]
    linarith
  have hη_le : η ≤ 1 := by
    rw [hη, div_le_one hγden]
    linarith
  have hcancel : η * γ = 1 - η := by
    rw [hη]
    field_simp
    ring
  let G : ℝ → ℝ := fun t => sinh (η * t) * (cosh t + γ) - sinh t * cosh (η * t)
  have hG0 : G 0 = 0 := by simp [G, sinh_zero, cosh_zero]
  have hderiv : ∀ u,
      HasDerivAt G ((1 - η) * (cosh (η * u) - cosh ((1 - η) * u))) u := by
    intro u
    have hsinhη := (hasDerivAt_sinh (η * u)).comp u (hasDerivAt_const_mul η)
    have hcoshη := (hasDerivAt_cosh (η * u)).comp u (hasDerivAt_const_mul η)
    have hlin := (hasDerivAt_cosh u).add (hasDerivAt_const u γ)
    have hraw := (hsinhη.mul hlin).sub ((hasDerivAt_sinh u).mul hcoshη)
    refine (hraw.congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp only [Pi.add_apply, Function.comp_apply]
      have hdist :
          cosh (η * u) * η * (cosh u + γ) =
            cosh (η * u) * η * cosh u + cosh (η * u) * (η * γ) := by ring
      rw [hdist, hcancel, show (1 - η) * u = u - η * u by ring, cosh_sub]
      ring
    · apply Filter.EventuallyEq.of_eq
      funext t
      simp [G, Function.comp_apply]
  rcases eq_or_lt_of_le hθ with rfl | hθpos
  · simp [sinh_zero, tanh_eq_sinh_div_cosh, cosh_zero]
  · have hcont : ContinuousOn G (Set.Icc 0 θ) := fun x _ =>
      (hderiv x).continuousAt.continuousWithinAt
    have hff : ∀ x ∈ Set.Ioo 0 θ,
        HasDerivAt G ((1 - η) * (cosh (η * x) - cosh ((1 - η) * x))) x :=
      fun x _ => hderiv x
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope G
      (fun x => (1 - η) * (cosh (η * x) - cosh ((1 - η) * x))) hθpos hcont hff
    have hcosh : cosh ((1 - η) * c) ≤ cosh (η * c) := by
      rw [cosh_le_cosh]
      have hnonneg : 0 ≤ (1 - η) * c := mul_nonneg (by linarith) (le_of_lt hc.1)
      have hηc : 0 ≤ η * c := mul_nonneg (le_of_lt hηpos) (le_of_lt hc.1)
      rw [abs_of_nonneg hnonneg, abs_of_nonneg hηc]
      exact mul_le_mul_of_nonneg_right (by linarith : 1 - η ≤ η) (le_of_lt hc.1)
    have hnn : 0 ≤ (1 - η) * (cosh (η * c) - cosh ((1 - η) * c)) :=
      mul_nonneg (by linarith) (sub_nonneg.mpr hcosh)
    have hquot : 0 ≤ (G θ - G 0) / (θ - 0) := hnn.trans_eq hslope
    have hmul : 0 ≤ (G θ - G 0) / (θ - 0) * (θ - 0) :=
      mul_nonneg hquot (le_of_lt (sub_pos.mpr hθpos))
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hθpos.ne'), hG0, sub_zero] at hmul
    have hdenpos : 0 < cosh θ + γ := by linarith [one_le_cosh θ]
    have hcoshpos : 0 < cosh (η * θ) := by linarith [one_le_cosh (η * θ)]
    have hscale : η * θ = θ / (1 + γ) := by rw [hη]; field_simp
    rw [tanh_eq_sinh_div_cosh, ← hscale, div_le_div_iff₀ hdenpos hcoshpos]
    exact sub_nonneg.mp (by simpa [G] using hmul)

/-- `(1 - d) / (1 + d)` on the symmetric reference. -/
noncomputable def symExpGamma (d : ℝ) : ℝ := (1 - d) / (1 + d)

/-- Normalizer of `β exp(s (h(a) + h(c)))` on the symmetric `Fin 2` reference. -/
noncomputable def symExpZ (d s : ℝ) : ℝ :=
  ((1 + d) * cosh (2 * s) + (1 - d)) / 2

/-- Marginal bias `2 α_A(0) - 1` of that exponential tilt. -/
noncomputable def symExpBias (d s : ℝ) : ℝ :=
  sinh (2 * s) / (cosh (2 * s) + symExpGamma d)

/-- Derivative of `symExpBias`. -/
noncomputable def symExpBiasDeriv (d s : ℝ) : ℝ :=
  2 * (1 + symExpGamma d * cosh (2 * s)) / (cosh (2 * s) + symExpGamma d) ^ 2

/-- Joint divergence `2 s x(s) - log Z(s)`. -/
noncomputable def symExpD (d s : ℝ) : ℝ :=
  2 * s * symExpBias d s - log (symExpZ d s)

/-- `(1 + d) D - 2 φ(x)`. -/
noncomputable def symExpL (d s : ℝ) : ℝ :=
  (1 + d) * symExpD d s - 2 * halfLog (symExpBias d s)

lemma symExp_den_pos {d : ℝ} (s : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1) :
    0 < cosh (2 * s) + symExpGamma d := by
  have hγ : 0 ≤ symExpGamma d := by
    unfold symExpGamma
    exact div_nonneg (by linarith) (by linarith)
  linarith [one_le_cosh (2 * s), hγ]

lemma symExpZ_pos {d : ℝ} (s : ℝ) (hd0 : 0 ≤ d) (_hd1 : d < 1) : 0 < symExpZ d s := by
  unfold symExpZ
  have hnum : 0 < (1 + d) * cosh (2 * s) + (1 - d) := by
    nlinarith [one_le_cosh (2 * s), hd0]
  exact div_pos hnum (by norm_num)

lemma symExpBias_mem {d s : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) (hs : 0 ≤ s) :
    0 ≤ symExpBias d s ∧ symExpBias d s < 1 := by
  have hden := symExp_den_pos s hd0 hd1
  have hsinh : 0 ≤ sinh (2 * s) := sinh_nonneg_iff.mpr (by linarith)
  refine ⟨?_, ?_⟩
  · unfold symExpBias
    exact div_nonneg hsinh (le_of_lt hden)
  · unfold symExpBias
    rw [div_lt_one hden]
    have hγ : 0 ≤ symExpGamma d := by
      unfold symExpGamma
      exact div_nonneg (by linarith) (by linarith)
    have hsub : cosh (2 * s) - sinh (2 * s) = exp (-(2 * s)) := cosh_sub_sinh (2 * s)
    linarith [exp_pos (-(2 * s)), hsub, hγ]

/-- The symmetric exponential bias is at most `tanh ((1 + d) s)`. -/
lemma symExp_bias_le {d s : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) (hs : 0 ≤ s) :
    symExpBias d s ≤ tanh ((1 + d) * s) := by
  unfold symExpBias symExpGamma
  have hγ0 : 0 ≤ (1 - d) / (1 + d) := div_nonneg (by linarith) (by linarith)
  have hγ1 : (1 - d) / (1 + d) ≤ 1 := by
    rw [div_le_one (by linarith : (0 : ℝ) < 1 + d)]
    linarith
  have h := sinh_ratio_le_tanh hγ0 hγ1 (by linarith : 0 ≤ 2 * s)
  have hscale : (2 * s) / (1 + (1 - d) / (1 + d)) = (1 + d) * s := by
    have hpos : (0 : ℝ) < 1 + d := by linarith
    field_simp [hpos]
    ring
  rw [hscale] at h
  exact h

/-- `artanh` of that bias is at most `(1 + d) s`. -/
lemma symExp_artanh_le {d s : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) (hs : 0 ≤ s) :
    artanh (symExpBias d s) ≤ (1 + d) * s := by
  have hmem := symExpBias_mem hd0 hd1 hs
  have htan : tanh ((1 + d) * s) < 1 := tanh_lt_one _
  have hcmp := artanh_le_artanh (by linarith : -1 < symExpBias d s) htan
    (symExp_bias_le hd0 hd1 hs)
  rwa [artanh_tanh] at hcmp

lemma symExpBiasDeriv_nonneg {d : ℝ} (s : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1) :
    0 ≤ symExpBiasDeriv d s := by
  unfold symExpBiasDeriv
  have hden : 0 ≤ (cosh (2 * s) + symExpGamma d) ^ 2 := sq_nonneg _
  have hγ : 0 ≤ symExpGamma d := by
    unfold symExpGamma
    exact div_nonneg (by linarith) (by linarith)
  have hnum : 0 ≤ 2 * (1 + symExpGamma d * cosh (2 * s)) := by
    nlinarith [one_le_cosh (2 * s), hγ]
  exact div_nonneg hnum hden

lemma hasDerivAt_symExpBias {d : ℝ} (s : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1) :
    HasDerivAt (symExpBias d) (symExpBiasDeriv d s) s := by
  have hden_ne : cosh (2 * s) + symExpGamma d ≠ 0 := ne_of_gt (symExp_den_pos s hd0 hd1)
  have hsinh := (hasDerivAt_sinh (2 * s)).comp s (hasDerivAt_const_mul (2 : ℝ))
  have hcosh := (hasDerivAt_cosh (2 * s)).comp s (hasDerivAt_const_mul (2 : ℝ))
  have hden := hcosh.add (hasDerivAt_const s (symExpGamma d))
  have hraw := hsinh.div hden hden_ne
  refine (hraw.congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp only [Pi.add_apply, Function.comp_apply]
    unfold symExpBiasDeriv
    have hsq := cosh_sq_sub_sinh_sq (2 * s)
    have hnum :
        cosh (2 * s) * 2 * (cosh (2 * s) + symExpGamma d) -
            sinh (2 * s) * (sinh (2 * s) * 2 + 0) =
          2 * (1 + symExpGamma d * cosh (2 * s)) := by
      calc
        cosh (2 * s) * 2 * (cosh (2 * s) + symExpGamma d) -
            sinh (2 * s) * (sinh (2 * s) * 2 + 0)
          = 2 * (cosh (2 * s) ^ 2 - sinh (2 * s) ^ 2 + symExpGamma d * cosh (2 * s)) := by ring
        _ = 2 * (1 + symExpGamma d * cosh (2 * s)) := by rw [hsq]
    rw [hnum]
  · apply Filter.EventuallyEq.of_eq
    funext t
    simp [symExpBias, Function.comp_apply, Pi.add_apply, Pi.div_apply]

lemma hasDerivAt_symExpD {d : ℝ} (s : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1) :
    HasDerivAt (symExpD d) (2 * s * symExpBiasDeriv d s) s := by
  have hbias := hasDerivAt_symExpBias s hd0 hd1
  have htwo := (hasDerivAt_id s).const_mul (2 : ℝ)
  have hprod := htwo.mul hbias
  have hcosh := (hasDerivAt_cosh (2 * s)).comp s (hasDerivAt_const_mul (2 : ℝ))
  have hmul := hcosh.const_mul (1 + d)
  have hsum := hmul.add (hasDerivAt_const s (1 - d))
  have hhalf := hsum.const_mul ((1 : ℝ) / 2)
  have hlog := hhalf.log (by
    have hval :
        (1 / 2) * ((1 + d) * cosh (2 * s) + (1 - d)) = symExpZ d s := by
      unfold symExpZ
      ring
    simp only [Pi.add_apply, Function.comp_apply]
    rw [hval]
    exact ne_of_gt (symExpZ_pos s hd0 hd1))
  have hlog' : HasDerivAt (fun y => log (symExpZ d y)) (2 * symExpBias d s) s := by
    refine (hlog.congr_deriv ?_).congr_of_eventuallyEq ?_
    · unfold symExpBias symExpGamma
      simp only [Pi.add_apply, Function.comp_apply]
      have hden : (1 - d) / (1 + d) + cosh (2 * s) ≠ 0 := by
        rw [add_comm]
        exact ne_of_gt (symExp_den_pos s hd0 hd1)
      have hpos : (0 : ℝ) < 1 + d := by linarith
      have hZ_ne : (1 + d) * cosh (2 * s) + (1 - d) ≠ 0 := by
        have hz := symExpZ_pos s hd0 hd1
        unfold symExpZ at hz
        exact ne_of_gt (by linarith)
      field_simp [hden, hpos, hZ_ne] <;> ring
    · apply Filter.EventuallyEq.of_eq
      funext t
      apply congrArg log
      unfold symExpZ
      simp only [Pi.add_apply, Function.comp_apply]
      ring
  have hraw := hprod.sub hlog'
  refine (hraw.congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp only [id_eq]
    ring
  · apply Filter.EventuallyEq.of_eq
    funext t
    unfold symExpD
    simp only [Pi.sub_apply, Pi.mul_apply, id_eq]

lemma hasDerivAt_symExpL {d s : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) (hs : 0 ≤ s) :
    HasDerivAt (symExpL d)
      (2 * symExpBiasDeriv d s * ((1 + d) * s - artanh (symExpBias d s))) s := by
  have hD := (hasDerivAt_symExpD s hd0 hd1).const_mul (1 + d)
  have hmem := symExpBias_mem hd0 hd1 hs
  have habs : |symExpBias d s| < 1 := by
    rw [abs_of_nonneg hmem.1]
    exact hmem.2
  have hphi := (hasDerivAt_halfLog habs).comp s (hasDerivAt_symExpBias s hd0 hd1)
  have hart :
      (1 / 2) * log ((1 + symExpBias d s) / (1 - symExpBias d s)) =
        artanh (symExpBias d s) := by
    have hI : symExpBias d s ∈ Set.Icc (-1) 1 := ⟨by linarith [hmem.1], le_of_lt hmem.2⟩
    exact (artanh_eq_half_log hI).symm
  have hphi' : HasDerivAt (fun y => halfLog (symExpBias d y))
      (artanh (symExpBias d s) * symExpBiasDeriv d s) s := by
    refine (hphi.congr_deriv ?_).congr_of_eventuallyEq ?_
    · rw [hart]
    · apply Filter.EventuallyEq.of_eq
      funext t
      rfl
  have hraw := hD.sub (hphi'.const_mul (2 : ℝ))
  refine (hraw.congr_deriv ?_).congr_of_eventuallyEq ?_
  · ring
  · apply Filter.EventuallyEq.of_eq
    funext t
    unfold symExpL
    simp only [Pi.sub_apply]

lemma symExpL_zero {d : ℝ} (_hd0 : 0 ≤ d) (_hd1 : d < 1) : symExpL d 0 = 0 := by
  have hZ : symExpZ d 0 = 1 := by
    unfold symExpZ
    simp [cosh_zero]
  have hB : symExpBias d 0 = 0 := by
    unfold symExpBias
    simp [sinh_zero]
  unfold symExpL symExpD
  rw [hZ, hB, halfLog_zero, log_one]
  ring

/-- On the symmetric exponential family, `2 φ(x(s)) ≤ (1 + d) D` for `s ≥ 0`. -/
theorem symExpL_nonneg {d s : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) (hs : 0 ≤ s) :
    0 ≤ symExpL d s := by
  rcases eq_or_lt_of_le hs with rfl | hspos
  · simp [symExpL_zero hd0 hd1]
  · have hcont : ContinuousOn (symExpL d) (Set.Icc 0 s) := fun x hx =>
      (hasDerivAt_symExpL hd0 hd1 hx.1).continuousAt.continuousWithinAt
    have hff : ∀ x ∈ Set.Ioo 0 s, HasDerivAt (symExpL d)
        (2 * symExpBiasDeriv d x * ((1 + d) * x - artanh (symExpBias d x))) x :=
      fun x hx => hasDerivAt_symExpL hd0 hd1 (le_of_lt hx.1)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (symExpL d)
      (fun x => 2 * symExpBiasDeriv d x * ((1 + d) * x - artanh (symExpBias d x)))
      hspos hcont hff
    have hgap : 0 ≤ (1 + d) * c - artanh (symExpBias d c) := by
      linarith [symExp_artanh_le hd0 hd1 (le_of_lt hc.1)]
    have hnn : 0 ≤ 2 * symExpBiasDeriv d c * ((1 + d) * c - artanh (symExpBias d c)) :=
      mul_nonneg (mul_nonneg (by norm_num) (symExpBiasDeriv_nonneg c hd0 hd1)) hgap
    have hquot : 0 ≤ (symExpL d s - symExpL d 0) / (s - 0) := hnn.trans_eq hslope
    have hmul : 0 ≤ (symExpL d s - symExpL d 0) / (s - 0) * (s - 0) :=
      mul_nonneg hquot (le_of_lt (sub_pos.mpr hspos))
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hspos.ne'), symExpL_zero hd0 hd1, sub_zero] at hmul
    exact hmul

end QuantumInformationStructures.StrongEntropyDecomposition
