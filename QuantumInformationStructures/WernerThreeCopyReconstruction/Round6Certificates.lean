import QuantumInformationStructures.WernerThreeCopyReconstruction.Basic
import QuantumInformationStructures.Papers.WernerCurve26.Endpoints

/-!

# Round 6 two-body and three-body conditional certificates

Recovered from an earlier research version.
The source was not an elaborated valid module. This file preserves its complete
43 public-declaration increment and adapts its local helper closure. In particular,
the rank-two three-body endpoint inequalities remain assumptions; this does not
prove the qutrit full-domain reconstruction or the separate 37/80 uniform task.
-/

set_option autoImplicit false

open scoped BigOperators ComplexOrder InnerProductSpace
open Matrix QuantumInformationStructures.Papers.WernerCurve26

namespace QuantumInformationStructures.WernerThreeCopyReconstruction

private theorem ofReal_cpx_nonneg {c : ℝ} (hc : 0 ≤ c) : 0 ≤ (((c : ℝ)) : ℂ) := by
  rw [Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im]
  simpa using hc

private theorem star_two : star ((2 : ℂ)) = 2 := by norm_num

private theorem sum_propIndicator_eq {d : ℕ} (a : Fin d) :
    ∑ x : Fin d, propIndicator (x = a) = 1 := by
  simp only [propIndicator]
  exact Fintype.sum_ite_eq' a (fun _ => 1)

private theorem sum_mul_prod {m n : Type*} [Fintype m] [Fintype n] (F : m → ℂ) (g : n → ℂ) :
    ∑ x : m, ∑ y : n, F x * g y = (∑ x : m, F x) * (∑ y : n, g y) := by
  have h : ∀ x : m, ∑ y : n, F x * g y = F x * ∑ y : n, g y := by
    intro x
    calc ∑ y : n, F x * g y = ∑ y : n, F x * g y := rfl
      _ = F x * ∑ y : n, g y := by rw [← Finset.mul_sum]
  simp only [h]
  calc ∑ x : m, F x * ∑ y : n, g y = (∑ x : m, F x) * ∑ y : n, g y := by
        rw [← Finset.sum_mul]
    _ = (∑ x : m, F x) * (∑ y : n, g y) := rfl

private theorem ofReal_neg_pow_one (α : ℝ) :
    ((((-α : ℝ)^1 : ℝ) : ℂ)) = -(((α : ℝ)) : ℂ) := by
  rw [pow_one, Complex.ofReal_neg]

private theorem ofReal_neg_pow_two (α : ℝ) :
    ((((-α : ℝ)^2 : ℝ) : ℂ)) = (((α : ℝ)) : ℂ) * (((α : ℝ)) : ℂ) := by
  rw [pow_two, Complex.ofReal_mul, Complex.ofReal_neg]
  ring

private theorem ofReal_neg_pow_three (α : ℝ) :
    ((((-α : ℝ)^3 : ℝ) : ℂ))
      = -((((α : ℝ)) : ℂ) * (((α : ℝ)) : ℂ) * (((α : ℝ)) : ℂ)) := by
  rw [pow_three, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_neg]
  ring

private theorem frobSq_eq_ofReal {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℂ) :
    frobSq M = ((∑ p : m × n, Complex.normSq (M p.1 p.2) : ℝ) : ℂ) := by
  have h : ∀ p : m × n, star (M p.1 p.2) * M p.1 p.2
      = (((Complex.normSq (M p.1 p.2) : ℝ)) : ℂ) := by
    intro p
    rw [Complex.normSq_eq_conj_mul_self]
    simp
  simp only [frobSq, h]
  rw [Complex.ofReal_sum]

private theorem siteForm_rank_real_ge {d : ℕ} {k : ℕ} {α : ℝ} (hα0 : 0 ≤ α)
    (c : Matrix (Fin d) (Fin d) ℂ) (hr : c.rank ≤ k) :
    (1 - (k : ℝ) * α) * (∑ p : Fin d × Fin d, Complex.normSq (c p.1 p.2))
      ≤ (∑ p : Fin d × Fin d, Complex.normSq (c p.1 p.2))
          - α * Complex.normSq (Matrix.trace c) := by
  have h := siteForm_rank_ge hα0 c hr
  have hL : star (Matrix.trace c) * Matrix.trace c
      = ((Complex.normSq (Matrix.trace c) : ℝ) : ℂ) := by
    rw [Complex.normSq_eq_conj_mul_self]
    simp
  rw [hL, frobSq_eq_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_sub, Complex.real_le_real] at h
  exact h

/-! ### Sixth block: two-body sharp bound and endpoint reductions

Round 6 (non-product separation attack).  The two-body companion of the
problem's quadratic form is
`q2_α(C) = ‖C‖²_F − α(‖Tr₁C‖²_F + ‖Tr₂C‖²_F) + α²|tr C|²`,
and its sharp rank-≤2 constant is `(1−2α)(1−α)`, attained by the two-body
achiever `E_{aa} ⊗ (E_{aa} + E_{bb})`.  The structural contribution of this
block is the *endpoint certificate reduction*: for every `α ∈ [0, 1/2]` the
deficit `q2_α(C) − (1−2α)(1−α)‖C‖²` is `α` times a quantity affine in `α`,
so the bound on the whole interval follows from two α-free endpoint
inequalities
`(i)  ‖Tr₁C‖² + ‖Tr₂C‖² ≤ 3‖C‖²` and
`(ii) ‖Tr₁C‖² + ‖Tr₂C‖² ≤ 2‖C‖² + ½|tr C|²`
via the convex-combination identity
`φ(α) = (1−2α)·φ(0) + 2α·φ(1/2)`
(`q2Form_ge_of_endpoints`).  The same construction in the Bernstein basis of
`t = 2α` reduces the problem's three-body sharp bound to three α-free endpoint
inequalities (`qForm_ge_of_endpoints`); all five endpoint inequalities are
saturated exactly by the respective achievers, and all are verified over
exact rationals on random Schmidt-form rank-≤2 samples in
the diagnostic script (checks 8 and 9).  The
endpoints are proved outright here for rank-one operators of arbitrary outer
shape (`frobSq_bptrace1_vecOuter_le` and its site-2 twin), giving the first
fully general non-product separation statement of the line
(`q2Form_ge_sharp_vecOuter`: every rank-one two-body operator, product or
not, meets the two-body sharp curve). -/

/-- Trace as an explicit diagonal sum, over an arbitrary index type (the
existing `trace_eq_sum` is fixed to single-site square matrices). -/
private theorem trace_eq_sum' {m : Type*} [Fintype m] (c : Matrix m m ℂ) :
    Matrix.trace c = ∑ x : m, c x x := by
  simp only [Matrix.trace, Matrix.diag_apply]

/-- Two-body site-1 partial trace: contract the first row index with the
first column index.  Rows/columns of a two-body operator are pairs `(a₁, a₂)`
of site indices, and `Tr₁` keeps site 2. -/
noncomputable def bptrace1 {m n : Type*} [Fintype m] [Fintype n]
    (C : Matrix (m × n) (m × n) ℂ) : Matrix n n ℂ :=
  Matrix.of fun i j => ∑ x : m, C (x, i) (x, j)

/-- Two-body site-2 partial trace: contract the second row index with the
second column index, keeping site 1. -/
noncomputable def bptrace2 {m n : Type*} [Fintype m] [Fintype n]
    (C : Matrix (m × n) (m × n) ℂ) : Matrix m m ℂ :=
  Matrix.of fun i j => ∑ y : n, C (i, y) (j, y)

theorem bptrace1_apply {m n : Type*} [Fintype m] [Fintype n]
    (C : Matrix (m × n) (m × n) ℂ) (i j : n) :
    bptrace1 C i j = ∑ x : m, C (x, i) (x, j) := rfl

theorem bptrace2_apply {m n : Type*} [Fintype m] [Fintype n]
    (C : Matrix (m × n) (m × n) ℂ) (i j : m) :
    bptrace2 C i j = ∑ y : n, C (i, y) (j, y) := rfl

theorem bptrace1_smul {m n : Type*} [Fintype m] [Fintype n] (c : ℂ)
    (C : Matrix (m × n) (m × n) ℂ) :
    bptrace1 (c • C) = c • bptrace1 C := by
  ext i j
  simp [bptrace1, Finset.mul_sum]

theorem bptrace2_smul {m n : Type*} [Fintype m] [Fintype n] (c : ℂ)
    (C : Matrix (m × n) (m × n) ℂ) :
    bptrace2 (c • C) = c • bptrace2 C := by
  ext i j
  simp [bptrace2, Finset.mul_sum]

/-- **The two-body quadratic form.**
`q2_α(C) = Σ_{S ⊆ {1,2}} (−α)^|S| ‖Tr_S C‖²_F` expanded by subset
cardinality: the empty-set term, the two single-site partial traces and the
full trace.  On Kronecker products it factorizes (`q2Form_kron2`); its sharp
rank-≤2 lower bound `(1−2α)(1−α)` is carried by the endpoint reduction
`q2Form_ge_of_endpoints`. -/
noncomputable def q2Form (d : ℕ) (α : ℝ)
    (C : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) : ℂ :=
  frobSq C
    + ((((-α : ℝ)^1 : ℝ) : ℂ)
      * (frobSq (bptrace1 C) + frobSq (bptrace2 C)))
    + ((((-α : ℝ)^2 : ℝ) : ℂ)
      * (star (Matrix.trace C) * Matrix.trace C))

/-- **Structural lemma (`S = ∅` term).**  At `α = 0` only the empty-set term
survives: `q2_0(C) = ‖C‖_F²`. -/
theorem q2Form_zero_alpha (d : ℕ)
    (C : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    q2Form d 0 C = frobSq C := by
  simp [q2Form, pow_one, pow_two, neg_zero, zero_mul]

/-- Site-1 partial trace of a two-site Kronecker product:
`Tr₁(c₁ ⊗ c₂) = (tr c₁) • c₂`. -/
theorem bptrace1_kron2 {m n : Type*} [Fintype m] [Fintype n]
    (c₁ : Matrix m m ℂ) (c₂ : Matrix n n ℂ) :
    bptrace1 (kron2 c₁ c₂) = (Matrix.trace c₁) • c₂ := by
  ext i j
  have hterm : ∀ x : m, kron2 c₁ c₂ (x, i) (x, j) = c₁ x x * c₂ i j := by
    intro x
    simp only [kron2_apply]
  show ∑ x : m, kron2 c₁ c₂ (x, i) (x, j) = Matrix.trace c₁ * c₂ i j
  rw [Finset.sum_congr rfl (fun x _ => hterm x), ← Finset.sum_mul, trace_eq_sum']

/-- Site-2 partial trace of a two-site Kronecker product:
`Tr₂(c₁ ⊗ c₂) = (tr c₂) • c₁`. -/
theorem bptrace2_kron2 {m n : Type*} [Fintype m] [Fintype n]
    (c₁ : Matrix m m ℂ) (c₂ : Matrix n n ℂ) :
    bptrace2 (kron2 c₁ c₂) = (Matrix.trace c₂) • c₁ := by
  ext i j
  have hterm : ∀ y : n, kron2 c₁ c₂ (i, y) (j, y) = c₂ y y * c₁ i j := by
    intro y
    simp only [kron2_apply]
    ring
  show ∑ y : n, kron2 c₁ c₂ (i, y) (j, y) = Matrix.trace c₂ * c₁ i j
  rw [Finset.sum_congr rfl (fun y _ => hterm y), ← Finset.sum_mul, trace_eq_sum']

/-- The trace multiplies over the two-site Kronecker product. -/
theorem trace_kron2 {m n : Type*} [Fintype m] [Fintype n]
    (c₁ : Matrix m m ℂ) (c₂ : Matrix n n ℂ) :
    Matrix.trace (kron2 c₁ c₂) = Matrix.trace c₁ * Matrix.trace c₂ := by
  rw [trace_eq_sum', trace_eq_sum', trace_eq_sum']
  simp only [kron2_apply, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- **Product factorization of the two-body quadratic form.**
`q2_α(c₁ ⊗ c₂) = (‖c₁‖²_F − α|tr c₁|²)(‖c₂‖²_F − α|tr c₂|²)`, the two-site
companion of `qForm_kron3` (numerics check 8b). -/
theorem q2Form_kron2 (d : ℕ) (α : ℝ) (c₁ c₂ : Matrix (Fin d) (Fin d) ℂ) :
    q2Form d α (kron2 c₁ c₂)
      = (frobSq c₁ - (((α : ℝ)) : ℂ) * (star (Matrix.trace c₁) * Matrix.trace c₁))
          * (frobSq c₂ - (((α : ℝ)) : ℂ) * (star (Matrix.trace c₂) * Matrix.trace c₂)) := by
  have h1 : frobSq (bptrace1 (kron2 c₁ c₂))
      = (star (Matrix.trace c₁) * Matrix.trace c₁) * frobSq c₂ := by
    rw [bptrace1_kron2, frobSq_smul]
  have h2 : frobSq (bptrace2 (kron2 c₁ c₂))
      = (star (Matrix.trace c₂) * Matrix.trace c₂) * frobSq c₁ := by
    rw [bptrace2_kron2, frobSq_smul]
  have h12 : star (Matrix.trace (kron2 c₁ c₂)) * Matrix.trace (kron2 c₁ c₂)
      = (star (Matrix.trace c₁) * Matrix.trace c₁)
          * (star (Matrix.trace c₂) * Matrix.trace c₂) := by
    rw [trace_kron2, star_mul]
    ring
  simp only [q2Form]
  rw [frobSq_kron2, h1, h2, h12, ofReal_neg_pow_one, ofReal_neg_pow_two]
  ring

/-- The single-site matrix unit `E_{aa}` (value `1` at `(a,a)`). -/
def siteUnit (d : ℕ) (a : Fin d) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j => propIndicator (i = a ∧ j = a)

/-- The two-anchor single-site diagonal `E_{aa} + E_{bb}`. -/
def siteUnit2 (d : ℕ) (a b : Fin d) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j => propIndicator ((i = a ∧ j = a) ∨ (i = b ∧ j = b))

theorem siteUnit_apply (d : ℕ) (a : Fin d) (i j : Fin d) :
    siteUnit d a i j = propIndicator (i = a ∧ j = a) := rfl

theorem siteUnit2_apply (d : ℕ) (a b : Fin d) (i j : Fin d) :
    siteUnit2 d a b i j = propIndicator ((i = a ∧ j = a) ∨ (i = b ∧ j = b)) := rfl

theorem frobSq_siteUnit (d : ℕ) (a : Fin d) : frobSq (siteUnit d a) = 1 := by
  have h : ∀ r : (Fin d) × (Fin d),
      star (siteUnit d a r.1 r.2) * siteUnit d a r.1 r.2
        = propIndicator (r.1 = a) * propIndicator (r.2 = a) := by
    intro r
    rw [siteUnit_apply, star_propIndicator, propIndicator_mul_self,
      ← propIndicator_mul]
  show ∑ r : (Fin d) × (Fin d),
      star (siteUnit d a r.1 r.2) * siteUnit d a r.1 r.2 = 1
  rw [Finset.sum_congr rfl (fun r _ => h r)]
  simp only [Fintype.sum_prod_type]
  rw [sum_mul_prod (F := fun x : Fin d => propIndicator (x = a))
      (g := fun y : Fin d => propIndicator (y = a)),
    sum_propIndicator_eq]
  norm_num

theorem frobSq_siteUnit2 (d : ℕ) (a b : Fin d) (hab : a ≠ b) :
    frobSq (siteUnit2 d a b) = 2 := by
  have h : ∀ r : (Fin d) × (Fin d),
      star (siteUnit2 d a b r.1 r.2) * siteUnit2 d a b r.1 r.2
        = propIndicator (r.1 = a) * propIndicator (r.2 = a)
            + propIndicator (r.1 = b) * propIndicator (r.2 = b) := by
    intro r
    rw [siteUnit2_apply, star_propIndicator, propIndicator_mul_self]
    by_cases h1 : r.1 = a
    · have h1' : r.1 ≠ b := fun h => hab (h1.symm.trans h)
      by_cases h2 : r.2 = a
      · simp [propIndicator, h1, h2, hab]
      · by_cases h3 : r.2 = b
        · simp [propIndicator, h1, h3, Ne.symm hab]
        · simp [propIndicator, h1, h2, h3]
    · by_cases h1' : r.1 = b
      · have h2 : r.1 ≠ a := fun h => h1 h
        by_cases h3 : r.2 = b
        · simp [propIndicator, h1', h3, Ne.symm hab]
        · simp [propIndicator, h1', h3, Ne.symm hab]
      · by_cases h2 : r.2 = a
        · simp [propIndicator, h1, h1', h2]
        · by_cases h3 : r.2 = b
          · simp [propIndicator, h1, h1', h3, Ne.symm hab]
          · simp [propIndicator, h1, h1', h2, h3]
  show ∑ r : (Fin d) × (Fin d),
      star (siteUnit2 d a b r.1 r.2) * siteUnit2 d a b r.1 r.2 = 2
  rw [Finset.sum_congr rfl (fun r _ => h r), Finset.sum_add_distrib]
  simp only [Fintype.sum_prod_type]
  rw [sum_mul_prod (F := fun x : Fin d => propIndicator (x = a))
      (g := fun y : Fin d => propIndicator (y = a)),
    sum_mul_prod (F := fun x : Fin d => propIndicator (x = b))
      (g := fun y : Fin d => propIndicator (y = b)),
    sum_propIndicator_eq, sum_propIndicator_eq]
  norm_num

theorem trace_siteUnit (d : ℕ) (a : Fin d) : Matrix.trace (siteUnit d a) = 1 := by
  rw [trace_eq_sum']
  have h : ∀ i : Fin d, siteUnit d a i i = propIndicator (i = a) := by
    intro i
    by_cases hi : i = a <;> simp [siteUnit_apply, propIndicator, hi]
  rw [Finset.sum_congr rfl (fun i _ => h i), sum_propIndicator_eq]

theorem trace_siteUnit2 (d : ℕ) (a b : Fin d) (hab : a ≠ b) :
    Matrix.trace (siteUnit2 d a b) = 2 := by
  rw [trace_eq_sum']
  have h : ∀ i : Fin d, siteUnit2 d a b i i
      = propIndicator (i = a) + propIndicator (i = b) := by
    intro i
    rw [siteUnit2_apply]
    by_cases h1 : i = a
    · have h2 : i ≠ b := fun h => hab (h1.symm.trans h)
      simp [propIndicator, h1, hab]
    · by_cases h2 : i = b
      · have h3 : ¬ (i = a) := fun h => h1 h
        simp [propIndicator, h2, Ne.symm hab]
      · simp [propIndicator, h1, h2]
  rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_add_distrib,
    sum_propIndicator_eq, sum_propIndicator_eq]
  norm_num

/-- **The two-body achiever** `E_{aa} ⊗ (E_{aa} + E_{bb})`, the two-site
restriction of the problem's achiever `C*` (anchor form, no index literals).
It has Frobenius square `2`, rank `2`, and meets the two-body sharp curve
`(1−2α)(1−α)` exactly (`q2Form_achieverB_sharp`). -/
def achieverB (d : ℕ) (a b : Fin d) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  kron2 (siteUnit d a) (siteUnit2 d a b)

theorem achieverB_apply (d : ℕ) (a b : Fin d) (p q : Fin d × Fin d) :
    achieverB d a b p q
      = propIndicator (p.1 = a ∧ q.1 = a)
          * propIndicator ((p.2 = a ∧ q.2 = a) ∨ (p.2 = b ∧ q.2 = b)) := by
  rw [achieverB, kron2_apply, siteUnit_apply, siteUnit2_apply]

theorem frobSq_achieverB (d : ℕ) (a b : Fin d) (hab : a ≠ b) :
    frobSq (achieverB d a b) = 2 := by
  rw [achieverB, frobSq_kron2, frobSq_siteUnit, frobSq_siteUnit2 d a b hab]
  norm_num

/-- **The packaged two-body achiever value.**  The two-body quadratic form on
the achiever equals `2(1−2α)(1−α)` (numerics check 8a). -/
theorem q2Form_achieverB (d : ℕ) (a b : Fin d) (hab : a ≠ b) (α : ℝ) :
    q2Form d α (achieverB d a b)
      = ((2 : ℂ)) * (1 - 2 * (((α : ℝ)) : ℂ)) * (1 - (((α : ℝ)) : ℂ)) := by
  rw [achieverB, q2Form_kron2, frobSq_siteUnit, frobSq_siteUnit2 d a b hab,
    trace_siteUnit, trace_siteUnit2 d a b hab, star_one, star_two]
  norm_num
  ring

/-- **Normalized reading of the two-body achiever value.**  `q2_α` on the
two-body achiever equals the sharp curve `(1−2α)(1−α)` times the achiever's
own Frobenius square, so under unit-Frobenius normalization the achiever hits
the two-body sharp curve exactly. -/
theorem q2Form_achieverB_sharp (d : ℕ) (a b : Fin d) (hab : a ≠ b) (α : ℝ) :
    q2Form d α (achieverB d a b)
      = (1 - 2 * (((α : ℝ)) : ℂ)) * (1 - (((α : ℝ)) : ℂ)) * frobSq (achieverB d a b) := by
  rw [q2Form_achieverB d a b hab, frobSq_achieverB d a b hab]
  ring

/-- The diagonal carrier of the two-body achiever: `1` exactly at the two
anchored diagonal positions `(a,a)` and `(a,b)`. -/
private def achieverBDiag (d : ℕ) (a b : Fin d) :
    Fin d × Fin d → ℂ :=
  fun p => if p = (a, a) ∨ p = (a, b) then (1 : ℂ) else 0

/-- The two-body achiever is diagonal. -/
theorem achieverB_eq_diagonal (d : ℕ) (a b : Fin d) :
    achieverB d a b = Matrix.diagonal (achieverBDiag d a b) := by
  ext p q
  by_cases hpq : p = q
  · subst hpq
    simp only [Matrix.diagonal_apply_eq, achieverB_apply, achieverBDiag]
    by_cases h1 : p.1 = a
    · rw [propIndicator_eq_one ⟨h1, h1⟩]
      by_cases h2 : p.2 = a
      · rw [propIndicator_eq_one (Or.inl ⟨h2, h2⟩),
          ite_eq_left (Or.inl (Prod.ext_iff.mpr ⟨h1, h2⟩))]
        norm_num
      · by_cases h3 : p.2 = b
        · rw [propIndicator_eq_one (Or.inr ⟨h3, h3⟩),
            ite_eq_left (Or.inr (Prod.ext_iff.mpr ⟨h1, h3⟩))]
          norm_num
        · rw [propIndicator_eq_zero (by
              rintro (⟨h4, _⟩ | ⟨h4, _⟩)
              · exact h2 h4
              · exact h3 h4),
            ite_eq_right (by
              rintro (h | h)
              · exact h2 (Prod.ext_iff.mp h).2
              · exact h3 (Prod.ext_iff.mp h).2)]
          simp
    · rw [propIndicator_eq_zero (fun h => h1 h.1),
        ite_eq_right (by
          rintro (h | h)
          · exact h1 (Prod.ext_iff.mp h).1
          · exact h1 (Prod.ext_iff.mp h).1)]
      simp
  · rw [Matrix.diagonal_apply, ite_eq_right hpq, achieverB_apply]
    by_cases hq1 : p.1 = a ∧ q.1 = a
    · have hp1 : p.1 = q.1 := by rw [hq1.1, hq1.2]
      have hpne : p.2 ≠ q.2 := fun h => hpq (Prod.ext_iff.mpr ⟨hp1, h⟩)
      rw [propIndicator_eq_one hq1,
        propIndicator_eq_zero (by
          rintro (⟨h4, h5⟩ | ⟨h4, h5⟩)
          · exact hpne (h4.trans h5.symm)
          · exact hpne (h4.trans h5.symm))]
      simp
    · rw [propIndicator_eq_zero hq1]
      simp

/-- **Rank certification of the two-body achiever.**  `E_{aa} ⊗ (E_{aa}+E_{bb})`
has exactly rank two, so it genuinely lives in the rank-≤2 class of the
two-body sharp bound. -/
theorem rank_achieverB (d : ℕ) (a b : Fin d) (hab : a ≠ b) :
    (achieverB d a b).rank = 2 := by
  rw [achieverB_eq_diagonal, Matrix.rank_diagonal]
  have hiff : ∀ p : Fin d × Fin d,
      (achieverBDiag d a b p ≠ 0)
        ↔ (p ∈ (insert (a, a) {(a, b)} : Finset (Fin d × Fin d))) := by
    intro p
    by_cases h : p = (a, a) ∨ p = (a, b) <;> simp [h, achieverBDiag]
  rw [Fintype.card_congr (Equiv.subtypeEquivRight hiff), Fintype.card_coe,
    Finset.card_insert_of_notMem (by simp [hab]), Finset.card_singleton]

/-- **Mixed pair product core.**  If `0 ≤ aᵢ ≤ bᵢ` for `i = 1, 2` then
`a₁a₂ ≤ b₁b₂` (two nonneg `mul_le_mul` factors). -/
private theorem pair_mul_ge {a₁ a₂ b₁ b₂ : ℝ}
    (hz1 : 0 ≤ a₁) (hz2 : 0 ≤ a₂) (h1 : a₁ ≤ b₁) (h2 : a₂ ≤ b₂) :
    a₁ * a₂ ≤ b₁ * b₂ := by
  have hb1 : 0 ≤ b₁ := hz1.trans h1
  exact mul_le_mul h1 h2 hz2 hb1

/-- **Sharp mixed-factor assembly on two-body product operators, rank type
(1,2).**  For `0 ≤ α ≤ 1/2` and product sites with `rank c₁ ≤ 1`,
`rank c₂ ≤ 2`, `q2_α(c₁⊗c₂) ≥ (1−2α)(1−α)·‖c₁‖²‖c₂‖²` — the two-body sharp
constant on the product subfamily of the rank-≤2 class, saturated exactly by
the two-body achiever (`q2Form_achieverB_sharp`). -/
theorem q2Form_kron2_ge_sharp_one_two (d : ℕ) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1 / 2)
    (c₁ c₂ : Matrix (Fin d) (Fin d) ℂ) (hr₁ : c₁.rank ≤ 1) (hr₂ : c₂.rank ≤ 2) :
    (((1 - 2 * α) * (1 - α) : ℝ) : ℂ) * (frobSq c₁ * frobSq c₂)
      ≤ q2Form d α (kron2 c₁ c₂) := by
  have hf : ∀ c : Matrix (Fin d) (Fin d) ℂ,
      frobSq c - (((α : ℝ)) : ℂ) * (star (Matrix.trace c) * Matrix.trace c)
        = ((((∑ p : Fin d × Fin d, Complex.normSq (c p.1 p.2))
              - α * Complex.normSq (Matrix.trace c)) : ℝ) : ℂ) := by
    intro c
    have hL : star (Matrix.trace c) * Matrix.trace c
        = ((Complex.normSq (Matrix.trace c) : ℝ) : ℂ) := by
      rw [Complex.normSq_eq_conj_mul_self]
      simp
    rw [hL, frobSq_eq_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
  have hS : ∀ c : Matrix (Fin d) (Fin d) ℂ,
      0 ≤ ∑ p : Fin d × Fin d, Complex.normSq (c p.1 p.2) :=
    fun c => Finset.sum_nonneg fun p _ => Complex.normSq_nonneg _
  have b1 := siteForm_rank_real_ge hα0 c₁ hr₁
  have b2 := siteForm_rank_real_ge hα0 c₂ hr₂
  push_cast at b1 b2
  have hfin := pair_mul_ge (mul_nonneg (show (0 : ℝ) ≤ 1 - 1 * α by linarith) (hS c₁))
    (mul_nonneg (show (0 : ℝ) ≤ 1 - 2 * α by linarith) (hS c₂)) b1 b2
  rw [q2Form_kron2, hf c₁, hf c₂, frobSq_eq_ofReal, frobSq_eq_ofReal,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    Complex.real_le_real]
  refine (le_of_eq ?_).trans hfin
  ring

/-- **Sharp mixed-factor assembly on two-body product operators, rank type
(2,1).**  The site-swapped reading of `q2Form_kron2_ge_sharp_one_two`. -/
theorem q2Form_kron2_ge_sharp_two_one (d : ℕ) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1 / 2)
    (c₁ c₂ : Matrix (Fin d) (Fin d) ℂ) (hr₁ : c₁.rank ≤ 2) (hr₂ : c₂.rank ≤ 1) :
    (((1 - 2 * α) * (1 - α) : ℝ) : ℂ) * (frobSq c₁ * frobSq c₂)
      ≤ q2Form d α (kron2 c₁ c₂) := by
  have hf : ∀ c : Matrix (Fin d) (Fin d) ℂ,
      frobSq c - (((α : ℝ)) : ℂ) * (star (Matrix.trace c) * Matrix.trace c)
        = ((((∑ p : Fin d × Fin d, Complex.normSq (c p.1 p.2))
              - α * Complex.normSq (Matrix.trace c)) : ℝ) : ℂ) := by
    intro c
    have hL : star (Matrix.trace c) * Matrix.trace c
        = ((Complex.normSq (Matrix.trace c) : ℝ) : ℂ) := by
      rw [Complex.normSq_eq_conj_mul_self]
      simp
    rw [hL, frobSq_eq_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
  have hS : ∀ c : Matrix (Fin d) (Fin d) ℂ,
      0 ≤ ∑ p : Fin d × Fin d, Complex.normSq (c p.1 p.2) :=
    fun c => Finset.sum_nonneg fun p _ => Complex.normSq_nonneg _
  have b1 := siteForm_rank_real_ge hα0 c₁ hr₁
  have b2 := siteForm_rank_real_ge hα0 c₂ hr₂
  push_cast at b1 b2
  have hfin := pair_mul_ge (mul_nonneg (show (0 : ℝ) ≤ 1 - 2 * α by linarith) (hS c₁))
    (mul_nonneg (show (0 : ℝ) ≤ 1 - 1 * α by linarith) (hS c₂)) b1 b2
  rw [q2Form_kron2, hf c₁, hf c₂, frobSq_eq_ofReal, frobSq_eq_ofReal,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    Complex.real_le_real]
  refine (le_of_eq ?_).trans hfin
  ring

/-- **Two-body endpoint certificate reduction.**  If a two-body operator `C`
satisfies the two α-free endpoint inequalities
`(i) ‖Tr₁C‖² + ‖Tr₂C‖² ≤ 3‖C‖²` and
`(ii) ‖Tr₁C‖² + ‖Tr₂C‖² ≤ 2‖C‖² + ½|tr C|²`,
then `q2_α(C) ≥ (1−2α)(1−α)‖C‖²_F` for every `α ∈ [0, 1/2]`.  Because the
deficit is α times a quantity affine in α, these two endpoints are exactly
what the full-interval sharp bound needs (`two_body_lower_bound_of_endpoints`).  Both
endpoints are saturated by the two-body achiever (`endpoint_i_achieverB`,
`endpoint_ii_achieverB`), hold outright for every rank-one operator
(`bptrace_sum_le_vecOuter`, `bptrace_sum_le_two_half_vecOuter`), and are
verified over exact rationals on random Schmidt-form rank-2 samples
(numerics check 8); the remaining open case for the two-body theorem is
rank-two operators in endpoint `(ii)`. -/
theorem q2Form_ge_of_endpoints (d : ℕ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2)
    (C : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (hI : frobSq (bptrace1 C) + frobSq (bptrace2 C)
      ≤ (((3 : ℝ)) : ℂ) * frobSq C)
    (hII : frobSq (bptrace1 C) + frobSq (bptrace2 C)
      ≤ (((2 : ℝ)) : ℂ) * frobSq C + (((1 / 2 : ℝ)) : ℂ)
          * (star (Matrix.trace C) * Matrix.trace C)) :
    (((1 - 2 * α) * (1 - α) : ℝ) : ℂ) * frobSq C ≤ q2Form d α C := by
  have hτ : star (Matrix.trace C) * Matrix.trace C
      = ((Complex.normSq (Matrix.trace C) : ℝ) : ℂ) := by
    rw [Complex.normSq_eq_conj_mul_self]
    simp
  have hIreal := hI
  simp only [frobSq_eq_ofReal, ← Complex.ofReal_add, ← Complex.ofReal_mul] at hIreal
  have hI2 := Complex.real_le_real.mp hIreal
  have hIIreal := hII
  simp only [frobSq_eq_ofReal, hτ, ← Complex.ofReal_add, ← Complex.ofReal_mul] at hIIreal
  have hII2 := Complex.real_le_real.mp hIIreal
  have hreal : (1 - 2 * α) * (1 - α)
        * (∑ p : (Fin d × Fin d) × (Fin d × Fin d), Complex.normSq (C p.1 p.2))
      ≤ (∑ p : (Fin d × Fin d) × (Fin d × Fin d), Complex.normSq (C p.1 p.2))
          - α * ((∑ p : Fin d × Fin d, Complex.normSq (bptrace1 C p.1 p.2))
              + ∑ p : Fin d × Fin d, Complex.normSq (bptrace2 C p.1 p.2))
          + α ^ 2 * Complex.normSq (Matrix.trace C) := by
    refine two_body_lower_bound_of_endpoints hα0 hα1 ?_ ?_ <;> linarith
  calc ((((1 - 2 * α) * (1 - α) : ℝ)) : ℂ) * frobSq C
      = Complex.ofReal ((1 - 2 * α) * (1 - α)
          * ∑ p : (Fin d × Fin d) × (Fin d × Fin d), Complex.normSq (C p.1 p.2)) := by
        rw [frobSq_eq_ofReal, ← Complex.ofReal_mul]
    _ ≤ Complex.ofReal ((∑ p : (Fin d × Fin d) × (Fin d × Fin d),
            Complex.normSq (C p.1 p.2))
          - α * ((∑ p : Fin d × Fin d, Complex.normSq (bptrace1 C p.1 p.2))
              + ∑ p : Fin d × Fin d, Complex.normSq (bptrace2 C p.1 p.2))
          + α ^ 2 * Complex.normSq (Matrix.trace C)) :=
        Complex.real_le_real.mpr hreal
    _ = q2Form d α C := by
        simp only [q2Form, ofReal_neg_pow_one, ofReal_neg_pow_two]
        simp only [frobSq_eq_ofReal, hτ, Complex.ofReal_pow,
          Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub]
        ring

/-- Rank-one outer product on arbitrary index types: `C p q = u p * v q`
(no conjugation).  Every rank-≤1 matrix admits this shape, product across
sites or not. -/
def vecOuter {m n : Type*} [Fintype m] [Fintype n] (u : m → ℂ) (v : n → ℂ) :
    Matrix m n ℂ :=
  Matrix.of fun p q => u p * v q

theorem vecOuter_apply {m n : Type*} [Fintype m] [Fintype n]
    (u : m → ℂ) (v : n → ℂ) (p : m) (q : n) :
    vecOuter u v p q = u p * v q := rfl

/-- **Pairing Cauchy–Schwarz (real core).**  `|Σ aₓbₓ|² ≤ (Σ|aₓ|²)(Σ|bₓ|²)`
for complex scalars: the bilinear pairing is the Hermitian inner product of
`a` with the conjugated `b`, so the root Cauchy–Schwarz applies. -/
private theorem normSq_pair_sum_le {m : Type*} [Fintype m] (a b : m → ℂ) :
    Complex.normSq (∑ x : m, a x * b x)
      ≤ (∑ x : m, Complex.normSq (a x)) * (∑ x : m, Complex.normSq (b x)) := by
  have hxy : ⟪(WithLp.toLp 2 fun i => a i : EuclideanSpace ℂ m),
      (WithLp.toLp 2 fun i => star (b i) : EuclideanSpace ℂ m)⟫_ℂ
      = star (∑ x : m, a x * b x) := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, starRingEnd_apply]
    have hterm : ∀ x : m, star (b x) * star (a x) = star (a x * b x) := by
      intro x
      rw [star_mul]
    rw [Finset.sum_congr rfl (fun x _ => hterm x)]
    simp
  have hxx : ⟪(WithLp.toLp 2 fun i => a i : EuclideanSpace ℂ m),
      (WithLp.toLp 2 fun i => a i : EuclideanSpace ℂ m)⟫_ℂ
      = ((∑ x : m, Complex.normSq (a x) : ℝ) : ℂ) := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply]
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Complex.normSq_eq_conj_mul_self, mul_comm]
  have hyy : ⟪(WithLp.toLp 2 fun i => star (b i) : EuclideanSpace ℂ m),
      (WithLp.toLp 2 fun i => star (b i) : EuclideanSpace ℂ m)⟫_ℂ
      = ((∑ x : m, Complex.normSq (b x) : ℝ) : ℂ) := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply]
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    simp [Complex.normSq_eq_conj_mul_self]
  have hyx : ⟪(WithLp.toLp 2 fun i => star (b i) : EuclideanSpace ℂ m),
      (WithLp.toLp 2 fun i => a i : EuclideanSpace ℂ m)⟫_ℂ
      = ∑ x : m, a x * b x := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, starRingEnd_apply, star_star]
  have hcs := inner_mul_inner_self_le (𝕜 := ℂ)
    (WithLp.toLp 2 fun i => a i : EuclideanSpace ℂ m)
    (WithLp.toLp 2 fun i => star (b i) : EuclideanSpace ℂ m)
  rw [hxy, hyx, hxx, hyy] at hcs
  rw [RCLike.re_eq_complex_re] at hcs
  simp only [Complex.ofReal_re] at hcs
  have hnc : ‖(star (∑ x : m, a x * b x) : ℂ)‖ = ‖(∑ x : m, a x * b x : ℂ)‖ :=
    Complex.norm_conj _
  rw [hnc] at hcs
  calc Complex.normSq (∑ x : m, a x * b x)
      = ‖(∑ x : m, a x * b x : ℂ)‖ * ‖(∑ x : m, a x * b x : ℂ)‖ := by
        rw [Complex.normSq_eq_norm_sq, pow_two]
    _ ≤ (∑ x : m, Complex.normSq (a x)) * (∑ x : m, Complex.normSq (b x)) := hcs

/-- Iterated sums over a pair index, inner-argument-first orientation. -/
private theorem sum_pair_swap {d : ℕ} {R : Type*} [AddCommMonoid R]
    (f : Fin d × Fin d → R) :
    ∑ i : Fin d, ∑ x : Fin d, f (x, i) = ∑ p : Fin d × Fin d, f p := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]

/-- **Rank-one endpoint (site 1, real core).**  On an outer-product operator
the site-1 partial trace loses Frobenius mass. -/
private theorem bptrace1_vecOuter_real {d : ℕ} (u v : Fin d × Fin d → ℂ) :
    ∑ r : Fin d × Fin d, Complex.normSq (bptrace1 (vecOuter u v) r.1 r.2)
      ≤ (∑ p : Fin d × Fin d, Complex.normSq (u p))
          * (∑ q : Fin d × Fin d, Complex.normSq (v q)) := by
  have hentry : ∀ r : Fin d × Fin d,
      Complex.normSq (bptrace1 (vecOuter u v) r.1 r.2)
        ≤ (∑ x : Fin d, Complex.normSq (u (x, r.1)))
            * (∑ y : Fin d, Complex.normSq (v (y, r.2))) :=
    fun r => normSq_pair_sum_le (fun x => u (x, r.1)) (fun x => v (x, r.2))
  have hu : ∑ i : Fin d, ∑ x : Fin d, Complex.normSq (u (x, i))
      = ∑ p : Fin d × Fin d, Complex.normSq (u p) :=
    sum_pair_swap (fun p => Complex.normSq (u p))
  have hv : ∑ j : Fin d, ∑ y : Fin d, Complex.normSq (v (y, j))
      = ∑ q : Fin d × Fin d, Complex.normSq (v q) :=
    sum_pair_swap (fun p => Complex.normSq (v p))
  calc ∑ r : Fin d × Fin d, Complex.normSq (bptrace1 (vecOuter u v) r.1 r.2)
      ≤ ∑ r : Fin d × Fin d,
          (∑ x : Fin d, Complex.normSq (u (x, r.1)))
            * (∑ y : Fin d, Complex.normSq (v (y, r.2))) :=
        Finset.sum_le_sum (fun r _ => hentry r)
    _ = (∑ i : Fin d, ∑ x : Fin d, Complex.normSq (u (x, i)))
          * (∑ j : Fin d, ∑ y : Fin d, Complex.normSq (v (y, j))) := by
          rw [Fintype.sum_prod_type]
          exact (Fintype.sum_mul_sum
            (fun i : Fin d => ∑ x : Fin d, Complex.normSq (u (x, i)))
            (fun j : Fin d => ∑ y : Fin d, Complex.normSq (v (y, j)))).symm
    _ = (∑ p : Fin d × Fin d, Complex.normSq (u p))
          * (∑ q : Fin d × Fin d, Complex.normSq (v q)) := by
          rw [hu, hv]

/-- **Rank-one endpoint (site 2, real core).** -/
private theorem bptrace2_vecOuter_real {d : ℕ} (u v : Fin d × Fin d → ℂ) :
    ∑ r : Fin d × Fin d, Complex.normSq (bptrace2 (vecOuter u v) r.1 r.2)
      ≤ (∑ p : Fin d × Fin d, Complex.normSq (u p))
          * (∑ q : Fin d × Fin d, Complex.normSq (v q)) := by
  have hentry : ∀ r : Fin d × Fin d,
      Complex.normSq (bptrace2 (vecOuter u v) r.1 r.2)
        ≤ (∑ x : Fin d, Complex.normSq (u (r.1, x)))
            * (∑ y : Fin d, Complex.normSq (v (r.2, y))) :=
    fun r => normSq_pair_sum_le (fun x => u (r.1, x)) (fun x => v (r.2, x))
  have hu : ∑ i : Fin d, ∑ x : Fin d, Complex.normSq (u (i, x))
      = ∑ p : Fin d × Fin d, Complex.normSq (u p) := by
    rw [Fintype.sum_prod_type]
  have hv : ∑ j : Fin d, ∑ y : Fin d, Complex.normSq (v (j, y))
      = ∑ q : Fin d × Fin d, Complex.normSq (v q) := by
    rw [Fintype.sum_prod_type]
  calc ∑ r : Fin d × Fin d, Complex.normSq (bptrace2 (vecOuter u v) r.1 r.2)
      ≤ ∑ r : Fin d × Fin d,
          (∑ x : Fin d, Complex.normSq (u (r.1, x)))
            * (∑ y : Fin d, Complex.normSq (v (r.2, y))) :=
        Finset.sum_le_sum (fun r _ => hentry r)
    _ = (∑ i : Fin d, ∑ x : Fin d, Complex.normSq (u (i, x)))
          * (∑ j : Fin d, ∑ y : Fin d, Complex.normSq (v (j, y))) := by
          rw [Fintype.sum_prod_type]
          exact (Fintype.sum_mul_sum
            (fun i : Fin d => ∑ x : Fin d, Complex.normSq (u (i, x)))
            (fun j : Fin d => ∑ y : Fin d, Complex.normSq (v (j, y)))).symm
    _ = (∑ p : Fin d × Fin d, Complex.normSq (u p))
          * (∑ q : Fin d × Fin d, Complex.normSq (v q)) := by
          rw [hu, hv]

/-- **Rank-one endpoint (site 1).**  `‖Tr₁(u ⊗ v)‖²_F ≤ ‖u ⊗ v‖²_F` for the
outer-product (rank-one) shape, product across sites or not. -/
theorem frobSq_bptrace1_vecOuter_le {d : ℕ} (u v : Fin d × Fin d → ℂ) :
    frobSq (bptrace1 (vecOuter u v)) ≤ frobSq (vecOuter u v) := by
  have e2' : (∑ p : (Fin d × Fin d) × (Fin d × Fin d),
        Complex.normSq (vecOuter u v p.1 p.2))
      = (∑ p : Fin d × Fin d, Complex.normSq (u p))
          * (∑ q : Fin d × Fin d, Complex.normSq (v q)) := by
    simp only [vecOuter_apply, Complex.normSq_mul]
    rw [Fintype.sum_prod_type]
    exact (Fintype.sum_mul_sum
      (fun p : Fin d × Fin d => Complex.normSq (u p))
      (fun q : Fin d × Fin d => Complex.normSq (v q))).symm
  rw [frobSq_eq_ofReal, frobSq_eq_ofReal, e2', Complex.real_le_real]
  exact bptrace1_vecOuter_real u v

/-- **Rank-one endpoint (site 2).**  `‖Tr₂(u ⊗ v)‖²_F ≤ ‖u ⊗ v‖²_F`. -/
theorem frobSq_bptrace2_vecOuter_le {d : ℕ} (u v : Fin d × Fin d → ℂ) :
    frobSq (bptrace2 (vecOuter u v)) ≤ frobSq (vecOuter u v) := by
  have e2' : (∑ p : (Fin d × Fin d) × (Fin d × Fin d),
        Complex.normSq (vecOuter u v p.1 p.2))
      = (∑ p : Fin d × Fin d, Complex.normSq (u p))
          * (∑ q : Fin d × Fin d, Complex.normSq (v q)) := by
    simp only [vecOuter_apply, Complex.normSq_mul]
    rw [Fintype.sum_prod_type]
    exact (Fintype.sum_mul_sum
      (fun p : Fin d × Fin d => Complex.normSq (u p))
      (fun q : Fin d × Fin d => Complex.normSq (v q))).symm
  rw [frobSq_eq_ofReal, frobSq_eq_ofReal, e2', Complex.real_le_real]
  exact bptrace2_vecOuter_real u v

/-- **Rank-one endpoint `(i)`.**  For every outer-product (rank-one) two-body
operator, `‖Tr₁C‖² + ‖Tr₂C‖² ≤ 3‖C‖²_F`: each partial trace separately loses
Frobenius mass, so the sum is at most `2‖C‖² ≤ 3‖C‖²`. -/
theorem bptrace_sum_le_vecOuter {d : ℕ} (u v : Fin d × Fin d → ℂ) :
    frobSq (bptrace1 (vecOuter u v)) + frobSq (bptrace2 (vecOuter u v))
      ≤ (((3 : ℝ)) : ℂ) * frobSq (vecOuter u v) := by
  have h3 := add_le_add (frobSq_bptrace1_vecOuter_le u v)
    (frobSq_bptrace2_vecOuter_le u v)
  calc frobSq (bptrace1 (vecOuter u v)) + frobSq (bptrace2 (vecOuter u v))
      ≤ frobSq (vecOuter u v) + frobSq (vecOuter u v) := h3
    _ ≤ frobSq (vecOuter u v) + frobSq (vecOuter u v) + frobSq (vecOuter u v) :=
        le_add_of_nonneg_right (frobSq_nonneg _)
    _ = (((3 : ℝ)) : ℂ) * frobSq (vecOuter u v) := by push_cast; ring

/-- **Rank-one endpoint `(ii)`.**  For every outer-product (rank-one)
two-body operator, `‖Tr₁C‖² + ‖Tr₂C‖² ≤ 2‖C‖²_F + ½|tr C|²`. -/
theorem bptrace_sum_le_two_half_vecOuter {d : ℕ} (u v : Fin d × Fin d → ℂ) :
    frobSq (bptrace1 (vecOuter u v)) + frobSq (bptrace2 (vecOuter u v))
      ≤ (((2 : ℝ)) : ℂ) * frobSq (vecOuter u v) + (((1 / 2 : ℝ)) : ℂ)
          * (star (Matrix.trace (vecOuter u v)) * Matrix.trace (vecOuter u v)) := by
  have hq : (0 : ℂ) ≤ star (Matrix.trace (vecOuter u v))
      * Matrix.trace (vecOuter u v) := by
    have hL : star (Matrix.trace (vecOuter u v)) * Matrix.trace (vecOuter u v)
        = ((Complex.normSq (Matrix.trace (vecOuter u v)) : ℝ) : ℂ) := by
      rw [Complex.normSq_eq_conj_mul_self]
      simp
    rw [hL]
    exact ofReal_cpx_nonneg (Complex.normSq_nonneg _)
  have h3 := add_le_add (frobSq_bptrace1_vecOuter_le u v)
    (frobSq_bptrace2_vecOuter_le u v)
  calc frobSq (bptrace1 (vecOuter u v)) + frobSq (bptrace2 (vecOuter u v))
      ≤ frobSq (vecOuter u v) + frobSq (vecOuter u v) := h3
    _ = (((2 : ℝ)) : ℂ) * frobSq (vecOuter u v) := by push_cast; ring
    _ ≤ (((2 : ℝ)) : ℂ) * frobSq (vecOuter u v) + (((1 / 2 : ℝ)) : ℂ)
          * (star (Matrix.trace (vecOuter u v)) * Matrix.trace (vecOuter u v)) :=
        le_add_of_nonneg_right (mul_nonneg (by exact ofReal_cpx_nonneg (by norm_num)) hq)

/-- **Two-body sharp bound for rank-one operators (non-product included).**
For every outer-product two-body operator `C = u ⊗ v` — a site product or any
other rank-one shape — and every `0 ≤ α ≤ 1/2`,
`q2_α(C) ≥ (1−2α)(1−α)‖C‖²_F`.  This is the first non-product separation
statement of the line proved in full: the endpoints hold for every rank-one
operator by `bptrace_sum_le_vecOuter` and `bptrace_sum_le_two_half_vecOuter`,
and the endpoint reduction converts them into the sharp curve. -/
theorem q2Form_ge_sharp_vecOuter (d : ℕ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2)
    (u v : Fin d × Fin d → ℂ) :
    (((1 - 2 * α) * (1 - α) : ℝ) : ℂ) * frobSq (vecOuter u v)
      ≤ q2Form d α (vecOuter u v) :=
  q2Form_ge_of_endpoints d hα0 hα1 _ (bptrace_sum_le_vecOuter u v)
    (bptrace_sum_le_two_half_vecOuter u v)

/-- **Endpoint `(i)` is tight at the two-body achiever**: its two partial
traces have Frobenius squares `2` and `4`, summing to `3·2 = 3‖C‖²`, so the
endpoint scaffold loses nothing at the extremizer. -/
theorem endpoint_i_achieverB (d : ℕ) (a b : Fin d) (hab : a ≠ b) :
    frobSq (bptrace1 (achieverB d a b)) + frobSq (bptrace2 (achieverB d a b))
      = (((3 : ℝ)) : ℂ) * frobSq (achieverB d a b) := by
  rw [achieverB, bptrace1_kron2, bptrace2_kron2, frobSq_smul, frobSq_smul]
  simp only [frobSq_kron2, frobSq_siteUnit, frobSq_siteUnit2 d a b hab,
    trace_siteUnit, trace_siteUnit2 d a b hab, star_one, star_two]
  norm_num

/-- **Endpoint `(ii)` is tight at the two-body achiever.** -/
theorem endpoint_ii_achieverB (d : ℕ) (a b : Fin d) (hab : a ≠ b) :
    frobSq (bptrace1 (achieverB d a b)) + frobSq (bptrace2 (achieverB d a b))
      = (((2 : ℝ)) : ℂ) * frobSq (achieverB d a b) + (((1 / 2 : ℝ)) : ℂ)
          * (star (Matrix.trace (achieverB d a b)) * Matrix.trace (achieverB d a b)) := by
  rw [achieverB, bptrace1_kron2, bptrace2_kron2, frobSq_smul, frobSq_smul,
    trace_kron2]
  simp only [frobSq_kron2, frobSq_siteUnit, frobSq_siteUnit2 d a b hab,
    trace_siteUnit, trace_siteUnit2 d a b hab, star_one, star_two]
  norm_num

/-- **Three-body endpoint certificate reduction (as stated in the problem).**  If a
three-copy operator `C` satisfies the three α-free endpoint inequalities
`(I₃)  Σᵢ‖TrᵢC‖² ≤ 4‖C‖²`,
`(II₃) 4Σᵢ‖TrᵢC‖² ≤ 11‖C‖² + Σ_{ij}‖Tr_{ij}C‖²`,
`(III₃) 4Σᵢ‖TrᵢC‖² ≤ 8‖C‖² + 2Σ_{ij}‖Tr_{ij}C‖² − |tr C|²`,
then the problem's sharp bound
`q_α(C) ≥ (1−2α)(1−α)²‖C‖²_F` holds for every `α ∈ [0, 1/2]`
(`three_body_lower_bound_of_endpoints`; the three Bernstein coefficients of the deficit
at `t = 2α` are exactly `4F−S₁`, `(11F+S₂−4S₁)/4` and
`(8F+2S₂−Q−4S₁)/4`).  All three endpoints are equalities at the achiever
`C*` (`endpoint_i3_achiever`, `endpoint_ii3_achiever`, `endpoint_iii3_achiever`)
and are verified over exact rationals on random Schmidt-form rank-2 samples
(numerics check 9); they are the remaining certificate obligations for the
problem's main theorem on the rank-≤2 class. -/
theorem qForm_ge_of_endpoints (d : ℕ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2)
    (C : Matrix (Fin d × Fin d × Fin d) (Fin d × Fin d × Fin d) ℂ)
    (hI : frobSq (ptrace1 d C) + frobSq (ptrace2 d C) + frobSq (ptrace3 d C)
      ≤ (((4 : ℝ)) : ℂ) * frobSq C)
    (hII : (((4 : ℝ)) : ℂ) * (frobSq (ptrace1 d C) + frobSq (ptrace2 d C)
          + frobSq (ptrace3 d C))
      ≤ (((11 : ℝ)) : ℂ) * frobSq C + (frobSq (ptrace12 d C)
          + frobSq (ptrace13 d C) + frobSq (ptrace23 d C)))
    (hIII : (((4 : ℝ)) : ℂ) * (frobSq (ptrace1 d C) + frobSq (ptrace2 d C)
          + frobSq (ptrace3 d C))
      ≤ (((8 : ℝ)) : ℂ) * frobSq C + (((2 : ℝ)) : ℂ) * (frobSq (ptrace12 d C)
          + frobSq (ptrace13 d C) + frobSq (ptrace23 d C))
          - star (ptrace123 d C) * ptrace123 d C) :
    (((1 - 2 * α) * (1 - α) ^ 2 : ℝ) : ℂ) * frobSq C ≤ qForm d α C := by
  have hτ : star (ptrace123 d C) * ptrace123 d C
      = ((Complex.normSq (ptrace123 d C) : ℝ) : ℂ) := by
    rw [Complex.normSq_eq_conj_mul_self]
    simp
  have hIreal := hI
  simp only [frobSq_eq_ofReal, ← Complex.ofReal_add, ← Complex.ofReal_mul] at hIreal
  have hI2 := Complex.real_le_real.mp hIreal
  have hIIreal := hII
  simp only [frobSq_eq_ofReal, ← Complex.ofReal_add, ← Complex.ofReal_mul] at hIIreal
  have hII2 := Complex.real_le_real.mp hIIreal
  have hIIIreal := hIII
  simp only [frobSq_eq_ofReal, hτ, ← Complex.ofReal_add, ← Complex.ofReal_mul,
    ← Complex.ofReal_sub] at hIIIreal
  have hIII2 := Complex.real_le_real.mp hIIIreal
  have hreal : (1 - 2 * α) * (1 - α) ^ 2
        * (∑ p : (Fin d × Fin d × Fin d) × (Fin d × Fin d × Fin d),
            Complex.normSq (C p.1 p.2))
      ≤ (∑ p : (Fin d × Fin d × Fin d) × (Fin d × Fin d × Fin d),
            Complex.normSq (C p.1 p.2))
          - α * ((∑ p : (Fin d × Fin d) × (Fin d × Fin d),
              Complex.normSq (ptrace1 d C p.1 p.2))
              + (∑ p : (Fin d × Fin d) × (Fin d × Fin d),
                  Complex.normSq (ptrace2 d C p.1 p.2))
              + ∑ p : (Fin d × Fin d) × (Fin d × Fin d),
                  Complex.normSq (ptrace3 d C p.1 p.2))
          + α ^ 2 * ((∑ p : Fin d × Fin d, Complex.normSq (ptrace12 d C p.1 p.2))
              + (∑ p : Fin d × Fin d, Complex.normSq (ptrace13 d C p.1 p.2))
              + ∑ p : Fin d × Fin d, Complex.normSq (ptrace23 d C p.1 p.2))
          - α ^ 3 * Complex.normSq (ptrace123 d C) := by
    refine three_body_lower_bound_of_endpoints hα0 hα1 ?_ ?_ ?_ <;> linarith
  calc ((((1 - 2 * α) * (1 - α) ^ 2 : ℝ)) : ℂ) * frobSq C
      = Complex.ofReal ((1 - 2 * α) * (1 - α) ^ 2
          * ∑ p : (Fin d × Fin d × Fin d) × (Fin d × Fin d × Fin d),
              Complex.normSq (C p.1 p.2)) := by
        rw [frobSq_eq_ofReal, ← Complex.ofReal_mul]
    _ ≤ Complex.ofReal ((∑ p : (Fin d × Fin d × Fin d) × (Fin d × Fin d × Fin d),
            Complex.normSq (C p.1 p.2))
          - α * ((∑ p : (Fin d × Fin d) × (Fin d × Fin d),
              Complex.normSq (ptrace1 d C p.1 p.2))
              + (∑ p : (Fin d × Fin d) × (Fin d × Fin d),
                  Complex.normSq (ptrace2 d C p.1 p.2))
              + ∑ p : (Fin d × Fin d) × (Fin d × Fin d),
                  Complex.normSq (ptrace3 d C p.1 p.2))
          + α ^ 2 * ((∑ p : Fin d × Fin d, Complex.normSq (ptrace12 d C p.1 p.2))
              + (∑ p : Fin d × Fin d, Complex.normSq (ptrace13 d C p.1 p.2))
              + ∑ p : Fin d × Fin d, Complex.normSq (ptrace23 d C p.1 p.2))
          - α ^ 3 * Complex.normSq (ptrace123 d C)) :=
        Complex.real_le_real.mpr hreal
    _ = qForm d α C := by
        simp only [qForm, ofReal_neg_pow_one, ofReal_neg_pow_two, ofReal_neg_pow_three]
        simp only [frobSq_eq_ofReal, hτ,
          Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_mul,
          Complex.ofReal_sub]
        ring

/-- **Endpoint `(I₃)` is tight at the achiever**: the three single-site
partial traces of `C*` have Frobenius squares `2 + 2 + 4 = 4·2 = 4‖C*‖²`. -/
theorem endpoint_i3_achiever (d : ℕ) (a b : Fin d) (hab : a ≠ b) :
    frobSq (ptrace1 d (achieverC d a b)) + frobSq (ptrace2 d (achieverC d a b))
      + frobSq (ptrace3 d (achieverC d a b))
      = (((4 : ℝ)) : ℂ) * frobSq (achieverC d a b) := by
  simp only [frobSq_ptrace1_achiever d a b hab, frobSq_ptrace2_achiever d a b hab,
    frobSq_ptrace3_achiever d a b hab, frobSq_achiever d a b hab]
  norm_num

/-- **Endpoint `(II₃)` is tight at the achiever**: `4·8 = 11·2 + 10`. -/
theorem endpoint_ii3_achiever (d : ℕ) (a b : Fin d) (hab : a ≠ b) :
    (((4 : ℝ)) : ℂ) * (frobSq (ptrace1 d (achieverC d a b))
        + frobSq (ptrace2 d (achieverC d a b)) + frobSq (ptrace3 d (achieverC d a b)))
      = (((11 : ℝ)) : ℂ) * frobSq (achieverC d a b)
        + (frobSq (ptrace12 d (achieverC d a b))
          + frobSq (ptrace13 d (achieverC d a b))
          + frobSq (ptrace23 d (achieverC d a b))) := by
  simp only [frobSq_ptrace1_achiever d a b hab, frobSq_ptrace2_achiever d a b hab,
    frobSq_ptrace3_achiever d a b hab, frobSq_achiever d a b hab,
    frobSq_ptrace12_achiever d a b hab, frobSq_ptrace13_achiever d a b hab,
    frobSq_ptrace23_achiever d a b hab]
  norm_num

/-- **Endpoint `(III₃)` is tight at the achiever**: `4·8 = 8·2 + 2·10 − 4`. -/
theorem endpoint_iii3_achiever (d : ℕ) (a b : Fin d) (hab : a ≠ b) :
    (((4 : ℝ)) : ℂ) * (frobSq (ptrace1 d (achieverC d a b))
        + frobSq (ptrace2 d (achieverC d a b)) + frobSq (ptrace3 d (achieverC d a b)))
      = (((8 : ℝ)) : ℂ) * frobSq (achieverC d a b)
        + (((2 : ℝ)) : ℂ) * (frobSq (ptrace12 d (achieverC d a b))
          + frobSq (ptrace13 d (achieverC d a b))
          + frobSq (ptrace23 d (achieverC d a b)))
        - star (ptrace123 d (achieverC d a b)) * ptrace123 d (achieverC d a b) := by
  simp only [frobSq_ptrace1_achiever d a b hab, frobSq_ptrace2_achiever d a b hab,
    frobSq_ptrace3_achiever d a b hab, frobSq_achiever d a b hab,
    frobSq_ptrace12_achiever d a b hab, frobSq_ptrace13_achiever d a b hab,
    frobSq_ptrace23_achiever d a b hab, ptrace123_achiever d a b hab, star_two]
  norm_num

end QuantumInformationStructures.WernerThreeCopyReconstruction
