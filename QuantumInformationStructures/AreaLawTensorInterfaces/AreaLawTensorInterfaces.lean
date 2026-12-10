import QuantumInformationStructures.AreaLawTensorInterfaces.AreaLawTensorInterfacesModel
/-! # Answer work for G32 (frozen `Frozen.G32`)

The frozen statement `Frozen.G32` asks for a PEPS of bond dimension `poly(L)`
approximating the unique ground vector of every gapped local Hamiltonian on the
open `L×L` square grid to global normalized-vector error `L⁻¹`. This is the
open-problem-facing PEPS existence claim of the area-law unit; a full
proof is **not** claimed here and the answer theorem `g5` is deliberately not
declared (no `sorry` appears anywhere in this file).

Structural groundwork proved below for a follow-up worker:

* basic complex-linear algebra of `gridInner` / `gridNorm`;
* additivity and homogeneity of `LocalSquareGridHamiltonian.apply`;
* uniqueness-up-to-phase of the ground vector follows from the full-system gap
  (`isUniqueGroundVector_of_gap`);
* bond-one PEPS data are exactly product vectors (`productPeps`,
  `pepsVector_productPeps`, `productPeps_maxBond`);
* the full G32 statement holds under the extra hypothesis that the ground
  vector is a product vector (`g5_product_ground`), with error `0 ≤ L⁻¹`.

Remaining obligation for `Frozen.G32`: for general (entangled) ground vectors
the polynomial bond dimension `C·L^c` cannot come from a product
representation; one needs a genuine area-law / Schmidt-tail truncation on
grid cuts with accumulated error control, which is exactly the open content
of the claim.  No spec-vs-model mismatch was found: the model vocabulary
`PepsData`, `pepsVector`, `ApproximatesUpToPhase` matches the frozen
statement, and the product-vector special case shows the approximation
notion is non-vacuous and satisfiable with error zero.
-/

namespace QuantumInformationStructures.AreaLawTensorInterfaces

set_option autoImplicit false

open scoped BigOperators

open QuantumInformationStructures.AreaLawTensorInterfacesModel

/-! ## Complex-linear algebra of the lattice inner product and norm -/

/-- The lattice inner product is the pointwise conjugate pairing. -/
theorem gridInner_eq_sum {q L : ℕ} (ψ φ : GridVec q L) :
    gridInner ψ φ = ∑ c : GridConfig q L, starRingEnd ℂ (ψ c) * φ c :=
  rfl

/-- The squared lattice norm is the sum of the pointwise squared moduli. -/
theorem gridNorm_sq_eq_sum_normSq {q L : ℕ} (ψ : GridVec q L) :
    gridNorm ψ ^ 2 = ∑ c : GridConfig q L, Complex.normSq (ψ c) :=
  Real.sq_sqrt (Finset.sum_nonneg fun c _ => Complex.normSq_nonneg (ψ c))

/-- The lattice norm is nonnegative. -/
theorem gridNorm_nonneg {q L : ℕ} (ψ : GridVec q L) : 0 ≤ gridNorm ψ :=
  Real.sqrt_nonneg _

/-- The zero lattice vector has zero norm. -/
theorem gridNorm_zero {q L : ℕ} : gridNorm (0 : GridVec q L) = 0 := by
  have h : (∑ c : GridConfig q L, Complex.normSq ((0 : GridVec q L) c)) = 0 := by
    simp
  have h2 : gridNorm (0 : GridVec q L) ^ 2 = 0 := by
    rw [gridNorm_sq_eq_sum_normSq]
    exact h
  exact eq_zero_of_pow_eq_zero h2

/-- The lattice norm vanishes only on the zero vector. -/
theorem gridNorm_eq_zero_iff {q L : ℕ} (ψ : GridVec q L) :
    gridNorm ψ = 0 ↔ ψ = 0 := by
  have hsum : 0 ≤ ∑ c : GridConfig q L, Complex.normSq (ψ c) :=
    Finset.sum_nonneg fun c _ => Complex.normSq_nonneg (ψ c)
  constructor
  · intro h
    have h2 : ∑ c : GridConfig q L, Complex.normSq (ψ c) = 0 :=
      (Real.sqrt_eq_zero hsum).mp (by simpa [gridNorm] using h)
    have h3 : ∀ c : GridConfig q L, Complex.normSq (ψ c) = 0 := by
      intro c
      exact (Finset.sum_eq_zero_iff_of_nonneg fun c _ => Complex.normSq_nonneg (ψ c)).mp h2
        c (Finset.mem_univ c)
    funext c
    exact Complex.normSq_eq_zero.mp (h3 c)
  · rintro rfl
    exact gridNorm_zero

/-- The lattice norm is positive on nonzero vectors. -/
theorem gridNorm_pos {q L : ℕ} {ψ : GridVec q L} (h : ψ ≠ 0) : 0 < gridNorm ψ :=
  lt_of_le_of_ne (gridNorm_nonneg _) (fun he => h ((gridNorm_eq_zero_iff ψ).mp he.symm))

/-- Self-pairing of the lattice inner product is the sum of squared moduli. -/
theorem gridInner_self_eq_sum {q L : ℕ} (ψ : GridVec q L) :
    gridInner ψ ψ = ∑ c : GridConfig q L, (Complex.normSq (ψ c) : ℂ) :=
  Finset.sum_congr rfl fun c _ => (Complex.normSq_eq_conj_mul_self (z := ψ c)).symm

/-- Self-pairing of the lattice inner product is the real number `(gridNorm ψ)²`. -/
theorem gridInner_self {q L : ℕ} (ψ : GridVec q L) :
    gridInner ψ ψ = ((gridNorm ψ) ^ 2 : ℝ) := by
  rw [gridInner_self_eq_sum, ← Complex.ofReal_sum, gridNorm_sq_eq_sum_normSq]

/-- The real part of the self-pairing is the squared norm. -/
theorem gridInner_self_re {q L : ℕ} (ψ : GridVec q L) :
    (gridInner ψ ψ).re = gridNorm ψ ^ 2 := by
  rw [gridInner_self, Complex.ofReal_re]

/-- Scaling the right argument pulls the scalar out of the lattice inner product. -/
theorem gridInner_smul_right {q L : ℕ} (ψ φ : GridVec q L) (θ : ℂ) :
    gridInner ψ (fun c => θ * φ c) = θ * gridInner ψ φ := by
  unfold gridInner
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => mul_left_comm _ _ _

/-- The lattice inner product is additive in the right argument. -/
theorem gridInner_add_right {q L : ℕ} (ψ φ χ : GridVec q L) :
    gridInner ψ (φ + χ) = gridInner ψ φ + gridInner ψ χ := by
  unfold gridInner
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- The lattice inner product against a scaled copy of the left argument is
the scaled squared norm. -/
theorem gridInner_self_smul {q L : ℕ} (ψ : GridVec q L) (θ : ℂ) :
    gridInner ψ (fun c => θ * ψ c) = θ * ((gridNorm ψ) ^ 2 : ℝ) := by
  rw [gridInner_smul_right, gridInner_self]

/-- Real form of `gridInner_self_smul`. -/
theorem gridInner_self_smul_re {q L : ℕ} (ψ : GridVec q L) (r : ℝ) :
    (gridInner ψ (fun c => (r : ℂ) * ψ c)).re = r * (gridNorm ψ) ^ 2 := by
  rw [gridInner_self_smul, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Subtraction of a scaled left argument inside the right argument. -/
theorem gridInner_sub_smul_right {q L : ℕ} (ψ φ ω : GridVec q L) (θ : ℂ) :
    gridInner ψ (fun c => φ c - θ * ω c) = gridInner ψ φ - θ * gridInner ψ ω := by
  unfold gridInner
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [Finset.mul_sum, sub_right_inj]
  exact Finset.sum_congr rfl fun c _ => mul_left_comm (starRingEnd ℂ (ψ c)) θ (ω c)

/-- Homogeneity of the lattice norm: `‖θ • ψ‖ = ‖θ‖ * ‖ψ‖`. -/
theorem gridNorm_smul {q L : ℕ} (ψ : GridVec q L) (θ : ℂ) :
    gridNorm (fun c => θ * ψ c) = ‖θ‖ * gridNorm ψ := by
  have hθ : 0 ≤ Complex.normSq θ := Complex.normSq_nonneg θ
  have h1 : (∑ c : GridConfig q L, Complex.normSq (θ * ψ c))
      = Complex.normSq θ * ∑ c : GridConfig q L, Complex.normSq (ψ c) := by
    rw [Finset.sum_congr rfl (fun c _ => Complex.normSq_mul θ (ψ c)), Finset.mul_sum]
  have habs : Real.sqrt (Complex.normSq θ) = ‖θ‖ := by
    rw [Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg θ)]
  show Real.sqrt (∑ c : GridConfig q L, Complex.normSq (θ * ψ c)) = ‖θ‖ * gridNorm ψ
  rw [h1, Real.sqrt_mul hθ, habs]
  rfl

/-! ## Additivity and homogeneity of the global Hamiltonian action -/

private theorem sum₂_mul_left {α ι : Type*} [Fintype α] [Fintype ι]
    (coef : α → ι → ℂ) (θ : ℂ) (vec : α → ι → ℂ) :
    (∑ a : α, ∑ i : ι, coef a i * (θ * vec a i))
      = θ * (∑ a : α, ∑ i : ι, coef a i * vec a i) := by
  have hin : ∀ a : α, (∑ i : ι, coef a i * (θ * vec a i))
      = θ * (∑ i : ι, coef a i * vec a i) := by
    intro a
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm (coef a i) θ (vec a i)
  have houter : (∑ a : α, ∑ i : ι, coef a i * (θ * vec a i))
      = (∑ a : α, θ * (∑ i : ι, coef a i * vec a i)) :=
    Finset.sum_congr rfl fun a _ => hin a
  rw [houter, ← Finset.mul_sum]

/-- The global action is additive in the lattice vector. -/
theorem apply_add {q L : ℕ} (H : LocalSquareGridHamiltonian q L) (ψ φ : GridVec q L) :
    H.apply (ψ + φ) = H.apply ψ + H.apply φ := by
  funext c
  simp only [LocalSquareGridHamiltonian.apply, Pi.add_apply, mul_add,
    Finset.sum_add_distrib]
  abel

/-- The global action commutes with scalar multiplication of the lattice vector. -/
theorem apply_smul {q L : ℕ} (H : LocalSquareGridHamiltonian q L) (θ : ℂ)
    (ψ : GridVec q L) : H.apply (fun c => θ * ψ c) = fun c => θ * H.apply ψ c := by
  funext c
  simp only [LocalSquareGridHamiltonian.apply]
  have hv : (∑ v : Site L, ∑ j : Fin q, (H.hv v) (c v) j * (θ * ψ (configSet c v j)))
      = θ * (∑ v : Site L, ∑ j : Fin q, (H.hv v) (c v) j * ψ (configSet c v j)) :=
    sum₂_mul_left (fun v j => (H.hv v) (c v) j) θ (fun v j => ψ (configSet c v j))
  have he : (∑ e : GridEdge L, ∑ p : Fin q × Fin q,
        (H.he e) (edgeIndex (c (edgeEndpoints e).1, c (edgeEndpoints e).2)) (edgeIndex p)
          * (θ * ψ (configSetEdge c e p)))
      = θ * (∑ e : GridEdge L, ∑ p : Fin q × Fin q,
        (H.he e) (edgeIndex (c (edgeEndpoints e).1, c (edgeEndpoints e).2)) (edgeIndex p)
          * ψ (configSetEdge c e p)) :=
    sum₂_mul_left
      (fun e p => (H.he e) (edgeIndex (c (edgeEndpoints e).1, c (edgeEndpoints e).2))
        (edgeIndex p)) θ (fun e p => ψ (configSetEdge c e p))
  rw [hv, he, mul_add]

/-- On a ground eigenvector the quadratic form is the energy times the squared norm. -/
theorem gridInner_apply_eq {q L : ℕ} (H : LocalSquareGridHamiltonian q L)
    (E₀ : ℝ) (Ω : GridVec q L) (hΩ : H.apply Ω = fun c => E₀ * Ω c) :
    (gridInner Ω (H.apply Ω)).re = E₀ * (gridNorm Ω) ^ 2 := by
  rw [hΩ]
  exact gridInner_self_smul_re Ω E₀

/-! ## The full-system gap forces uniqueness of the ground vector up to phase -/

/-- Gap-implies-uniqueness: every normalized ground vector `φ` at the same
energy satisfies `|⟪Ω, φ⟫| = 1` (gap applied to `φ` itself), and the deflating
vector `φ - ⟪Ω,φ⟫ • Ω` is again an `E₀` eigenvector orthogonal to `Ω`, on which
the gap inequality forces its norm to vanish. -/
theorem isUniqueGroundVector_of_gap {q L : ℕ} {H : LocalSquareGridHamiltonian q L}
    {E₀ : ℝ} {Ω : GridVec q L} {Δ : ℝ}
    (hΩ : IsGroundVector H E₀ Ω) (hgap : HasFullSystemGap H E₀ Ω Δ) (hΔ : 0 < Δ) :
    ∀ φ : GridVec q L, IsGroundVector H E₀ φ →
      ∃ θ : ℂ, ‖θ‖ = 1 ∧ φ = (fun c => θ * Ω c) := by
  intro φ hφ
  have hnormΩ : gridNorm Ω = 1 := hΩ.1
  have hnormφ : gridNorm φ = 1 := hφ.1
  have happlyΩ : H.apply Ω = fun c => E₀ * Ω c := hΩ.2.1
  have happlyφ : H.apply φ = fun c => E₀ * φ c := hφ.2.1
  set θ : ℂ := gridInner Ω φ with hθ
  -- The deflating vector is again in the ground eigenspace.
  have happlyψ : H.apply (fun c => φ c - θ * Ω c)
      = fun c => E₀ * (φ c - θ * Ω c) := by
    have hkey : (fun c => φ c - θ * Ω c) = φ + (fun c => (-θ) * Ω c) := by
      funext c
      simp [sub_eq_add_neg, neg_mul]
    rw [hkey, apply_add H φ (fun c => (-θ) * Ω c), apply_smul H (-θ) Ω,
      happlyφ, happlyΩ]
    funext c
    simp only [Pi.add_apply]
    ring
  -- Orthogonality: `⟪Ω, φ - θ • Ω⟫ = θ - θ * ‖Ω‖² = 0`.
  have hinn : gridInner Ω (fun c => φ c - θ * Ω c) = 0 := by
    simp [gridInner_sub_smul_right, gridInner_self, hnormΩ, hθ, sub_self]
  have hgapψ := hgap (fun c => φ c - θ * Ω c)
  rw [happlyψ] at hgapψ
  -- The gap left-hand side vanishes on the deflating vector.
  have hleft : (gridInner (fun c => φ c - θ * Ω c)
      (fun c => E₀ * (φ c - θ * Ω c))).re
      - E₀ * (gridNorm (fun c => φ c - θ * Ω c)) ^ 2 = 0 := by
    rw [gridInner_self_smul_re, sub_self]
  rw [hleft, hinn, Complex.normSq_zero, sub_zero] at hgapψ
  -- `0 ≥ Δ * ‖ψ‖²` with `Δ > 0` forces `‖ψ‖ = 0`.
  have hsq : (gridNorm (fun c => φ c - θ * Ω c)) ^ 2 ≤ 0 :=
    nonpos_of_mul_nonpos_right hgapψ hΔ
  have hnormψ : gridNorm (fun c => φ c - θ * Ω c) = 0 :=
    eq_zero_of_pow_eq_zero (le_antisymm hsq (sq_nonneg _))
  have hψ0 : (fun c => φ c - θ * Ω c) = 0 :=
    (gridNorm_eq_zero_iff _).mp hnormψ
  have hφθ : φ = fun c => θ * Ω c := by
    funext c
    have hcong : φ c - θ * Ω c = 0 := by simpa using congrFun hψ0 c
    exact sub_eq_zero.mp hcong
  -- Normalization of `φ` forces `‖θ‖ = 1`.
  refine ⟨θ, ?_, hφθ⟩
  have hθnorm : gridNorm (fun c => θ * Ω c) = ‖θ‖ * gridNorm Ω := gridNorm_smul Ω θ
  rw [hnormΩ, mul_one] at hθnorm
  rw [← hφθ, hnormφ] at hθnorm
  exact hθnorm.symm

/-- Packaged form: a ground vector together with the full-system gap is the
unique ground vector up to phase. -/
theorem isUniqueGroundVector_of_gap' {q L : ℕ} {H : LocalSquareGridHamiltonian q L}
    {E₀ : ℝ} {Ω : GridVec q L} {Δ : ℝ}
    (hΩ : IsGroundVector H E₀ Ω) (hgap : HasFullSystemGap H E₀ Ω Δ) (hΔ : 0 < Δ) :
    IsUniqueGroundVector H E₀ Ω :=
  ⟨hΩ, isUniqueGroundVector_of_gap hΩ hgap hΔ⟩

/-! ## Grid edges, bond dimensions, and bond-one PEPS data -/

/-- A concrete horizontal edge at the origin of the open grid; the open `L×L`
grid has at least one edge as soon as `2 ≤ L`. -/
def gridEdge00 (L : ℕ) (h : 2 ≤ L) : GridEdge L where
  val := (⟨0, by omega⟩, ⟨0, by omega⟩, true)
  property := by
    show GridEdgeValidB L (⟨0, by omega⟩, ⟨0, by omega⟩, true) = true
    show decide (0 + 1 < L) = true
    exact decide_eq_true (by omega)

/-- The open `L×L` grid has at least one nearest-neighbour edge for `2 ≤ L`. -/
theorem gridEdge_nonempty (L : ℕ) (h : 2 ≤ L) : Nonempty (GridEdge L) :=
  ⟨gridEdge00 L h⟩

/-- Every bond dimension is bounded by the maximum bond dimension. -/
theorem bond_le_maxBond {q L : ℕ} (A : PepsData q L) (e : GridEdge L) :
    A.bond e ≤ A.maxBond :=
  Finset.le_sup (Finset.mem_univ e)

/-- On a grid with at least one edge the maximum bond dimension is positive. -/
theorem maxBond_pos {q L : ℕ} (A : PepsData q L) (hL : 2 ≤ L) : 0 < A.maxBond := by
  obtain ⟨e⟩ := gridEdge_nonempty L hL
  exact lt_of_lt_of_le (A.bond_pos e) (bond_le_maxBond A e)

/-- Bond-one PEPS data: the virtual index is forced to the unique value and each
vertex tensor is an arbitrary function of the physical index only. -/
def productPeps {q L : ℕ} (f : (v : Site L) → Fin q → ℂ) : PepsData q L where
  bond := fun _ => 1
  bond_pos := fun _ => Nat.one_pos
  tensor := fun v _ j => f v j

/-- Every summand of a bond-one PEPS contraction is the same product vector
amplitude, so the contraction is the product vector itself. -/
theorem pepsVector_productPeps {q L : ℕ} (f : (v : Site L) → Fin q → ℂ)
    (c : GridConfig q L) :
    pepsVector (productPeps f) c = ∏ v : Site L, f v (c v) := by
  show (∑ a : (e : GridEdge L) → Fin ((productPeps f).bond e),
      ∏ v : Site L, (productPeps f).tensor v (fun e _ => a e) (c v))
    = ∏ v : Site L, f v (c v)
  set a₀ : (e : GridEdge L) → Fin ((productPeps f).bond e) :=
    fun e => ⟨0, (productPeps f).bond_pos e⟩
  have hall : ∀ x : (e : GridEdge L) → Fin ((productPeps f).bond e), x = a₀ := by
    intro x
    funext e
    ext
    have hz : (x e).val = 0 := by
      have h := (x e).isLt
      have hb : (productPeps f).bond e = 1 := rfl
      omega
    rw [hz]
  rw [Fintype.sum_eq_single a₀]
  · simp [productPeps]
  · intro x hx
    exact absurd (hall x) hx

/-- The maximum bond dimension of bond-one PEPS data is one on grids with edges. -/
theorem productPeps_maxBond {q L : ℕ} (f : (v : Site L) → Fin q → ℂ) (hL : 2 ≤ L) :
    (productPeps f).maxBond = 1 := by
  apply le_antisymm
  · exact Finset.sup_le fun e _ => by simp [productPeps]
  · obtain ⟨e⟩ := gridEdge_nonempty L hL
    have h2 : (productPeps f).bond e ≤ (productPeps f).maxBond := bond_le_maxBond _ e
    have h1 : (productPeps f).bond e = 1 := rfl
    rw [h1] at h2
    exact h2

/-- A lattice vector is a product vector if it factorises over the sites. -/
def IsProductVector {q L : ℕ} (Ω : GridVec q L) : Prop :=
  ∃ f : (v : Site L) → Fin q → ℂ, ∀ c : GridConfig q L, Ω c = ∏ v : Site L, f v (c v)

/-- The vector contracted from bond-one PEPS data is a product vector. -/
theorem isProductVector_pepsVector_productPeps {q L : ℕ}
    (f : (v : Site L) → Fin q → ℂ) : IsProductVector (pepsVector (productPeps f)) :=
  ⟨f, fun c => pepsVector_productPeps f c⟩

/-! ## Approximation up to phase -/

/-- A normalized vector is approximated by itself with error zero (and hence
with any nonnegative error). -/
theorem approximatesUpToPhase_self_of_norm_one {q L : ℕ} {Ω : GridVec q L}
    (hΩ : gridNorm Ω = 1) (err : ℝ) (herr : 0 ≤ err) :
    ApproximatesUpToPhase Ω Ω err := by
  have hne : Ω ≠ 0 := by
    rintro rfl
    rw [gridNorm_zero] at hΩ
    exact zero_ne_one hΩ
  refine ⟨hne, 0, ?_⟩
  rw [hΩ]
  have h1 : (((1 : ℝ)⁻¹ : ℝ) : ℂ) = 1 := by simp
  have h2 : Complex.exp (((0 : ℝ) : ℂ) * Complex.I) = 1 := by simp
  rw [h1, h2]
  have h3 : (fun c => (1 : ℂ) * Ω c - 1 * Ω c) = 0 := by
    funext c
    simp
  rw [h3, gridNorm_zero]
  exact herr

/-- Larger error budgets are weaker requirements. -/
theorem approximatesUpToPhase_mono {q L : ℕ} {Φ Ω : GridVec q L} {err err' : ℝ}
    (hle : err ≤ err') (h : ApproximatesUpToPhase Φ Ω err) :
    ApproximatesUpToPhase Φ Ω err' :=
  ⟨h.1, h.2.imp fun _θ hθ => le_trans hθ hle⟩

/-! ## The G32 statement for product ground vectors -/

/--
The frozen `Frozen.G32` statement holds under the extra hypothesis that the
unique ground vector is a product vector: take `C = c = 1` and the bond-one
PEPS `productPeps f` of the product factorisation; the contracted vector is
exactly `Ω`, the maximum bond dimension is `1 ≤ L = 1 * L^1`, and the
normalized-vector error is `0 ≤ L⁻¹`.  The unrestricted statement for
entangled ground vectors is the open area-law content and is not claimed.
-/
theorem g5_product_ground (q : ℕ) (J Δ : ℝ) (_hq : 2 ≤ q) (_hJ : 0 < J) (_hΔ : 0 < Δ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (L : ℕ), 2 ≤ L →
        ∀ (H : LocalSquareGridHamiltonian q L),
          H.IsHermitian → H.BoundedBy J →
          ∀ (E₀ : ℝ) (Ω : GridVec q L),
            IsUniqueGroundVector H E₀ Ω →
            HasFullSystemGap H E₀ Ω Δ →
            IsProductVector Ω →
            ∃ A : PepsData q L,
              (A.maxBond : ℝ) ≤ C * (L : ℝ) ^ c ∧
              ApproximatesUpToPhase (pepsVector A) Ω ((L : ℝ)⁻¹) := by
  refine ⟨1, 1, by norm_num, by norm_num, ?_⟩
  intro L hL H _hH _hB E₀ Ω hΩ _hgap hprod
  obtain ⟨f, hf⟩ := hprod
  refine ⟨productPeps f, ?_, ?_⟩
  · rw [productPeps_maxBond f hL]
    rw [Real.rpow_one, one_mul]
    exact_mod_cast (le_trans (by norm_num : (1:ℕ) ≤ 2) hL)
  · have hnorm : gridNorm Ω = 1 := hΩ.1.1
    have hne : Ω ≠ 0 := by
      rintro rfl
      rw [gridNorm_zero] at hnorm
      exact zero_ne_one hnorm
    have heq : pepsVector (productPeps f) = Ω := by
      funext c
      rw [pepsVector_productPeps f c]
      exact (hf c).symm
    rw [heq]
    exact approximatesUpToPhase_self_of_norm_one hnorm _ (by positivity)

end QuantumInformationStructures.AreaLawTensorInterfaces
