import Qatlib.Foundations.PureStateMath.MixedState
open Qatlib.Foundations.PureStateMath
/-!
# Vocabulary for the area-law construction contracts

Interface vocabulary for the fixed source "Polynomial PEPS
approximation of gapped square-grid ground states" (2026-09-24): open `L×L`
nearest-neighbor square grids, on-site and nearest-neighbor Hermitian terms of
bounded operator norm, unique ground vectors with a full-system gap
`H − E₀ I ⪰ Δ (I − |Ω⟩⟨Ω|)`, and PEPS data obtained by placing
`∑_{a<D_e} |a⟩⊗|a⟩` on each edge and applying one arbitrary linear map per
vertex.

Conventions: sites are `Fin L × Fin L` with open boundary conditions; a spin
configuration is a function `Site L → Fin q`, and a lattice vector is a
function on configurations (the standard ℓ² space of the finite configuration
set).  A PEPS is data only: the vertex maps need not be isometries and the
contracted vector need not be normalized.  This model records representation
data; it asserts nothing about finding tensors efficiently or contracting
them (those obligations belong to G2/G3 of the same unit).
-/
namespace QuantumInformationStructures.AreaLawTensorInterfacesModel

set_option autoImplicit false

open scoped BigOperators

/-! ## Open square grid -/

/-- A site of the open `L×L` square grid `Λ_L = {1,…,L}²`, indexed `Fin L × Fin L`. -/
abbrev Site (L : ℕ) := Fin L × Fin L

/-- Raw nearest-neighbor edge datum of the open grid: a site plus a direction
(`true` = horizontal step `col → col+1`, `false` = vertical step `row → row+1`). -/
abbrev GridEdgeRaw (L : ℕ) := Fin L × Fin L × Bool

/-- Validity of a raw edge: the stepped endpoint must stay inside the open grid. -/
def GridEdgeValidB (L : ℕ) (e : GridEdgeRaw L) : Bool :=
  match e with
  | (_r, c, true) => decide (c.val + 1 < L)
  | (r, _c, false) => decide (r.val + 1 < L)

/-- Validity of a raw edge as a proposition (the Boolean decision is decidable). -/
def GridEdgeValid (L : ℕ) (e : GridEdgeRaw L) : Prop :=
  GridEdgeValidB L e = true

instance (L : ℕ) (e : GridEdgeRaw L) : Decidable (GridEdgeValid L e) :=
  inferInstanceAs (Decidable (GridEdgeValidB L e = true))

/-- A nearest-neighbor edge of the open `L×L` square grid `E(Λ_L)`. -/
abbrev GridEdge (L : ℕ) := {e : GridEdgeRaw L // GridEdgeValid L e}

instance (L : ℕ) : Fintype (GridEdge L) := by
  unfold GridEdge; infer_instance

/-- The two endpoints of a grid edge, in the order
`(row, col) → (row, col+1)` (horizontal) or `(row, col) → (row+1, col)` (vertical). -/
def edgeEndpoints {L : ℕ} (e : GridEdge L) : Site L × Site L :=
  match e with
  | ⟨(r, c, true), h⟩ =>
      ((r, c), (r, ⟨c.val + 1, by
        simp only [GridEdgeValid, GridEdgeValidB] at h; exact of_decide_eq_true h⟩))
  | ⟨(r, c, false), h⟩ =>
      ((r, c), (⟨r.val + 1, by
        simp only [GridEdgeValid, GridEdgeValidB] at h; exact of_decide_eq_true h⟩, c))

/-- Incidence: a site is an endpoint of an edge. -/
def EdgeHas {L : ℕ} (e : GridEdge L) (v : Site L) : Prop :=
  v = (edgeEndpoints e).1 ∨ v = (edgeEndpoints e).2

/-! ## Lattice vectors and local terms -/

/-- Spin configurations of `q`-dimensional on-site systems on the open grid. -/
abbrev GridConfig (q L : ℕ) := Site L → Fin q

/-- Lattice vectors: complex functions on the finite configuration set, with the
standard ℓ² inner product. -/
abbrev GridVec (q L : ℕ) := GridConfig q L → ℂ

/-- ℓ² inner product on lattice vectors, `⟪ψ, φ⟫ = ∑_c conj(ψ c) * φ c`. -/
noncomputable def gridInner {q L : ℕ} (ψ φ : GridVec q L) : ℂ :=
  ∑ c : GridConfig q L, starRingEnd ℂ (ψ c) * φ c

/-- ℓ² norm of a lattice vector, `‖ψ‖ = sqrt(∑_c |ψ c|²)`. -/
noncomputable def gridNorm {q L : ℕ} (ψ : GridVec q L) : ℝ :=
  Real.sqrt (∑ c : GridConfig q L, Complex.normSq (ψ c))

/-- On-site Hermitian term on a `q`-dimensional site, as a house `Operator`. -/
abbrev OnSiteTerm (q : ℕ) := Operator q

/-- Nearest-neighbor term on a pair of `q`-dimensional sites, as a house
`Operator` on `Fin (q*q) ≃ Fin q × Fin q` (endpoint order fixed by
`edgeEndpoints`). -/
abbrev EdgeTerm (q : ℕ) := Operator (q * q)

/-- Index identification `Fin q × Fin q ≃ Fin (q*q)` for edge-term matrix indices. -/
def edgeIndex {q : ℕ} : Fin q × Fin q → Fin (q * q) := finProdFinEquiv

/-- A local Hamiltonian on the open `L×L` grid: on-site terms `h_v` and
nearest-neighbor terms `h_e`, each supported on its designated site or edge. -/
structure LocalSquareGridHamiltonian (q L : ℕ) where
  /-- On-site summands `h_v`, supported on the site `v`. -/
  hv : Site L → OnSiteTerm q
  /-- Nearest-neighbor summands `h_e`, supported on the edge `e`. -/
  he : GridEdge L → EdgeTerm q

/-- Hermiticity of every local summand (`h_v† = h_v`, `h_e† = h_e`). -/
def LocalSquareGridHamiltonian.IsHermitian {q L : ℕ}
    (H : LocalSquareGridHamiltonian q L) : Prop :=
  (∀ v : Site L, (H.hv v).conjTranspose = H.hv v) ∧
    (∀ e : GridEdge L, (H.he e).conjTranspose = H.he e)

/-- Bounded interaction strength: every summand has operator norm at most `J`. -/
def LocalSquareGridHamiltonian.BoundedBy {q L : ℕ}
    (H : LocalSquareGridHamiltonian q L) (J : ℝ) : Prop :=
  (∀ v : Site L, OperatorSpectralNorm (H.hv v) ≤ J) ∧
    (∀ e : GridEdge L, OperatorSpectralNorm (H.he e) ≤ J)

/-- The configuration obtained by forcing the spin at `v` to `j`. -/
def configSet {q L : ℕ} (c : GridConfig q L) (v : Site L) (j : Fin q) : GridConfig q L :=
  Function.update c v j

/-- The configuration obtained by forcing both spins of `e` to `p = (j₁, j₂)`,
in endpoint order. -/
def configSetEdge {q L : ℕ} (c : GridConfig q L) (e : GridEdge L)
    (p : Fin q × Fin q) : GridConfig q L :=
  Function.update (Function.update c (edgeEndpoints e).1 p.1) (edgeEndpoints e).2 p.2

/-- Global action `Hψ = ∑_v h_v ψ + ∑_e h_e ψ` of a local square-grid Hamiltonian,
in the configuration representation: each summand acts only on its designated
site or edge, and fixes the other spins. -/
noncomputable def LocalSquareGridHamiltonian.apply {q L : ℕ}
    (H : LocalSquareGridHamiltonian q L) (ψ : GridVec q L) : GridVec q L :=
  fun c =>
    (∑ v : Site L, ∑ j : Fin q,
        (H.hv v) (c v) j * ψ (configSet c v j)) +
    (∑ e : GridEdge L, ∑ p : Fin q × Fin q,
        (H.he e) (edgeIndex (c (edgeEndpoints e).1, c (edgeEndpoints e).2))
          (edgeIndex p) * ψ (configSetEdge c e p))

/-! ## Unique ground vector and the full-system gap -/

/-- `Ω` is a normalized ground vector of `H` at energy `E₀`, and `E₀` is the
bottom of the spectrum (`⟨ψ, Hψ⟩ ≥ E₀ ‖ψ‖²` for every lattice vector `ψ`). -/
def IsGroundVector {q L : ℕ} (H : LocalSquareGridHamiltonian q L)
    (E₀ : ℝ) (Ω : GridVec q L) : Prop :=
  gridNorm Ω = 1 ∧ H.apply Ω = (fun c => E₀ * Ω c) ∧
    ∀ ψ : GridVec q L, E₀ * (gridNorm ψ) ^ 2 ≤ (gridInner ψ (H.apply ψ)).re

/-- The ground vector is unique up to phase: every normalized ground vector at
energy `E₀` is `θ • Ω` with `|θ| = 1`. -/
def IsUniqueGroundVector {q L : ℕ} (H : LocalSquareGridHamiltonian q L)
    (E₀ : ℝ) (Ω : GridVec q L) : Prop :=
  IsGroundVector H E₀ Ω ∧
    ∀ φ : GridVec q L, IsGroundVector H E₀ φ →
      ∃ θ : ℂ, ‖θ‖ = 1 ∧ φ = (fun c => θ * Ω c)

/-- Full-system spectral gap in the source form
`H − E₀ I ⪰ Δ (I − |Ω⟩⟨Ω|)`: for every lattice vector `ψ`,
`⟨ψ, Hψ⟩ − E₀‖ψ‖² ≥ Δ (‖ψ‖² − |⟨Ω,ψ⟩|²)`. -/
def HasFullSystemGap {q L : ℕ} (H : LocalSquareGridHamiltonian q L)
    (E₀ : ℝ) (Ω : GridVec q L) (Δ : ℝ) : Prop :=
  ∀ ψ : GridVec q L,
    (gridInner ψ (H.apply ψ)).re - E₀ * (gridNorm ψ) ^ 2 ≥
      Δ * ((gridNorm ψ) ^ 2 - Complex.normSq (gridInner Ω ψ))

/-! ## PEPS data and the contracted vector -/

/-- PEPS data on the open `L×L` grid: a positive bond dimension `D_e` on every
edge, and at every vertex an arbitrary linear map
`A_v : (⊗_{e∋v} ℂ^{D_e}) → ℂ^q`, written in index form as
`A_v : (∀ e ∋ v, Fin (D_e)) → Fin q → ℂ`.  The maps need not be isometries. -/
structure PepsData (q L : ℕ) where
  /-- Virtual bond dimension on each edge (positive). -/
  bond : GridEdge L → ℕ
  /-- Bond dimensions are positive, so every virtual space is nontrivial. -/
  bond_pos : ∀ e : GridEdge L, 0 < bond e
  /-- Vertex tensor: `A_v` evaluated on the physical index and the virtual
  indices of the edges incident to `v`. -/
  tensor : (v : Site L) → ((e : GridEdge L) → EdgeHas e v → Fin (bond e)) → Fin q → ℂ

/-- Maximum bond dimension `max_e D_e` of PEPS data. -/
noncomputable def PepsData.maxBond {q L : ℕ} (A : PepsData q L) : ℕ :=
  Finset.univ.sup (fun e : GridEdge L => A.bond e)

/-- The PEPS contraction: place `∑_{a<D_e} |a⟩⊗|a⟩` on every edge and apply each
vertex map `A_v`; the amplitude of the configuration `c` is
`∑_{bond assignments a} ∏_v A_v(c_v, a|_{e∋v})`.  The resulting vector need
not be normalized and may be zero. -/
noncomputable def pepsVector {q L : ℕ} (A : PepsData q L) : GridVec q L :=
  fun c =>
    ∑ a : (e : GridEdge L) → Fin (A.bond e),
      ∏ v : Site L, A.tensor v (fun e _ => a e) (c v)

/-- Global normalized-vector error up to phase: the PEPS vector `Φ` is nonzero,
and after normalizing it there is a phase `θ` with
`‖Φ/‖Φ‖ − e^{iθ} Ω‖ ≤ err`.  This is the entire-vector error of the source
theorem (equation (1.3)), not a local-observable statement. -/
def ApproximatesUpToPhase {q L : ℕ} (Φ Ω : GridVec q L) (err : ℝ) : Prop :=
  Φ ≠ 0 ∧
    ∃ θ : ℝ,
      gridNorm (fun c => (gridNorm Φ)⁻¹ * Φ c - Complex.exp (θ * Complex.I) * Ω c) ≤ err

end QuantumInformationStructures.AreaLawTensorInterfacesModel
