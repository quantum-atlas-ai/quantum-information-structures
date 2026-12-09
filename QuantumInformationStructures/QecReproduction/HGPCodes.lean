module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.TensorProduct.Matrix
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic
public import Qatlib.Concepts.CodingDecoding.CssRecovery.CodingDecoding

/-!
# Hypergraph-product codes: finite `rep2 × rep2` and `rep3 × rep3`

For `H1 = H2 = [1 1]`, the Tillich--Zémor hypergraph product has
`n = n1*n2 + m1*m2 = 5`; for `[1 1 1]` it has `n=10`.  This file records both
finite CSS tables and proves the compatibility condition, together with the
general block construction.  The literature distance lower bound and general
rank formulas are not formalized here.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

open Qatlib.Concepts.CodingDecoding.CssTesters
open Qatlib.Concepts.CodingDecoding.CssTesters.CssCode
open Qatlib.Concepts.CodingDecoding.CssTesters.CodingDecoding
open Qatlib.Concepts.CodingDecoding.CssRecovery
open Matrix
open Module
open scoped Kronecker TensorProduct

namespace QecReproduction


/-! ## `rep3 × rep3` finite instance

The Python/GF(2) table has ``n=10``, ``k=4``, and rank 3 on each side.  This
file records the explicit Hx/Hz tables and the compatibility theorem; the
finite distance ``d=2`` is checked by the qec_repro class enumeration, not
formalized here.
-/

/-- X checks of HGP(rep3,rep3): supports `{0,3,6,9}`, `{1,4,7,9}`, `{2,5,8,9}`. -/
def hgpRep3Hx : Matrix (Fin 3) (Fin 10) (ZMod 2) :=
  !![1, 0, 0, 1, 0, 0, 1, 0, 0, 1;
     0, 1, 0, 0, 1, 0, 0, 1, 0, 1;
     0, 0, 1, 0, 0, 1, 0, 0, 1, 1]

/-- Z checks of HGP(rep3,rep3): supports `{0,1,2,9}`, `{3,4,5,9}`, `{6,7,8,9}`. -/
def hgpRep3Hz : Matrix (Fin 3) (Fin 10) (ZMod 2) :=
  !![1, 1, 1, 0, 0, 0, 0, 0, 0, 1;
     0, 0, 0, 1, 1, 1, 0, 0, 0, 1;
     0, 0, 0, 0, 0, 0, 1, 1, 1, 1]

/-- Source contract for `QecReproduction.hgpRep3_compat` with the stated hypotheses. -/
theorem hgpRep3_compat : hgpRep3Hx * hgpRep3Hzᵀ = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- The finite `[[10,4,2]]` CSS instance (rank/k are Python/Citation facts). -/
def hgpRep3 : CssData (Fin 10) (Fin 3) (Fin 3) where
  hX := hgpRep3Hx
  hZ := hgpRep3Hz
  hcompat := hgpRep3_compat

/-- Source contract for `QecReproduction.hgpRep3_finite_parameters` with the stated hypotheses. -/
theorem hgpRep3_finite_parameters :
    Fintype.card (Fin 10) = 10 ∧ Fintype.card (Fin 3) = 3 := by
  decide

/-! ## General hypergraph product

The following index types are equivalent to the `Fin` dimensions in the
design note; the extra `Fin 0` summand is a proof-friendly block-matrix
encoding. -/

abbrev hgpXRows (m1 n2 : Nat) := (Fin m1 × Fin n2) ⊕ Fin 0
abbrev hgpZRows (n1 m2 : Nat) := (Fin n1 × Fin m2) ⊕ Fin 0
abbrev hgpCols (n1 n2 m1 m2 : Nat) := (Fin n1 × Fin n2) ⊕ (Fin m1 × Fin m2)

def hgpHx {m1 n1 m2 n2 : Nat}
    (A : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (B : Matrix (Fin m2) (Fin n2) (ZMod 2)) :
    Matrix (hgpXRows m1 n2) (hgpCols n1 n2 m1 m2) (ZMod 2) :=
  fromBlocks (A ⊗ₖ (1 : Matrix (Fin n2) (Fin n2) (ZMod 2)))
    ((1 : Matrix (Fin m1) (Fin m1) (ZMod 2)) ⊗ₖ Bᵀ) 0 0

def hgpHz {m1 n1 m2 n2 : Nat}
    (A : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (B : Matrix (Fin m2) (Fin n2) (ZMod 2)) :
    Matrix (hgpZRows n1 m2) (hgpCols n1 n2 m1 m2) (ZMod 2) :=
  fromBlocks ((1 : Matrix (Fin n1) (Fin n1) (ZMod 2)) ⊗ₖ B)
    (Aᵀ ⊗ₖ (1 : Matrix (Fin m2) (Fin m2) (ZMod 2))) 0 0

/-- Source contract for `QecReproduction.hgp_compat` with the stated hypotheses. -/
theorem hgp_compat {m1 n1 m2 n2 : Nat}
    (A : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (B : Matrix (Fin m2) (Fin n2) (ZMod 2)) :
    hgpHx A B * (hgpHz A B)ᵀ = 0 := by
  unfold hgpHx hgpHz
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
  have h1 : (A ⊗ₖ (1 : Matrix (Fin n2) (Fin n2) (ZMod 2))) *
      ((1 : Matrix (Fin n1) (Fin n1) (ZMod 2)) ⊗ₖ Bᵀ) = A ⊗ₖ Bᵀ := by
    rw [← Matrix.mul_kronecker_mul]
    simp
  have h2 : ((1 : Matrix (Fin m1) (Fin m1) (ZMod 2)) ⊗ₖ Bᵀ) *
      (A ⊗ₖ (1 : Matrix (Fin m2) (Fin m2) (ZMod 2))) = A ⊗ₖ Bᵀ := by
    rw [← Matrix.mul_kronecker_mul]
    simp
  have h1' : (A ⊗ₖ (1 : Matrix (Fin n2) (Fin n2) (ZMod 2))) *
      ((1 : Matrix (Fin n1) (Fin n1) (ZMod 2)) ⊗ₖ B)ᵀ = A ⊗ₖ Bᵀ := by
    rw [← Matrix.kroneckerMap_transpose]
    simpa using h1
  have h2' : ((1 : Matrix (Fin m1) (Fin m1) (ZMod 2)) ⊗ₖ Bᵀ) *
      (Aᵀ ⊗ₖ (1 : Matrix (Fin m2) (Fin m2) (ZMod 2)))ᵀ = A ⊗ₖ Bᵀ := by
    rw [← Matrix.kroneckerMap_transpose]
    simpa using h2
  ext i j
  rcases i with ⟨⟩ | ⟨⟩ <;> rcases j with ⟨⟩ | ⟨⟩ <;>
    simp [h1', h2']
  ring_nf
  rw [show (2 : ZMod 2) = 0 by decide]
  simp

/-- General HGP as a finite CSS table (index types are the block types
above, equivalent to the usual `Fin` dimensions). -/
def hgp {m1 n1 m2 n2 : Nat}
    (A : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (B : Matrix (Fin m2) (Fin n2) (ZMod 2)) :
    CssData (hgpCols n1 n2 m1 m2) (hgpXRows m1 n2) (hgpZRows n1 m2) where
  hX := hgpHx A B
  hZ := hgpHz A B
  hcompat := hgp_compat A B

/-- The image of a pair of subspace inclusions under the tensor-product
pairing has dimension equal to the product of the subspace dimensions. -/
lemma finrank_map₂_mk_of_field
    {K P Q : Type*} [Field K]
    [AddCommGroup P] [Module K P] [FiniteDimensional K P]
    [AddCommGroup Q] [Module K Q] [FiniteDimensional K Q]
    (p : Submodule K P) (q : Submodule K Q) :
    Module.finrank K (Submodule.map₂ (TensorProduct.mk K P Q) p q) =
      Module.finrank K p * Module.finrank K q := by
  classical
  obtain ⟨p', hp'⟩ := Submodule.exists_isCompl p
  obtain ⟨q', hq'⟩ := Submodule.exists_isCompl q
  let πp : P →ₗ[K] p := p.projectionOnto p' hp'
  let πq : Q →ₗ[K] q := q.projectionOnto q' hq'
  have hleft : (TensorProduct.map πp πq).comp (TensorProduct.mapIncl p q) = LinearMap.id := by
    apply TensorProduct.ext'
    intro x y
    simp [TensorProduct.mapIncl, TensorProduct.map_tmul, πp, πq]
  have hinj : Function.Injective (TensorProduct.mapIncl p q) := by
    intro x y hxy
    have hx : TensorProduct.map πp πq (TensorProduct.mapIncl p q x) = x :=
      DFunLike.congr_fun hleft x
    have hy : TensorProduct.map πp πq (TensorProduct.mapIncl p q y) = y :=
      DFunLike.congr_fun hleft y
    have h := congrArg (TensorProduct.map πp πq) hxy
    simpa [hx, hy] using h
  have hfin :
      Module.finrank K (LinearMap.range (TensorProduct.mapIncl p q)) =
        Module.finrank K p * Module.finrank K q := by
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_tensorProduct]
  rw [← TensorProduct.range_mapIncl]
  exact hfin

/-- General Kronecker rank over a field: `rank(A ⊗ B) = rank A * rank B`.
This is proved by identifying `A ⊗ B` with `TensorProduct.map` of the
associated linear maps, using `TensorProduct.range_map` and the fact that
tensoring a pair of subspace inclusions is injective over a field. -/
theorem rank_kronecker_of_field
    {K : Type*} [Field K]
    {m n p q : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    (A : Matrix m n K) (B : Matrix p q K) :
    (A ⊗ₖ B).rank = A.rank * B.rank := by
  classical
  let bm : Module.Basis m K (m → K) := Pi.basisFun K m
  let bn : Module.Basis n K (n → K) := Pi.basisFun K n
  let bp : Module.Basis p K (p → K) := Pi.basisFun K p
  let bq : Module.Basis q K (q → K) := Pi.basisFun K q
  rw [Matrix.rank_eq_finrank_range_toLin (A ⊗ₖ B)
    (bm.tensorProduct bp) (bn.tensorProduct bq)]
  rw [Matrix.toLin_kronecker]
  simp only [bm, bn, bp, bq, Matrix.toLin_eq_toLin', Matrix.toLin'_apply']
  calc
    Module.finrank K (LinearMap.range
        (TensorProduct.map (Matrix.toLin bn bm A) (Matrix.toLin bq bp B))) =
        Module.finrank K (Submodule.map₂ (TensorProduct.mk K (m → K) (p → K))
          (LinearMap.range (Matrix.toLin bn bm A))
          (LinearMap.range (Matrix.toLin bq bp B))) :=
      LinearEquiv.finrank_eq (LinearEquiv.ofEq _ _
        (TensorProduct.range_map (Matrix.toLin bn bm A) (Matrix.toLin bq bp B)))
    _ = Module.finrank K (LinearMap.range (Matrix.toLin bn bm A)) *
        Module.finrank K (LinearMap.range (Matrix.toLin bq bp B)) :=
      finrank_map₂_mk_of_field _ _
    _ = A.rank * B.rank := by
      have hA : Matrix.toLin bn bm A = A.mulVecLin := by
        change Matrix.toLin (Pi.basisFun K n) (Pi.basisFun K m) A = A.mulVecLin
        rw [Matrix.toLin_eq_toLin']
        rfl
      have hB : Matrix.toLin bq bp B = B.mulVecLin := by
        change Matrix.toLin (Pi.basisFun K q) (Pi.basisFun K p) B = B.mulVecLin
        rw [Matrix.toLin_eq_toLin']
        rfl
      rw [hA, hB, Matrix.rank, Matrix.rank]

/-! ## Classical-code distance vocabulary (TZ foundation) -/

/-- Classical binary code defined by a parity-check matrix: `ker H`. -/
def classicalCode {m n : Nat} (H : Matrix (Fin m) (Fin n) (ZMod 2)) :
    Set (Fin n → ZMod 2) :=
  {x | H *ᵥ x = 0}

/-- Hamming weight of a binary vector on an arbitrary finite index type. -/
def classicalWeight {ι : Type*} [Fintype ι] [_decidableEqι : DecidableEq ι]
    (x : ι → ZMod 2) : Nat :=
  (Finset.univ.filter fun i => x i ≠ 0).card

/-- Minimum nonzero codeword weight of the code `ker H`, as an `ℕ∞` value.
If the code has no nonzero vector, the `sInf` convention is `⊤`; this is
recorded explicitly to keep the empty-code boundary separate from a false
zero-distance claim. -/
noncomputable def classicalDistance {m n : Nat}
    (H : Matrix (Fin m) (Fin n) (ZMod 2)) : ℕ∞ :=
  sInf {w : ℕ∞ | ∃ x : Fin n → ZMod 2,
    x ∈ classicalCode H ∧ x ≠ 0 ∧ (classicalWeight x : ℕ∞) = w}

/-- Source contract for `QecReproduction.zero_mem_classicalCode` with the stated hypotheses. -/
@[simp] lemma zero_mem_classicalCode {m n : Nat}
    (H : Matrix (Fin m) (Fin n) (ZMod 2)) : (0 : Fin n → ZMod 2) ∈ classicalCode H := by
  simp [classicalCode]

/-- Source contract for `QecReproduction.classicalWeight_zero` with the stated hypotheses. -/
@[simp] lemma classicalWeight_zero {ι : Type*} [Fintype ι] [DecidableEq ι] :
    classicalWeight (0 : ι → ZMod 2) = 0 := by
  simp [classicalWeight]

/-- The TZ transpose code is the kernel of `Hᵀ`: the code described by the
transpose Tanner graph.  Its length is the number of checks of `H`.  This is
the standard `d_Aᵀ` object in the Tillich--Zémor bound; it is **not** the row
space of `H`.  When `H` has full row rank this code is zero, so its distance
is `⊤` by the empty-code convention. -/
def classicalDualCode {m n : Nat} (H : Matrix (Fin m) (Fin n) (ZMod 2)) :
    Set (Fin m → ZMod 2) :=
  {x | Hᵀ *ᵥ x = 0}

/-- Minimum nonzero weight in the transpose code `ker Hᵀ`.  Empty code uses
the same `sInf ∅ = ⊤` convention. -/
noncomputable def classicalDualDistance {m n : Nat}
    (H : Matrix (Fin m) (Fin n) (ZMod 2)) : ℕ∞ :=
  sInf {w : ℕ∞ | ∃ x : Fin m → ZMod 2,
    x ∈ classicalDualCode H ∧ x ≠ 0 ∧ (classicalWeight x : ℕ∞) = w}

/-- Source contract for `QecReproduction.classicalDualDistance_le_weight` with the stated hypotheses. -/
lemma classicalDualDistance_le_weight {m n : Nat}
    (H : Matrix (Fin m) (Fin n) (ZMod 2)) {x : Fin m → ZMod 2}
    (hx : x ∈ classicalDualCode H) (hx0 : x ≠ 0) :
    classicalDualDistance H ≤ (classicalWeight x : ℕ∞) := by
  unfold classicalDualDistance
  exact sInf_le ⟨x, hx, hx0, rfl⟩

/-- The defining lower-bound property of `classicalDistance`: every nonzero
codeword has weight at least the classical distance. -/
lemma classicalDistance_le_weight {m n : Nat}
    (H : Matrix (Fin m) (Fin n) (ZMod 2)) {x : Fin n → ZMod 2}
    (hx : x ∈ classicalCode H) (hx0 : x ≠ 0) :
    classicalDistance H ≤ (classicalWeight x : ℕ∞) := by
  unfold classicalDistance
  exact sInf_le ⟨x, hx, hx0, rfl⟩

/-- A nonzero codeword of weight `w` gives the distance bound `d ≤ w`. -/
lemma classicalDistance_le_of_weight {m n : Nat}
    (H : Matrix (Fin m) (Fin n) (ZMod 2)) {x : Fin n → ZMod 2} {w : Nat}
    (hx : x ∈ classicalCode H) (hx0 : x ≠ 0) (hw : classicalWeight x = w) :
    classicalDistance H ≤ (w : ℕ∞) := by
  simpa [hw] using classicalDistance_le_weight H hx hx0

/-- The X-check syndrome at row `(i,j)` splits into the two HGP blocks:
`A` acts on the `V₁⊗V₂` block and the transpose action of `B` acts on the
`W₁⊗W₂` block. -/
lemma hgpHx_mulVec_apply {m1 n1 m2 n2 : Nat}
    (A : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (B : Matrix (Fin m2) (Fin n2) (ZMod 2))
    (x : hgpCols n1 n2 m1 m2 → ZMod 2) (i : Fin m1) (j : Fin n2) :
    (hgpHx A B *ᵥ x) (Sum.inl (i, j)) =
      (∑ i' : Fin n1, A i i' * x (Sum.inl (i', j))) +
        (∑ j' : Fin m2, B j' j * x (Sum.inr (i, j'))) := by
  simp [hgpHx, Matrix.mulVec, dotProduct,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]

/-- The Z-check syndrome at row `(i,j)` splits into `B` acting on the
`V₁⊗V₂` block and `Aᵀ` acting on the `W₁⊗W₂` block. -/
lemma hgpHz_mulVec_apply {m1 n1 m2 n2 : Nat}
    (A : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (B : Matrix (Fin m2) (Fin n2) (ZMod 2))
    (x : hgpCols n1 n2 m1 m2 → ZMod 2) (i : Fin n1) (j : Fin m2) :
    (hgpHz A B *ᵥ x) (Sum.inl (i, j)) =
      (∑ j' : Fin n2, B j j' * x (Sum.inl (i, j'))) +
        (∑ i' : Fin m1, A i' i * x (Sum.inr (i', j))) := by
  simp [hgpHz, Matrix.mulVec, dotProduct,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]

/-- The X-check equation, expanded by block rows. -/
theorem hgpHx_mulVec_eq_zero_iff {m1 n1 m2 n2 : Nat}
    (A : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (B : Matrix (Fin m2) (Fin n2) (ZMod 2))
    (x : hgpCols n1 n2 m1 m2 → ZMod 2) :
    hgpHx A B *ᵥ x = 0 ↔
      ∀ (i : Fin m1) (j : Fin n2),
        (∑ i' : Fin n1, A i i' * x (Sum.inl (i', j))) +
          (∑ j' : Fin m2, B j' j * x (Sum.inr (i, j'))) = 0 := by
  constructor
  · intro h i j
    have h' := congrFun h (Sum.inl (i, j))
    simpa [hgpHx_mulVec_apply] using h'
  · intro h
    funext r
    rcases r with r | r
    · rcases r with ⟨i, j⟩
      simpa [hgpHx_mulVec_apply] using h i j
    · exact Fin.elim0 r

/-- The Z-check equation, expanded by block rows. -/
theorem hgpHz_mulVec_eq_zero_iff {m1 n1 m2 n2 : Nat}
    (A : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (B : Matrix (Fin m2) (Fin n2) (ZMod 2))
    (x : hgpCols n1 n2 m1 m2 → ZMod 2) :
    hgpHz A B *ᵥ x = 0 ↔
      ∀ (i : Fin n1) (j : Fin m2),
        (∑ j' : Fin n2, B j j' * x (Sum.inl (i, j'))) +
          (∑ i' : Fin m1, A i' i * x (Sum.inr (i', j))) = 0 := by
  constructor
  · intro h i j
    have h' := congrFun h (Sum.inl (i, j))
    simpa [hgpHz_mulVec_apply] using h'
  · intro h
    funext r
    rcases r with r | r
    · rcases r with ⟨i, j⟩
      simpa [hgpHz_mulVec_apply] using h i j
    · exact Fin.elim0 r

/-- Horizontal concatenation of two matrices with the same row type. -/
def hconcat {K : Type*} {a c d : Type*} (M : Matrix a c K) (N : Matrix a d K) :
    Matrix a (c ⊕ d) K :=
  fun i j => Sum.elim (M i) (N i) j

/-- Source contract for `QecReproduction.hconcat_mulVec` with the stated hypotheses. -/
lemma hconcat_mulVec {K : Type*} [Field K] {a c d : Type*}
    [Fintype c] [Fintype d] (M : Matrix a c K) (N : Matrix a d K) (x : c ⊕ d → K) :
    hconcat M N *ᵥ x = M *ᵥ (x ∘ Sum.inl) + N *ᵥ (x ∘ Sum.inr) := by
  ext i
  simp [hconcat, mulVec, dotProduct, Fintype.sum_sum_type]

/-- Split an HGP physical vector into the `V₁ ⊗ V₂` and `W₁ ⊗ W₂` blocks. -/
def toBlocks {n1 n2 m1 m2 : Nat}
    (x : hgpCols n1 n2 m1 m2 → ZMod 2) :
    ((Fin n1 × Fin n2 → ZMod 2) × (Fin m1 × Fin m2 → ZMod 2)) :=
  (fun p => x (Sum.inl p), fun q => x (Sum.inr q))

/-- Reassemble an HGP physical vector from its two blocks. -/
def ofBlocks {n1 n2 m1 m2 : Nat}
    (u : Fin n1 × Fin n2 → ZMod 2) (v : Fin m1 × Fin m2 → ZMod 2) :
    hgpCols n1 n2 m1 m2 → ZMod 2 :=
  Sum.elim u v

/-- Source contract for `QecReproduction.toBlocks_ofBlocks` with the stated hypotheses. -/
@[simp] lemma toBlocks_ofBlocks {n1 n2 m1 m2 : Nat}
    (u : Fin n1 × Fin n2 → ZMod 2) (v : Fin m1 × Fin m2 → ZMod 2) :
    toBlocks (ofBlocks u v) = (u, v) := by
  ext p <;> rfl

/-- Source contract for `QecReproduction.ofBlocks_toBlocks` with the stated hypotheses. -/
@[simp] lemma ofBlocks_toBlocks {n1 n2 m1 m2 : Nat}
    (x : hgpCols n1 n2 m1 m2 → ZMod 2) :
    ofBlocks (toBlocks x).1 (toBlocks x).2 = x := by
  ext p
  rcases p with p | p <;> rfl

/-- Weight in the `V₁ ⊗ V₂` block. -/
def blockWeightU {n1 n2 m1 m2 : Nat}
    (x : hgpCols n1 n2 m1 m2 → ZMod 2) : Nat :=
  classicalWeight (toBlocks x).1

/-- Weight in the `W₁ ⊗ W₂` block. -/
def blockWeightV {n1 n2 m1 m2 : Nat}
    (x : hgpCols n1 n2 m1 m2 → ZMod 2) : Nat :=
  classicalWeight (toBlocks x).2

/-- Source contract for `QecReproduction.classicalWeight_ofBlocks` with the stated hypotheses. -/
lemma classicalWeight_ofBlocks {n1 n2 m1 m2 : Nat}
    (u : Fin n1 × Fin n2 → ZMod 2) (v : Fin m1 × Fin m2 → ZMod 2) :
    classicalWeight (ofBlocks u v) = classicalWeight u + classicalWeight v := by
  simp [classicalWeight, ofBlocks, Fintype.sum_sum_type, Finset.card_filter]

/-- Source contract for `QecReproduction.weight_eq_blockWeightU_add_blockWeightV` with the stated hypotheses. -/
lemma weight_eq_blockWeightU_add_blockWeightV {n1 n2 m1 m2 : Nat}
    (x : hgpCols n1 n2 m1 m2 → ZMod 2) :
    classicalWeight x = blockWeightU x + blockWeightV x := by
  calc
    classicalWeight x = classicalWeight (ofBlocks (toBlocks x).1 (toBlocks x).2) := by
      rw [ofBlocks_toBlocks]
    _ = classicalWeight (toBlocks x).1 + classicalWeight (toBlocks x).2 :=
      classicalWeight_ofBlocks _ _
    _ = blockWeightU x + blockWeightV x := rfl

/-- Source contract for `QecReproduction.blockWeightU_le_weight` with the stated hypotheses. -/
lemma blockWeightU_le_weight {n1 n2 m1 m2 : Nat}
    (x : hgpCols n1 n2 m1 m2 → ZMod 2) :
    blockWeightU x ≤ classicalWeight x := by
  have h := weight_eq_blockWeightU_add_blockWeightV x
  omega

/-- Source contract for `QecReproduction.blockWeightV_le_weight` with the stated hypotheses. -/
lemma blockWeightV_le_weight {n1 n2 m1 m2 : Nat}
    (x : hgpCols n1 n2 m1 m2 → ZMod 2) :
    blockWeightV x ≤ classicalWeight x := by
  have h := weight_eq_blockWeightU_add_blockWeightV x
  omega

/-- Restrict the columns of a matrix to a finite set of column indices. -/
def restrictCols {m n : Nat} (A : Matrix (Fin m) (Fin n) (ZMod 2))
    (s : Finset (Fin n)) : Matrix (Fin m) {i // i ∈ s} (ZMod 2) :=
  fun i j => A i j.1

/-- Restrict the rows of a matrix to a finite set of row indices. -/
def restrictRows {m n : Nat} (B : Matrix (Fin m) (Fin n) (ZMod 2))
    (t : Finset (Fin m)) : Matrix {i // i ∈ t} (Fin n) (ZMod 2) :=
  fun i j => B i.1 j

/-- The HGP matrix restricted to row support `s` and column support `t`.
Its column type is the support block, not a `Fin` cardinality. -/
def restrictedHx {m1 n1 m2 n2 : Nat}
    (A : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (B : Matrix (Fin m2) (Fin n2) (ZMod 2))
    (s : Finset (Fin n1)) (t : Finset (Fin m2)) :
    Matrix (hgpXRows m1 n2)
      ((({i // i ∈ s}) × Fin n2) ⊕ (Fin m1 × ({j // j ∈ t}))) (ZMod 2) :=
  Matrix.fromBlocks
    ((restrictCols A s) ⊗ₖ (1 : Matrix (Fin n2) (Fin n2) (ZMod 2)))
    ((1 : Matrix (Fin m1) (Fin m1) (ZMod 2)) ⊗ₖ (restrictRows B t)ᵀ)
    0 0

/-- The support columns of the restricted HGP as columns of the full HGP. -/
def hgpRestrictColEmbed {n1 n2 m1 m2 : Nat}
    (s : Finset (Fin n1)) (t : Finset (Fin m2)) :
    ((({i // i ∈ s}) × Fin n2) ⊕ (Fin m1 × ({j // j ∈ t}))) →
      hgpCols n1 n2 m1 m2
  | Sum.inl (i, j) => Sum.inl (i.1, j)
  | Sum.inr (i, j) => Sum.inr (i, j.1)

/-- Source contract for `QecReproduction.restrictedHx_eq_submatrix` with the stated hypotheses. -/
lemma restrictedHx_eq_submatrix {m1 n1 m2 n2 : Nat}
    (A : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (B : Matrix (Fin m2) (Fin n2) (ZMod 2))
    (s : Finset (Fin n1)) (t : Finset (Fin m2)) :
    restrictedHx A B s t =
      (hgpHx A B).submatrix id (hgpRestrictColEmbed s t) := by
  classical
  ext i j
  rcases i with ⟨ri, rj⟩ | i0
  · rcases j with ⟨ci, cj⟩ | ⟨ci, cj⟩
    · simp [restrictedHx, hgpHx, hgpRestrictColEmbed, restrictCols,
        Matrix.fromBlocks_apply₁₁, Matrix.one_apply]
    · simp [restrictedHx, hgpHx, hgpRestrictColEmbed, restrictRows,
        Matrix.fromBlocks_apply₁₂, Matrix.one_apply,
        Matrix.transpose_apply]
  · exact Fin.elim0 i0

/-- Restrict columns and reindex the support type to `Fin s.card`. -/
noncomputable def restrictColsFin {m n : Nat} (A : Matrix (Fin m) (Fin n) (ZMod 2))
    (s : Finset (Fin n)) : Matrix (Fin m) (Fin s.card) (ZMod 2) :=
  (restrictCols A s).submatrix id (Finset.equivFin s).symm

/-- Restrict rows and reindex the support type to `Fin t.card`. -/
noncomputable def restrictRowsFin {m n : Nat} (B : Matrix (Fin m) (Fin n) (ZMod 2))
    (t : Finset (Fin m)) : Matrix (Fin t.card) (Fin n) (ZMod 2) :=
  (restrictRows B t).submatrix (Finset.equivFin t).symm id

/-- The support columns of the restricted HGP, reindexed by cardinalities. -/
noncomputable def hgpSupportColsEquiv {n1 n2 m1 m2 : Nat}
    (s : Finset (Fin n1)) (t : Finset (Fin m2)) :
    hgpCols s.card n2 m1 t.card ≃
      ((({i // i ∈ s}) × Fin n2) ⊕ (Fin m1 × ({j // j ∈ t}))) :=
  Equiv.sumCongr
    (Equiv.prodCongr (Finset.equivFin s).symm (Equiv.refl (Fin n2)))
    (Equiv.prodCongr (Equiv.refl (Fin m1)) (Finset.equivFin t).symm)

/-- Source contract for `QecReproduction.hgpHx_restrict_reindex` with the stated hypotheses. -/
lemma hgpHx_restrict_reindex {m1 n1 m2 n2 : Nat}
    (A : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (B : Matrix (Fin m2) (Fin n2) (ZMod 2))
    (s : Finset (Fin n1)) (t : Finset (Fin m2)) :
    Matrix.reindex (Equiv.refl (hgpXRows m1 n2)) (hgpSupportColsEquiv s t)
        (hgpHx (restrictColsFin A s) (restrictRowsFin B t)) =
      restrictedHx A B s t := by
  classical
  ext i j
  rcases i with ⟨ri, rj⟩ | i0
  · rcases j with ⟨ci, cj⟩ | ⟨ci, cj⟩
    · simp [Matrix.reindex_apply, hgpSupportColsEquiv, restrictedHx, hgpHx,
        restrictColsFin, restrictRowsFin, restrictCols,
        Matrix.fromBlocks_apply₁₁, Matrix.one_apply]
    · simp [Matrix.reindex_apply, hgpSupportColsEquiv, restrictedHx, hgpHx,
        restrictColsFin, restrictRowsFin, restrictRows,
        Matrix.fromBlocks_apply₁₂, Matrix.one_apply, Matrix.transpose_apply]
  · exact Fin.elim0 i0

/-- Reindex a vector on the support block to the small `Fin`-indexed HGP. -/
noncomputable def supportVecEquiv {n1 n2 m1 m2 : Nat}
    (s : Finset (Fin n1)) (t : Finset (Fin m2)) :
    ((({i // i ∈ s}) × Fin n2) ⊕ (Fin m1 × ({j // j ∈ t})) → ZMod 2) ≃ₗ[ZMod 2]
      (hgpCols s.card n2 m1 t.card → ZMod 2) :=
  LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (hgpSupportColsEquiv s t)

/-- Source contract for `QecReproduction.restrictedHx_mulVec_eq_zero_iff_supportVec` with the stated hypotheses. -/
lemma restrictedHx_mulVec_eq_zero_iff_supportVec {m1 n1 m2 n2 : Nat}
    (A : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (B : Matrix (Fin m2) (Fin n2) (ZMod 2))
    (s : Finset (Fin n1)) (t : Finset (Fin m2))
    (x : ((({i // i ∈ s}) × Fin n2) ⊕ (Fin m1 × ({j // j ∈ t}))) → ZMod 2) :
    restrictedHx A B s t *ᵥ x = 0 ↔
      hgpHx (restrictColsFin A s) (restrictRowsFin B t) *ᵥ
        (supportVecEquiv s t x) = 0 := by
  classical
  let N := hgpHx (restrictColsFin A s) (restrictRowsFin B t)
  have hMat : restrictedHx A B s t =
      Matrix.reindex (Equiv.refl (hgpXRows m1 n2)) (hgpSupportColsEquiv s t) N := by
    simpa [N] using (hgpHx_restrict_reindex (A := A) (B := B) s t).symm
  have hlin := Matrix.mulVecLin_reindex (R := ZMod 2)
    (e₁ := Equiv.refl (hgpXRows m1 n2)) (e₂ := hgpSupportColsEquiv s t) N
  rw [hMat]
  change (Matrix.reindex (Equiv.refl (hgpXRows m1 n2)) (hgpSupportColsEquiv s t) N).mulVecLin x = 0 ↔
    N.mulVecLin ((supportVecEquiv s t) x) = 0
  rw [hlin]
  simp [supportVecEquiv]

/-- The Z-check matrix restricted to the same support block. -/
def restrictedHz {m1 n1 m2 n2 : Nat}
    (A : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (B : Matrix (Fin m2) (Fin n2) (ZMod 2))
    (s : Finset (Fin n1)) (t : Finset (Fin m2)) :
    Matrix ((({i // i ∈ s}) × ({j // j ∈ t})) ⊕ Fin 0)
      ((({i // i ∈ s}) × Fin n2) ⊕ (Fin m1 × ({j // j ∈ t}))) (ZMod 2) :=
  Matrix.fromBlocks
    ((1 : Matrix ({i // i ∈ s}) ({i // i ∈ s}) (ZMod 2)) ⊗ₖ restrictRows B t)
    ((restrictCols A s)ᵀ ⊗ₖ
      (1 : Matrix ({j // j ∈ t}) ({j // j ∈ t}) (ZMod 2))) 0 0

/-- Row embedding of the restricted Z-check block into the full HGP. -/
def hgpRestrictZRowEmbed {n1 m2 : Nat}
    (s : Finset (Fin n1)) (t : Finset (Fin m2)) :
    ((({i // i ∈ s}) × ({j // j ∈ t})) ⊕ Fin 0) → hgpZRows n1 m2
  | Sum.inl (i, j) => Sum.inl (i.1, j.1)
  | Sum.inr z => Fin.elim0 z

/-- Source contract for `QecReproduction.restrictedHz_eq_submatrix` with the stated hypotheses. -/
lemma restrictedHz_eq_submatrix {m1 n1 m2 n2 : Nat}
    (A : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (B : Matrix (Fin m2) (Fin n2) (ZMod 2))
    (s : Finset (Fin n1)) (t : Finset (Fin m2)) :
    restrictedHz A B s t =
      (hgpHz A B).submatrix (hgpRestrictZRowEmbed s t) (hgpRestrictColEmbed s t) := by
  classical
  ext i j
  rcases i with ⟨ri, rj⟩ | i0
  · rcases j with ⟨ci, cj⟩ | ⟨ci, cj⟩
    · simp [restrictedHz, hgpHz, hgpRestrictZRowEmbed, hgpRestrictColEmbed,
        restrictRows, Matrix.fromBlocks_apply₁₁, Matrix.one_apply]
    · simp [restrictedHz, hgpHz, hgpRestrictZRowEmbed, hgpRestrictColEmbed,
        restrictCols, Matrix.fromBlocks_apply₁₂, Matrix.one_apply,
        Matrix.transpose_apply]
  · exact Fin.elim0 i0

/-- Row reindexing of the small HGP Z rows onto the support block. -/
noncomputable def hgpSupportZRowsEquiv {n1 m2 : Nat}
    (s : Finset (Fin n1)) (t : Finset (Fin m2)) :
    hgpZRows s.card t.card ≃
      ((({i // i ∈ s}) × ({j // j ∈ t})) ⊕ Fin 0) :=
  Equiv.sumCongr
    (Equiv.prodCongr (Finset.equivFin s).symm (Finset.equivFin t).symm)
    (Equiv.refl (Fin 0))

/-- Source contract for `QecReproduction.hgpHz_restrict_reindex` with the stated hypotheses. -/
lemma hgpHz_restrict_reindex {m1 n1 m2 n2 : Nat}
    (A : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (B : Matrix (Fin m2) (Fin n2) (ZMod 2))
    (s : Finset (Fin n1)) (t : Finset (Fin m2)) :
    Matrix.reindex (hgpSupportZRowsEquiv s t) (hgpSupportColsEquiv s t)
        (hgpHz (restrictColsFin A s) (restrictRowsFin B t)) =
      restrictedHz A B s t := by
  classical
  ext i j
  rcases i with ⟨ri, rj⟩ | i0
  · rcases j with ⟨ci, cj⟩ | ⟨ci, cj⟩
    · simp [Matrix.reindex_apply, hgpSupportZRowsEquiv, hgpSupportColsEquiv,
        restrictedHz, hgpHz, restrictColsFin, restrictRowsFin,
        restrictRows, Matrix.fromBlocks_apply₁₁, Matrix.one_apply]
    · simp [Matrix.reindex_apply, hgpSupportZRowsEquiv, hgpSupportColsEquiv,
        restrictedHz, hgpHz, restrictColsFin, restrictRowsFin, restrictCols,
        Matrix.fromBlocks_apply₁₂, Matrix.one_apply,
        Matrix.transpose_apply]
  · exact Fin.elim0 i0

/-- Embed a restricted Z-row vector into the full HGP row space by zero on the
complement. -/
def embedZRowVec {n1 m2 : Nat} (s : Finset (Fin n1)) (t : Finset (Fin m2))
    (w : ((({i // i ∈ s}) × ({j // j ∈ t})) ⊕ Fin 0) → ZMod 2) :
    hgpZRows n1 m2 → ZMod 2
  | Sum.inl (i, j) =>
      if hi : i ∈ s then
        if hj : j ∈ t then w (Sum.inl (⟨i, hi⟩, ⟨j, hj⟩)) else 0
      else 0
  | Sum.inr z => Fin.elim0 z

/-- Source contract for `QecReproduction.hgpRestrictZRowEmbed_injective` with the stated hypotheses. -/
lemma hgpRestrictZRowEmbed_injective {n1 m2 : Nat}
    (s : Finset (Fin n1)) (t : Finset (Fin m2)) :
    Function.Injective (hgpRestrictZRowEmbed (n1 := n1) (m2 := m2) s t) := by
  intro x y h
  rcases x with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ | x0 <;>
  rcases y with ⟨⟨i', hi'⟩, ⟨j', hj'⟩⟩ | y0 <;>
    simp [hgpRestrictZRowEmbed] at h ⊢
  all_goals first | exact h | exact Fin.elim0 x0 | exact Fin.elim0 y0

/-- Source contract for `QecReproduction.embedZRowVec_zero_of_not_mem_range` with the stated hypotheses. -/
lemma embedZRowVec_zero_of_not_mem_range {n1 m2 : Nat}
    (s : Finset (Fin n1)) (t : Finset (Fin m2))
    (w : ((({i // i ∈ s}) × ({j // j ∈ t})) ⊕ Fin 0) → ZMod 2)
    (b : hgpZRows n1 m2)
    (hb : b ∉ Set.range (hgpRestrictZRowEmbed (n1 := n1) (m2 := m2) s t)) :
    embedZRowVec s t w b = 0 := by
  rcases b with ⟨i, j⟩ | b0
  · by_cases hi : i ∈ s
    · by_cases hj : j ∈ t
      · exfalso
        apply hb
        exact ⟨Sum.inl (⟨i, hi⟩, ⟨j, hj⟩), by simp [hgpRestrictZRowEmbed]⟩
      · simp [embedZRowVec, hj]
    · simp [embedZRowVec, hi]
  · exact Fin.elim0 b0

/-- Embed a support-block vector into the full HGP column space by zero on the
complement. -/
def embedSupportVec {n1 n2 m1 m2 : Nat}
    (s : Finset (Fin n1)) (t : Finset (Fin m2))
    (x : ((({i // i ∈ s}) × Fin n2) ⊕ (Fin m1 × ({j // j ∈ t}))) → ZMod 2) :
    hgpCols n1 n2 m1 m2 → ZMod 2
  | Sum.inl (i, j) => if h : i ∈ s then x (Sum.inl (⟨i, h⟩, j)) else 0
  | Sum.inr (i, j) => if h : j ∈ t then x (Sum.inr (i, ⟨j, h⟩)) else 0

/-- A matrix-vector product with a vector supported on the image of an
injective column embedding equals the corresponding submatrix product. -/
lemma mulVec_eq_submatrix_mulVec_of_support {K α β γ : Type*} [Field K]
    [Fintype β] [DecidableEq β] [Fintype γ]
    (M : Matrix α β K) (e : γ → β) (he : Function.Injective e) (y : β → K)
    (hy : ∀ b, b ∉ Set.range e → y b = 0) :
    M *ᵥ y = M.submatrix id e *ᵥ (y ∘ e) := by
  ext i
  rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
  simp only [Matrix.submatrix_apply, Function.comp_apply]
  have hzero : ∀ b ∈ (Finset.univ : Finset β), b ∉ Finset.univ.image e →
      M i b * y b = 0 := by
    intro b _ hb
    have hb' : b ∉ Set.range e := by
      intro hbr
      obtain ⟨c, hc⟩ := hbr
      exact hb (Finset.mem_image.mpr ⟨c, Finset.mem_univ c, hc⟩)
    exact mul_eq_zero_of_right _ (hy b hb')
  rw [← Finset.sum_subset (Finset.subset_univ _) hzero]
  rw [Finset.sum_image]
  · simp
  · intro x _ y _ hxy
    exact he hxy

/-- Source contract for `QecReproduction.hgpRestrictColEmbed_injective` with the stated hypotheses. -/
lemma hgpRestrictColEmbed_injective {n1 n2 m1 m2 : Nat}
    (s : Finset (Fin n1)) (t : Finset (Fin m2)) :
    Function.Injective (hgpRestrictColEmbed (n1 := n1) (n2 := n2) (m1 := m1) (m2 := m2) s t) := by
  intro x y h
  rcases x with ⟨⟨i, hi⟩, j⟩ | ⟨i, ⟨j, hj⟩⟩ <;>
  rcases y with ⟨⟨i', hi'⟩, j'⟩ | ⟨i', ⟨j', hj'⟩⟩ <;>
    simp [hgpRestrictColEmbed] at h ⊢
  all_goals exact h

/-- A support vector embedded in the full HGP column space is zero outside
the image of the support-column embedding. -/
lemma embedSupportVec_zero_of_not_mem_range {n1 n2 m1 m2 : Nat}
    (s : Finset (Fin n1)) (t : Finset (Fin m2))
    (x : ((({i // i ∈ s}) × Fin n2) ⊕ (Fin m1 × ({j // j ∈ t}))) → ZMod 2)
    (b : hgpCols n1 n2 m1 m2)
    (hb : b ∉ Set.range (hgpRestrictColEmbed (n1 := n1) (n2 := n2) (m1 := m1) (m2 := m2) s t)) :
    embedSupportVec s t x b = 0 := by
  rcases b with ⟨i, j⟩ | ⟨i, j⟩
  · by_cases hi : i ∈ s
    · exfalso
      apply hb
      exact ⟨Sum.inl (⟨i, hi⟩, j), by simp [hgpRestrictColEmbed]⟩
    · simp [embedSupportVec, hi]
  · by_cases hj : j ∈ t
    · exfalso
      apply hb
      exact ⟨Sum.inr (i, ⟨j, hj⟩), by simp [hgpRestrictColEmbed]⟩
    · simp [embedSupportVec, hj]

/-- A matrix whose rows vanish outside the support columns acts on a row vector
by zero-extension of its column-restricted product. -/
lemma mulVec_eq_embedSupportVec_of_submatrix_col
    {n1 n2 m1 m2 : Nat} {R : Type*} [Fintype R]
    (W : Matrix (hgpCols n1 n2 m1 m2) R (ZMod 2))
    (s : Finset (Fin n1)) (t : Finset (Fin m2)) (w : R → ZMod 2)
    (hzero : ∀ c, c ∉ Set.range (hgpRestrictColEmbed
      (n1 := n1) (n2 := n2) (m1 := m1) (m2 := m2) s t) → ∀ r, W c r = 0) :
    W *ᵥ w = embedSupportVec s t
      (W.submatrix (hgpRestrictColEmbed
        (n1 := n1) (n2 := n2) (m1 := m1) (m2 := m2) s t) id *ᵥ w) := by
  classical
  ext c
  by_cases hc : c ∈ Set.range (hgpRestrictColEmbed
    (n1 := n1) (n2 := n2) (m1 := m1) (m2 := m2) s t)
  · rcases hc with ⟨c', rfl⟩
    rcases c' with ⟨⟨i, hi⟩, j⟩ | ⟨i, ⟨j, hj⟩⟩
    · simp [Matrix.mulVec, dotProduct, embedSupportVec, hgpRestrictColEmbed, hi]
    · simp [Matrix.mulVec, dotProduct, embedSupportVec, hgpRestrictColEmbed, hj]
  · rw [embedSupportVec_zero_of_not_mem_range]
    · simp only [Matrix.mulVec, dotProduct]
      apply Finset.sum_eq_zero
      intro r _
      rw [hzero c hc r, zero_mul]
    · exact hc


/-- A full Z-check row indexed by the support block is supported only on the
support columns. -/
lemma hgpHz_restrictZ_row_zero {m1 n1 m2 n2 : Nat}
    (A : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (B : Matrix (Fin m2) (Fin n2) (ZMod 2))
    (s : Finset (Fin n1)) (t : Finset (Fin m2))
    (r : ((({i // i ∈ s}) × ({j // j ∈ t})) ⊕ Fin 0))
    (c : hgpCols n1 n2 m1 m2)
    (hc : c ∉ Set.range (hgpRestrictColEmbed
      (n1 := n1) (n2 := n2) (m1 := m1) (m2 := m2) s t)) :
    hgpHz A B (hgpRestrictZRowEmbed (n1 := n1) (m2 := m2) s t r) c = 0 := by
  classical
  rcases r with ⟨⟨ri, hi⟩, ⟨rj, hj⟩⟩ | r0
  · rcases c with ⟨ci, cj⟩ | ⟨ci, cj⟩
    · have hci : ci ∉ s := by
        intro hci
        apply hc
        exact ⟨Sum.inl (⟨ci, hci⟩, cj), by simp [hgpRestrictColEmbed]⟩
      have hne : ri ≠ ci := by
        intro h
        apply hci
        simpa [h] using hi
      simp [hgpHz, hgpRestrictZRowEmbed, Matrix.fromBlocks_apply₁₁, hne]
    · have hcj : cj ∉ t := by
        intro hcj
        apply hc
        exact ⟨Sum.inr (ci, ⟨cj, hcj⟩), by simp [hgpRestrictColEmbed]⟩
      have hne : rj ≠ cj := by
        intro h
        apply hcj
        simpa [h] using hj
      simp [hgpHz, hgpRestrictZRowEmbed, Matrix.fromBlocks_apply₁₂,
        hne, Matrix.transpose_apply]
  · exact Fin.elim0 r0

/-- Source contract for `QecReproduction.hgpHx_mulVec_embedSupportVec` with the stated hypotheses. -/
lemma hgpHx_mulVec_embedSupportVec {m1 n1 m2 n2 : Nat}
    (A : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (B : Matrix (Fin m2) (Fin n2) (ZMod 2))
    (s : Finset (Fin n1)) (t : Finset (Fin m2))
    (x : ((({i // i ∈ s}) × Fin n2) ⊕ (Fin m1 × ({j // j ∈ t}))) → ZMod 2) :
    hgpHx A B *ᵥ embedSupportVec s t x =
      restrictedHx A B s t *ᵥ x := by
  classical
  let e := hgpRestrictColEmbed (n1 := n1) (n2 := n2) (m1 := m1) (m2 := m2) s t
  have he : Function.Injective e := hgpRestrictColEmbed_injective s t
  have hy : ∀ b, b ∉ Set.range e → embedSupportVec s t x b = 0 :=
    embedSupportVec_zero_of_not_mem_range s t x
  rw [mulVec_eq_submatrix_mulVec_of_support (hgpHx A B) e he (embedSupportVec s t x) hy]
  rw [← restrictedHx_eq_submatrix]
  congr 1
  ext j
  rcases j with ⟨⟨i, hi⟩, j⟩ | ⟨i, ⟨j, hj⟩⟩
  · simp [e, embedSupportVec, hgpRestrictColEmbed, hi]
  · simp [e, embedSupportVec, hgpRestrictColEmbed, hj]

/-- The support-block kernel extends by zero to a kernel vector of the full
HGP. -/
lemma hgpHx_embedSupportVec_mem_ker {m1 n1 m2 n2 : Nat}
    (A : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (B : Matrix (Fin m2) (Fin n2) (ZMod 2))
    (s : Finset (Fin n1)) (t : Finset (Fin m2))
    (x : ((({i // i ∈ s}) × Fin n2) ⊕ (Fin m1 × ({j // j ∈ t}))) → ZMod 2)
    (hx : restrictedHx A B s t *ᵥ x = 0) :
    hgpHx A B *ᵥ embedSupportVec s t x = 0 := by
  rw [hgpHx_mulVec_embedSupportVec]
  exact hx

/-- Embed a vector on a finite support into the ambient finite vector space,
filling the complement with zero. -/
def embedVec {n : Nat} (s : Finset (Fin n))
    (w : {i // i ∈ s} → ZMod 2) : Fin n → ZMod 2 :=
  fun i => if h : i ∈ s then w ⟨i, h⟩ else 0

/-- Source contract for `QecReproduction.restrictCols_mulVec_embedVec` with the stated hypotheses. -/
lemma restrictCols_mulVec_embedVec {m n : Nat}
    (A : Matrix (Fin m) (Fin n) (ZMod 2)) (s : Finset (Fin n))
    (w : {i // i ∈ s} → ZMod 2) :
    A *ᵥ embedVec s w = restrictCols A s *ᵥ w := by
  ext i
  rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
  simp only [restrictCols, embedVec]
  simp_rw [mul_dite, mul_zero]
  rw [← Finset.sum_attach_eq_sum_dite s (fun x => A i x.1 * w x)]
  simp

/-- Source contract for `QecReproduction.embedVec_mem_classicalCode` with the stated hypotheses. -/
lemma embedVec_mem_classicalCode {m n : Nat}
    (A : Matrix (Fin m) (Fin n) (ZMod 2)) (s : Finset (Fin n))
    (w : {i // i ∈ s} → ZMod 2)
    (h : restrictCols A s *ᵥ w = 0) :
    embedVec s w ∈ classicalCode A := by
  simpa [classicalCode, restrictCols_mulVec_embedVec] using h

/-- Source contract for `QecReproduction.classicalWeight_embedVec_eq` with the stated hypotheses. -/
lemma classicalWeight_embedVec_eq {n : Nat} (s : Finset (Fin n))
    (w : {i // i ∈ s} → ZMod 2) :
    classicalWeight (embedVec s w) = classicalWeight w := by
  let L : Finset (Fin n) := Finset.univ.filter fun i => embedVec s w i ≠ 0
  let R : Finset {i // i ∈ s} := Finset.univ.filter fun p => w p ≠ 0
  have hmem : ∀ i, i ∈ L → i ∈ s := by
    intro i hi
    by_contra h
    have hzero : embedVec s w i = 0 := by simp [embedVec, h]
    have hne : embedVec s w i ≠ 0 := by simpa [L] using hi
    exact hne hzero
  have hcard : L.card = R.card := by
    refine Finset.card_bij (fun i hi => (⟨i, hmem i hi⟩ : {j // j ∈ s})) ?_ ?_ ?_
    · intro i hi
      have hLi : embedVec s w i ≠ 0 := by simpa [L] using hi
      have hw : w ⟨i, hmem i hi⟩ ≠ 0 := by
        simpa [embedVec, hmem i hi] using hLi
      simpa [R] using hw
    · intro i hi j hj h
      exact congrArg Subtype.val h
    · intro b hb
      refine ⟨b.1, ?_, ?_⟩
      · have hwb : w b ≠ 0 := by simpa [R] using hb
        have : embedVec s w b.1 ≠ 0 := by
          simpa [embedVec, b.2] using hwb
        simpa [L] using this
      · exact Subtype.ext rfl
  simpa [classicalWeight, L, R] using hcard

/-- Source contract for `QecReproduction.classicalWeight_embedVec_le` with the stated hypotheses. -/
lemma classicalWeight_embedVec_le {n : Nat} (s : Finset (Fin n))
    (w : {i // i ∈ s} → ZMod 2) :
    classicalWeight (embedVec s w) ≤ classicalWeight w := by
  rw [classicalWeight_embedVec_eq]

/-- Source contract for `QecReproduction.embedVec_ne_zero` with the stated hypotheses. -/
lemma embedVec_ne_zero {n : Nat} (s : Finset (Fin n))
    (w : {i // i ∈ s} → ZMod 2) (hw : w ≠ 0) :
    embedVec s w ≠ 0 := by
  intro h
  apply hw
  funext p
  have hp := congrFun h p.1
  simpa [embedVec, p.2] using hp

/-- General restricted-subcode extraction.  A nonzero vector in a restricted
Tanner-graph code embeds into the ambient code with the same weight.  This is
the reusable embedding step for all four TZ cases; the remaining task is to
produce the restricted nonzero vector from the support of a non-stabilizer. -/
lemma restricted_subcode_embedding {m n : Nat}
    (A : Matrix (Fin m) (Fin n) (ZMod 2)) (s : Finset (Fin n))
    (w : {i // i ∈ s} → ZMod 2) (hw : w ≠ 0)
    (hker : restrictCols A s *ᵥ w = 0) :
    embedVec s w ∈ classicalCode A ∧ embedVec s w ≠ 0 ∧
      classicalWeight (embedVec s w) ≤ classicalWeight w := by
  exact ⟨embedVec_mem_classicalCode A s w hker,
    embedVec_ne_zero s w hw, classicalWeight_embedVec_le s w⟩

/-- The `j`-th column of the `V₁ ⊗ V₂` block. -/
def columnU {n1 n2 : Nat} (u : Fin n1 × Fin n2 → ZMod 2) (j : Fin n2) :
    Fin n1 → ZMod 2 :=
  fun i => u (i, j)

/-- The `j`-th column of the `W₁ ⊗ W₂` block. -/
def columnV {m1 m2 : Nat} (v : Fin m1 × Fin m2 → ZMod 2) (j : Fin m2) :
    Fin m1 → ZMod 2 :=
  fun i => v (i, j)

/-- The `i`-th row of the `V₁ ⊗ V₂` block. -/
def rowU {n1 n2 : Nat} (u : Fin n1 × Fin n2 → ZMod 2) (i : Fin n1) :
    Fin n2 → ZMod 2 :=
  fun j => u (i, j)

/-- The `i`-th row of the `W₁ ⊗ W₂` block. -/
def rowV {m1 m2 : Nat} (v : Fin m1 × Fin m2 → ZMod 2) (i : Fin m1) :
    Fin m2 → ZMod 2 :=
  fun j => v (i, j)

/-- Nonzero row support of the `V₁ ⊗ V₂` block. -/
def rowSupportU {n1 n2 : Nat} (u : Fin n1 × Fin n2 → ZMod 2) :
    Finset (Fin n1) :=
  Finset.univ.filter fun i => rowU u i ≠ 0

/-- Nonzero column support of the `W₁ ⊗ W₂` block. -/
def colSupportV {m1 m2 : Nat} (v : Fin m1 × Fin m2 → ZMod 2) :
    Finset (Fin m2) :=
  Finset.univ.filter fun j => columnV v j ≠ 0

/-- Restrict a full support-block vector to the support rows/columns. -/
def supportRestrict {n1 n2 m1 m2 : Nat} (s : Finset (Fin n1))
    (t : Finset (Fin m2)) (x : hgpCols n1 n2 m1 m2 → ZMod 2) :
    ((({i // i ∈ s}) × Fin n2) ⊕ (Fin m1 × ({j // j ∈ t}))) → ZMod 2
  | Sum.inl (i, j) => x (Sum.inl (i.1, j))
  | Sum.inr (i, j) => x (Sum.inr (i, j.1))

/-- Source contract for `QecReproduction.embedSupportVec_supportRestrict_ofBlocks` with the stated hypotheses. -/
lemma embedSupportVec_supportRestrict_ofBlocks {n1 n2 m1 m2 : Nat}
    (u : Fin n1 × Fin n2 → ZMod 2) (v : Fin m1 × Fin m2 → ZMod 2) :
    embedSupportVec (rowSupportU u) (colSupportV v)
      (supportRestrict (rowSupportU u) (colSupportV v) (ofBlocks u v)) =
      ofBlocks u v := by
  classical
  ext c
  rcases c with ⟨i, j⟩ | ⟨i, j⟩
  · by_cases hi : i ∈ rowSupportU u
    · simp [embedSupportVec, supportRestrict, ofBlocks, hi]
    · have hrow : rowU u i = 0 := by
        by_contra h
        exact hi (by simpa [rowSupportU] using h)
      have hui : u (i, j) = 0 := by simpa [rowU] using congrFun hrow j
      simp [embedSupportVec, ofBlocks, hi, hui]
  · by_cases hj : j ∈ colSupportV v
    · simp [embedSupportVec, supportRestrict, ofBlocks, hj]
    · have hcol : columnV v j = 0 := by
        by_contra h
        exact hj (by simpa [colSupportV] using h)
      have hvj : v (i, j) = 0 := by simpa [columnV] using congrFun hcol i
      simp [embedSupportVec, ofBlocks, hj, hvj]

/-- Source contract for `QecReproduction.card_rowSupportU_le_weight` with the stated hypotheses. -/
lemma card_rowSupportU_le_weight {n1 n2 : Nat}
    (u : Fin n1 × Fin n2 → ZMod 2) :
    (rowSupportU u).card ≤ classicalWeight u := by
  classical
  let T : Finset (Fin n1 × Fin n2) :=
    Finset.univ.filter fun p => u p ≠ 0
  have hrow_ne : ∀ q : {i // i ∈ rowSupportU u}, rowU u q.1 ≠ 0 := by
    intro q
    have hq : q.1 ∈ rowSupportU u := q.2
    simpa only [rowSupportU, Finset.mem_filter, Finset.mem_univ, true_and] using hq
  have row_witness : ∀ q : {i // i ∈ rowSupportU u}, ∃ j, u (q.1, j) ≠ 0 := by
    intro q
    by_contra h
    apply hrow_ne q
    funext j
    by_contra hj
    exact h ⟨j, hj⟩
  let f : {i // i ∈ rowSupportU u} → Fin n1 × Fin n2 := fun q =>
    (q.1, Classical.choose (row_witness q))
  have hsub : Finset.univ.image f ⊆ T := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨q, _, rfl⟩
    simpa [T, f] using Classical.choose_spec (row_witness q)
  have hcard := Finset.card_le_card hsub
  have himg : (Finset.image f (rowSupportU u).attach).card = (rowSupportU u).card := by
    calc
      (Finset.image f (rowSupportU u).attach).card = (rowSupportU u).attach.card :=
        Finset.card_image_of_injective _ (fun p q h => Subtype.ext (congrArg Prod.fst h))
      _ = (rowSupportU u).card := Finset.card_attach
  simpa [T, classicalWeight, himg] using hcard

/-- Source contract for `QecReproduction.card_colSupportV_le_weight` with the stated hypotheses. -/
lemma card_colSupportV_le_weight {m1 m2 : Nat}
    (v : Fin m1 × Fin m2 → ZMod 2) :
    (colSupportV v).card ≤ classicalWeight v := by
  classical
  let T : Finset (Fin m1 × Fin m2) :=
    Finset.univ.filter fun p => v p ≠ 0
  have hcol_ne : ∀ q : {j // j ∈ colSupportV v}, columnV v q.1 ≠ 0 := by
    intro q
    have hq : q.1 ∈ colSupportV v := q.2
    simpa only [colSupportV, Finset.mem_filter, Finset.mem_univ, true_and] using hq
  have col_witness : ∀ q : {j // j ∈ colSupportV v}, ∃ i, v (i, q.1) ≠ 0 := by
    intro q
    by_contra h
    apply hcol_ne q
    funext i
    by_contra hi
    exact h ⟨i, hi⟩
  let f : {j // j ∈ colSupportV v} → Fin m1 × Fin m2 := fun q =>
    (Classical.choose (col_witness q), q.1)
  have hsub : Finset.univ.image f ⊆ T := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨q, _, rfl⟩
    simpa [T, f] using Classical.choose_spec (col_witness q)
  have hcard := Finset.card_le_card hsub
  have himg : (Finset.image f (colSupportV v).attach).card = (colSupportV v).card := by
    calc
      (Finset.image f (colSupportV v).attach).card = (colSupportV v).attach.card :=
        Finset.card_image_of_injective _ (fun p q h => Subtype.ext (congrArg Prod.snd h))
      _ = (colSupportV v).card := Finset.card_attach
  simpa [T, classicalWeight, himg] using hcard

/-- Source contract for `QecReproduction.classicalWeight_le_card` with the stated hypotheses. -/
lemma classicalWeight_le_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ZMod 2) : classicalWeight x ≤ Fintype.card ι := by
  simpa [classicalWeight] using Finset.card_filter_le (Finset.univ : Finset ι) (fun i => x i ≠ 0)

/-- A kernel vector on the `Fin`-reindexed restricted columns gives a kernel
vector on the support subtype. -/
lemma restrictColsFin_kernel_to_subtype {m n : Nat}
    (A : Matrix (Fin m) (Fin n) (ZMod 2)) (s : Finset (Fin n))
    (w : Fin s.card → ZMod 2)
    (h : restrictColsFin A s *ᵥ w = 0) :
    restrictCols A s *ᵥ (fun p : {i // i ∈ s} =>
      w (Finset.equivFin s p)) = 0 := by
  classical
  ext i
  have hh := congrFun h i
  rw [Matrix.mulVec, dotProduct] at hh
  rw [Matrix.mulVec, dotProduct]
  simp only [restrictCols]
  have hsum : (∑ p : {i // i ∈ s},
      A i p.1 * w (Finset.equivFin s p)) =
      ∑ q : Fin s.card,
        A i ((Finset.equivFin s).symm q).1 * w q := by
    exact Fintype.sum_equiv (Finset.equivFin s)
      (fun p : {i // i ∈ s} => A i p.1 * w (Finset.equivFin s p))
      (fun q : Fin s.card => A i ((Finset.equivFin s).symm q).1 * w q)
      (by intro p; simp)
  rw [hsum]
  simpa [restrictColsFin, restrictCols, Matrix.submatrix_apply] using hh

/-- Source contract for `QecReproduction.restrictCols_transpose_eq` with the stated hypotheses. -/
lemma restrictCols_transpose_eq {m n : Nat}
    (B : Matrix (Fin m) (Fin n) (ZMod 2)) (t : Finset (Fin m)) :
    restrictCols Bᵀ t = (restrictRows B t)ᵀ := by
  ext i j
  simp [restrictCols, restrictRows, Matrix.transpose_apply]

/-- Conditional general-support case B: a nonzero restricted `ker Bᵀ` word
gives the `d_Bᵀ` bound. -/
theorem hgp_pureZ_support_caseB_weight_ge_dBdual {m1 n1 m2 n2 : Nat}
    (B : Matrix (Fin m2) (Fin n2) (ZMod 2))
    (u : Fin n1 × Fin n2 → ZMod 2) (v : Fin m1 × Fin m2 → ZMod 2)
    (w : {j // j ∈ colSupportV v} → ZMod 2)
    (hw : w ≠ 0)
    (hker : (restrictRows B (colSupportV v))ᵀ *ᵥ w = 0) :
    classicalDualDistance B ≤ (classicalWeight (ofBlocks u v) : ℕ∞) := by
  let c := embedVec (colSupportV v) w
  have hker' : restrictCols Bᵀ (colSupportV v) *ᵥ w = 0 := by
    rw [restrictCols_transpose_eq]
    exact hker
  have hc : c ∈ classicalCode Bᵀ :=
    embedVec_mem_classicalCode Bᵀ (colSupportV v) w hker'
  have hc0 : c ≠ 0 := embedVec_ne_zero (colSupportV v) w hw
  have hcdual : c ∈ classicalDualCode B := by
    simpa [classicalDualCode, classicalCode] using hc
  have hcard : classicalWeight w ≤ (colSupportV v).card := by
    have h0 := Finset.card_filter_le
      (Finset.univ : Finset {j // j ∈ colSupportV v}) (fun p => w p ≠ 0)
    have huniv : (Finset.univ : Finset {j // j ∈ colSupportV v}).card =
        (colSupportV v).card := by
      simp [Finset.card_attach]
    rw [huniv] at h0
    simpa [classicalWeight] using h0
  have hcwt : classicalWeight c ≤ classicalWeight (ofBlocks u v) := by
    calc
      classicalWeight c = classicalWeight w := classicalWeight_embedVec_eq _ _
      _ ≤ (colSupportV v).card := hcard
      _ ≤ classicalWeight v := card_colSupportV_le_weight v
      _ ≤ classicalWeight (ofBlocks u v) := by
        rw [classicalWeight_ofBlocks]
        omega
  exact le_trans (classicalDualDistance_le_weight B hcdual hc0)
    (by exact_mod_cast hcwt)

/-- Projecting the `V₁ ⊗ V₂` block to one column cannot increase weight. -/
lemma classicalWeight_columnU_le {n1 n2 : Nat}
    (u : Fin n1 × Fin n2 → ZMod 2) (j : Fin n2) :
    classicalWeight (columnU u j) ≤ classicalWeight u := by
  let s : Finset (Fin n1) :=
    Finset.univ.filter fun i => u (i, j) ≠ 0
  have hsub : s.image (fun i : Fin n1 => (i, j)) ⊆
      Finset.univ.filter (fun p : Fin n1 × Fin n2 => u p ≠ 0) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
    have hi' : u (i, j) ≠ 0 := by simpa [s] using hi
    simpa using hi'
  have hcard := Finset.card_le_card hsub
  have himage : (s.image (fun i : Fin n1 => (i, j))).card = s.card := by
    exact Finset.card_image_of_injective s
      (fun i i' h => congrArg Prod.fst h)
  simpa [classicalWeight, columnU, s, himage] using hcard

/-- Projecting the `W₁ ⊗ W₂` block to one column cannot increase weight. -/
lemma classicalWeight_columnV_le {m1 m2 : Nat}
    (v : Fin m1 × Fin m2 → ZMod 2) (j : Fin m2) :
    classicalWeight (columnV v j) ≤ classicalWeight v := by
  let s : Finset (Fin m1) :=
    Finset.univ.filter fun i => v (i, j) ≠ 0
  have hsub : s.image (fun i : Fin m1 => (i, j)) ⊆
      Finset.univ.filter (fun p : Fin m1 × Fin m2 => v p ≠ 0) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
    have hi' : v (i, j) ≠ 0 := by simpa [s] using hi
    simpa using hi'
  have hcard := Finset.card_le_card hsub
  have himage : (s.image (fun i : Fin m1 => (i, j))).card = s.card := by
    exact Finset.card_image_of_injective s
      (fun i i' h => congrArg Prod.fst h)
  simpa [classicalWeight, columnV, s, himage] using hcard

/-- Source contract for `QecReproduction.classicalWeight_rowU_le` with the stated hypotheses. -/
lemma classicalWeight_rowU_le {n1 n2 : Nat}
    (u : Fin n1 × Fin n2 → ZMod 2) (i : Fin n1) :
    classicalWeight (rowU u i) ≤ classicalWeight u := by
  let s : Finset (Fin n2) :=
    Finset.univ.filter fun j => u (i, j) ≠ 0
  have hsub : s.image (fun j : Fin n2 => (i, j)) ⊆
      Finset.univ.filter (fun p : Fin n1 × Fin n2 => u p ≠ 0) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨j, hj, rfl⟩
    have hj' : u (i, j) ≠ 0 := by simpa [s] using hj
    simpa using hj'
  have hcard := Finset.card_le_card hsub
  have himage : (s.image (fun j : Fin n2 => (i, j))).card = s.card := by
    exact Finset.card_image_of_injective s
      (fun j j' h => congrArg Prod.snd h)
  simpa [classicalWeight, rowU, s, himage] using hcard

/-- Source contract for `QecReproduction.classicalWeight_rowV_le` with the stated hypotheses. -/
lemma classicalWeight_rowV_le {m1 m2 : Nat}
    (v : Fin m1 × Fin m2 → ZMod 2) (i : Fin m1) :
    classicalWeight (rowV v i) ≤ classicalWeight v := by
  let s : Finset (Fin m2) :=
    Finset.univ.filter fun j => v (i, j) ≠ 0
  have hsub : s.image (fun j : Fin m2 => (i, j)) ⊆
      Finset.univ.filter (fun p : Fin m1 × Fin m2 => v p ≠ 0) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨j, hj, rfl⟩
    have hj' : v (i, j) ≠ 0 := by simpa [s] using hj
    simpa using hj'
  have hcard := Finset.card_le_card hsub
  have himage : (s.image (fun j : Fin m2 => (i, j))).card = s.card := by
    exact Finset.card_image_of_injective s
      (fun j j' h => congrArg Prod.snd h)
  simpa [classicalWeight, rowV, s, himage] using hcard

/-- Extraction in the simplest `Hx` case: if the `W₁⊗W₂` block is zero, a
nonzero column of the `V₁⊗V₂` block is a nonzero codeword of `ker A`.  Its
weight is at most the total weight of the physical vector. -/
lemma hgpHx_ofBlocks_v_zero_extracts_codeword {m1 n1 m2 n2 : Nat}
    (A : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (B : Matrix (Fin m2) (Fin n2) (ZMod 2))
    {u : Fin n1 × Fin n2 → ZMod 2} {v : Fin m1 × Fin m2 → ZMod 2}
    (hx : hgpHx A B *ᵥ ofBlocks u v = 0) (hv : v = 0) (hu : u ≠ 0) :
    ∃ j : Fin n2,
      columnU u j ∈ classicalCode A ∧ columnU u j ≠ 0 ∧
        classicalWeight (columnU u j) ≤ classicalWeight (ofBlocks u v) := by
  have hcol : ∀ j : Fin n2, A *ᵥ columnU u j = 0 := by
    intro j
    funext i
    have h := congrFun hx (Sum.inl (i, j))
    rw [hgpHx_mulVec_apply] at h
    simpa [Matrix.mulVec, dotProduct, columnU, ofBlocks, hv] using h
  have hex : ∃ j : Fin n2, columnU u j ≠ 0 := by
    by_contra h
    push Not at h
    apply hu
    funext p
    rcases p with ⟨i, j⟩
    simpa [columnU] using congrFun (h j) i
  rcases hex with ⟨j, hj⟩
  refine ⟨j, hcol j, hj, ?_⟩
  calc
    classicalWeight (columnU u j) ≤ classicalWeight u :=
      classicalWeight_columnU_le u j
    _ ≤ classicalWeight (ofBlocks u v) := by
      rw [classicalWeight_ofBlocks, hv]
      simp

/-- Extraction in the symmetric `Hz` case: if the `V₁⊗V₂` block is zero, a
nonzero column of the `W₁⊗W₂` block is a nonzero codeword of `ker Aᵀ`.  This
is the transpose-code case of the TZ four-case table. -/
lemma hgpHz_ofBlocks_u_zero_extracts_codeword {m1 n1 m2 n2 : Nat}
    (A : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (B : Matrix (Fin m2) (Fin n2) (ZMod 2))
    {u : Fin n1 × Fin n2 → ZMod 2} {v : Fin m1 × Fin m2 → ZMod 2}
    (hx : hgpHz A B *ᵥ ofBlocks u v = 0) (hu : u = 0) (hv : v ≠ 0) :
    ∃ j : Fin m2,
      columnV v j ∈ classicalCode Aᵀ ∧ columnV v j ≠ 0 ∧
        classicalWeight (columnV v j) ≤ classicalWeight (ofBlocks u v) := by
  have hcol : ∀ j : Fin m2, Aᵀ *ᵥ columnV v j = 0 := by
    intro j
    funext i
    have h := congrFun hx (Sum.inl (i, j))
    rw [hgpHz_mulVec_apply] at h
    simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, columnV, ofBlocks, hu] using h
  have hex : ∃ j : Fin m2, columnV v j ≠ 0 := by
    by_contra h
    push Not at h
    apply hv
    funext p
    rcases p with ⟨i, j⟩
    simpa [columnV] using congrFun (h j) i
  rcases hex with ⟨j, hj⟩
  refine ⟨j, hcol j, hj, ?_⟩
  calc
    classicalWeight (columnV v j) ≤ classicalWeight v :=
      classicalWeight_columnV_le v j
    _ ≤ classicalWeight (ofBlocks u v) := by
      rw [classicalWeight_ofBlocks, hu]
      simp

/-- Extraction on the other `Hx` zero-block case: if the `V₁⊗V₂` block is
zero, a nonzero row of the `W₁⊗W₂` block is a codeword of `ker Bᵀ`. -/
lemma hgpHx_ofBlocks_u_zero_extracts_codeword {m1 n1 m2 n2 : Nat}
    (A : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (B : Matrix (Fin m2) (Fin n2) (ZMod 2))
    {u : Fin n1 × Fin n2 → ZMod 2} {v : Fin m1 × Fin m2 → ZMod 2}
    (hx : hgpHx A B *ᵥ ofBlocks u v = 0) (hu : u = 0) (hv : v ≠ 0) :
    ∃ i : Fin m1,
      rowV v i ∈ classicalCode Bᵀ ∧ rowV v i ≠ 0 ∧
        classicalWeight (rowV v i) ≤ classicalWeight (ofBlocks u v) := by
  have hrow : ∀ i : Fin m1, Bᵀ *ᵥ rowV v i = 0 := by
    intro i
    funext j
    have h := congrFun hx (Sum.inl (i, j))
    rw [hgpHx_mulVec_apply] at h
    simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, rowV, ofBlocks, hu] using h
  have hex : ∃ i : Fin m1, rowV v i ≠ 0 := by
    by_contra h
    push Not at h
    apply hv
    funext p
    rcases p with ⟨i, j⟩
    simpa [rowV] using congrFun (h i) j
  rcases hex with ⟨i, hi⟩
  refine ⟨i, hrow i, hi, ?_⟩
  calc
    classicalWeight (rowV v i) ≤ classicalWeight v :=
      classicalWeight_rowV_le v i
    _ ≤ classicalWeight (ofBlocks u v) := by
      rw [classicalWeight_ofBlocks, hu]
      simp

/-- Extraction on the other `Hz` zero-block case: if the `W₁⊗W₂` block is
zero, a nonzero row of the `V₁⊗V₂` block is a codeword of `ker B`. -/
lemma hgpHz_ofBlocks_v_zero_extracts_codeword {m1 n1 m2 n2 : Nat}
    (A : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (B : Matrix (Fin m2) (Fin n2) (ZMod 2))
    {u : Fin n1 × Fin n2 → ZMod 2} {v : Fin m1 × Fin m2 → ZMod 2}
    (hx : hgpHz A B *ᵥ ofBlocks u v = 0) (hv : v = 0) (hu : u ≠ 0) :
    ∃ i : Fin n1,
      rowU u i ∈ classicalCode B ∧ rowU u i ≠ 0 ∧
        classicalWeight (rowU u i) ≤ classicalWeight (ofBlocks u v) := by
  have hrow : ∀ i : Fin n1, B *ᵥ rowU u i = 0 := by
    intro i
    funext j
    have h := congrFun hx (Sum.inl (i, j))
    rw [hgpHz_mulVec_apply] at h
    simpa [Matrix.mulVec, dotProduct, rowU, ofBlocks, hv] using h
  have hex : ∃ i : Fin n1, rowU u i ≠ 0 := by
    by_contra h
    push Not at h
    apply hu
    funext p
    rcases p with ⟨i, j⟩
    simpa [rowU] using congrFun (h i) j
  rcases hex with ⟨i, hi⟩
  refine ⟨i, hrow i, hi, ?_⟩
  calc
    classicalWeight (rowU u i) ≤ classicalWeight u :=
      classicalWeight_rowU_le u i
    _ ≤ classicalWeight (ofBlocks u v) := by
      rw [classicalWeight_ofBlocks, hv]
      simp

/-- Pure-Z zero-block case: `V=0` extracts a nonzero `ker A` word, so the
A-distance bounds the physical weight. -/
theorem hgp_pureZ_v_zero_weight_ge_dA {m1 n1 m2 n2 : Nat}
    (A : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (B : Matrix (Fin m2) (Fin n2) (ZMod 2))
    {u : Fin n1 × Fin n2 → ZMod 2} {v : Fin m1 × Fin m2 → ZMod 2}
    (hx : hgpHx A B *ᵥ ofBlocks u v = 0) (hv : v = 0) (hu : u ≠ 0) :
    classicalDistance A ≤ (classicalWeight (ofBlocks u v) : ℕ∞) := by
  obtain ⟨j, hc, hc0, hw⟩ :=
    hgpHx_ofBlocks_v_zero_extracts_codeword A B hx hv hu
  exact le_trans (classicalDistance_le_weight A hc hc0)
    (by exact_mod_cast hw)

/-- Pure-Z zero-block case: `U=0` extracts a nonzero `ker Bᵀ` word, so the
transpose B-distance bounds the physical weight. -/
theorem hgp_pureZ_u_zero_weight_ge_dBdual {m1 n1 m2 n2 : Nat}
    (A : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (B : Matrix (Fin m2) (Fin n2) (ZMod 2))
    {u : Fin n1 × Fin n2 → ZMod 2} {v : Fin m1 × Fin m2 → ZMod 2}
    (hx : hgpHx A B *ᵥ ofBlocks u v = 0) (hu : u = 0) (hv : v ≠ 0) :
    classicalDualDistance B ≤ (classicalWeight (ofBlocks u v) : ℕ∞) := by
  obtain ⟨i, hc, hc0, hw⟩ :=
    hgpHx_ofBlocks_u_zero_extracts_codeword A B hx hu hv
  have hc' : rowV v i ∈ classicalDualCode B := by
    simpa [classicalDualCode, classicalCode] using hc
  exact le_trans (classicalDualDistance_le_weight B hc' hc0)
    (by exact_mod_cast hw)

/-- Pure-X zero-block case: `U=0` extracts a nonzero `ker Aᵀ` word. -/
theorem hgp_pureX_u_zero_weight_ge_dAdual {m1 n1 m2 n2 : Nat}
    (A : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (B : Matrix (Fin m2) (Fin n2) (ZMod 2))
    {u : Fin n1 × Fin n2 → ZMod 2} {v : Fin m1 × Fin m2 → ZMod 2}
    (hz : hgpHz A B *ᵥ ofBlocks u v = 0) (hu : u = 0) (hv : v ≠ 0) :
    classicalDualDistance A ≤ (classicalWeight (ofBlocks u v) : ℕ∞) := by
  obtain ⟨j, hc, hc0, hw⟩ :=
    hgpHz_ofBlocks_u_zero_extracts_codeword A B hz hu hv
  have hc' : columnV v j ∈ classicalDualCode A := by
    simpa [classicalDualCode, classicalCode] using hc
  exact le_trans (classicalDualDistance_le_weight A hc' hc0)
    (by exact_mod_cast hw)

/-- Pure-X zero-block case: `V=0` extracts a nonzero `ker B` word. -/
theorem hgp_pureX_v_zero_weight_ge_dB {m1 n1 m2 n2 : Nat}
    (A : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (B : Matrix (Fin m2) (Fin n2) (ZMod 2))
    {u : Fin n1 × Fin n2 → ZMod 2} {v : Fin m1 × Fin m2 → ZMod 2}
    (hz : hgpHz A B *ᵥ ofBlocks u v = 0) (hv : v = 0) (hu : u ≠ 0) :
    classicalDistance B ≤ (classicalWeight (ofBlocks u v) : ℕ∞) := by
  obtain ⟨i, hc, hc0, hw⟩ :=
    hgpHz_ofBlocks_v_zero_extracts_codeword A B hz hv hu
  exact le_trans (classicalDistance_le_weight B hc hc0)
    (by exact_mod_cast hw)

/-! ## Remaining TZ dimension step (not proved here)

For `x = (U,V) ∈ ker (hgpHx A B)`, let

* `V1' = {i | ∃ j, U(i,j) ≠ 0}` and `C2' = {j | ∃ i, V(i,j) ≠ 0}`;
* `C_A' = ker (A[:,V1'])` and `C_B'ᵀ = ker (B[C2',:])ᵀ`.

The TZ support-subgraph step says

`dim C_A' = 0 ∧ dim C_B'ᵀ = 0 → x ∈ rowspace (hgpHz A B)`.

The dual statement for `ker (hgpHz A B)` uses the column support of `U`, the
row support of `V`, and the restricted codes `ker B[:,V2']` and
`ker (A[C1',:])ᵀ`; their simultaneous vanishing implies membership in
`rowspace (hgpHx A B)`.  The restricted-nullity identity checked in Python is

`nullity(Hx') = rank(Hz') + (p-rA)(n2-rB) + (m1-rA)(q-rB)`,

where `p = |V1'|`, `q = |C2'|`, `rA = rank A[:,V1']`, and
`rB = rank B[C2',:]`.  The finite instances are checked by
`tools/check_tz_cases.py` (`DIMENSION_LEMMA_OK` and `DIMENSION_FORMULA_OK`),
but the Lean dimension argument is still open; no theorem or axiom is
introduced for it here.
-/

/-- Source contract for `QecReproduction.range_hconcat_mulVecLin` with the stated hypotheses. -/
lemma range_hconcat_mulVecLin {K : Type*} [Field K] {a c d : Type*}
    [_fintypea : Fintype a] [Fintype c] [Fintype d] (M : Matrix a c K) (N : Matrix a d K) :
    LinearMap.range (hconcat M N).mulVecLin =
      (LinearMap.range M.mulVecLin) ⊔ (LinearMap.range N.mulVecLin) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    rw [mulVecLin_apply, hconcat_mulVec]
    exact add_mem (Submodule.mem_sup_left ⟨x ∘ Sum.inl, rfl⟩)
      (Submodule.mem_sup_right ⟨x ∘ Sum.inr, rfl⟩)
  · apply sup_le
    · rintro _ ⟨x, rfl⟩
      refine ⟨Sum.elim x (0 : d → K), ?_⟩
      simp [hconcat_mulVec]
    · rintro _ ⟨x, rfl⟩
      refine ⟨Sum.elim (0 : c → K) x, ?_⟩
      simp [hconcat_mulVec]

/-- Source contract for `QecReproduction.rank_hconcat` with the stated hypotheses. -/
theorem rank_hconcat {K : Type*} [Field K] {a c d : Type*}
    [Fintype a] [Fintype c] [Fintype d] (M : Matrix a c K) (N : Matrix a d K) :
    (hconcat M N).rank =
      Module.finrank K ↥((LinearMap.range M.mulVecLin) ⊔
        (LinearMap.range N.mulVecLin)) := by
  rw [Matrix.rank, range_hconcat_mulVecLin]

/-- Source contract for `QecReproduction.fromBlocks_zero_bottom_reindex` with the stated hypotheses. -/
lemma fromBlocks_zero_bottom_reindex {K : Type*} [Field K] {a c d : Type*}
    (M : Matrix a c K) (N : Matrix a d K) :
    (Matrix.fromBlocks M N (0 : Matrix (Fin 0) c K) (0 : Matrix (Fin 0) d K)).reindex
        (Equiv.sumEmpty a (Fin 0)) (Equiv.refl (c ⊕ d)) = hconcat M N := by
  ext i j
  cases j <;> simp [hconcat, Matrix.reindex_apply, Matrix.fromBlocks, Equiv.sumEmpty]

/-- Rank of the horizontal concatenation `[M N]`, with the empty bottom block
used by the HGP row type.  This is the block-row formula in a form that leaves
the range intersection explicit. -/
theorem rank_fromBlocks_zero_bottom {K : Type*} [Field K] {a c d : Type*}
    [Fintype a] [Fintype c] [Fintype d] (M : Matrix a c K) (N : Matrix a d K) :
    (Matrix.fromBlocks M N (0 : Matrix (Fin 0) c K)
      (0 : Matrix (Fin 0) d K)).rank =
      Module.finrank K ↥((LinearMap.range M.mulVecLin) ⊔
        (LinearMap.range N.mulVecLin)) := by
  rw [← Matrix.rank_reindex (Equiv.sumEmpty a (Fin 0)) (Equiv.refl (c ⊕ d))
    (Matrix.fromBlocks M N (0 : Matrix (Fin 0) c K) (0 : Matrix (Fin 0) d K)),
    fromBlocks_zero_bottom_reindex, rank_hconcat]

/-- Block-row rank formula in the form used below:
`rank [M N] = rank M + rank N - dim (range M ⊓ range N)`.
The last term is exactly the range intersection; it is used below to reduce the
HGP rank formula to the tensor-subspace intersection theorem. -/
theorem rank_fromBlocks_zero_bottom_eq {K : Type*} [Field K] {a c d : Type*}
    [Fintype a] [Fintype c] [Fintype d] (M : Matrix a c K) (N : Matrix a d K) :
    (Matrix.fromBlocks M N (0 : Matrix (Fin 0) c K)
      (0 : Matrix (Fin 0) d K)).rank =
      M.rank + N.rank -
        Module.finrank K ↥((LinearMap.range M.mulVecLin) ⊓
          (LinearMap.range N.mulVecLin)) := by
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range M.mulVecLin) (LinearMap.range N.mulVecLin)
  rw [rank_fromBlocks_zero_bottom]
  rw [Matrix.rank, Matrix.rank]
  omega

/-- The standard tensor basis identifies a product-index function space with
the tensor product of the two factor function spaces. -/
noncomputable def tensorEquivFun {K : Type*} [Field K] {a b : Type*}
    [Fintype a] [Fintype b] [_decidableEqa : DecidableEq a] [_decidableEqb : DecidableEq b] :
    ((a × b) → K) ≃ₗ[K] ((a → K) ⊗[K] (b → K)) :=
  (Basis.tensorProduct (Pi.basisFun K a) (Pi.basisFun K b)).equivFun.symm

/-- Source contract for `QecReproduction.tensorEquivFun_apply` with the stated hypotheses. -/
lemma tensorEquivFun_apply {K : Type*} [Field K] {a b : Type*}
    [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (f : (a × b) → K) :
    tensorEquivFun f = ∑ p : a × b,
      f p • ((Pi.single p.1 1 : a → K) ⊗ₜ[K] (Pi.single p.2 1 : b → K)) := by
  classical
  simp [tensorEquivFun, Basis.equivFun_symm_apply, Basis.tensorProduct_apply']

/-- Source contract for `QecReproduction.tensorEquivFun_col_kronecker_one` with the stated hypotheses. -/
lemma tensorEquivFun_col_kronecker_one {K : Type*} [Field K] {m n p : Type*}
    [Fintype m] [_fintypen : Fintype n] [Fintype p] [DecidableEq m] [DecidableEq p]
    (A : Matrix m n K) (j : n) (k : p) :
    tensorEquivFun (Matrix.col (A ⊗ₖ (1 : Matrix p p K)) (j, k)) =
      (Matrix.col A j) ⊗ₜ[K] (Pi.single k 1 : p → K) := by
  classical
  rw [tensorEquivFun_apply]
  simp [Matrix.col, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type]
  change (∑ x : m, (A x j • (Pi.single x 1 : m → K)) ⊗ₜ[K]
      (Pi.single k 1 : p → K)) = _
  rw [← TensorProduct.sum_tmul (s := Finset.univ)
    (m := fun x => A x j • (Pi.single x 1 : m → K))
    (n := (Pi.single k 1 : p → K))]
  congr 1
  ext i
  simp [Pi.single_apply]

/-- Source contract for `QecReproduction.tensorEquivFun_col_one_kronecker` with the stated hypotheses. -/
lemma tensorEquivFun_col_one_kronecker {K : Type*} [Field K] {m p q : Type*}
    [Fintype m] [Fintype p] [_fintypeq : Fintype q] [DecidableEq m] [DecidableEq p]
    (C : Matrix p q K) (i : m) (k : q) :
    tensorEquivFun (Matrix.col ((1 : Matrix m m K) ⊗ₖ C) (i, k)) =
      (Pi.single i 1 : m → K) ⊗ₜ[K] (Matrix.col C k) := by
  classical
  rw [tensorEquivFun_apply]
  simp [Matrix.col, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type]
  simp_rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul]
  change (∑ x : p, (Pi.single i 1 : m → K) ⊗ₜ[K]
      (C x k • (Pi.single x 1 : p → K))) = _
  rw [← TensorProduct.tmul_sum]
  congr 1
  ext y
  simp [Pi.single_apply]

/-- Source contract for `QecReproduction.tensorEquivFun_range_kronecker_one` with the stated hypotheses. -/
lemma tensorEquivFun_range_kronecker_one {K : Type*} [Field K] {m n p : Type*}
    [Fintype m] [Fintype n] [Fintype p] [DecidableEq m] [DecidableEq p]
    (A : Matrix m n K) :
    Submodule.map (tensorEquivFun (K := K) (a := m) (b := p)).toLinearMap
        (LinearMap.range ((A ⊗ₖ (1 : Matrix p p K))).mulVecLin) =
      Submodule.map₂ (TensorProduct.mk K (m → K) (p → K))
        (LinearMap.range A.mulVecLin) ⊤ := by
  classical
  rw [Matrix.range_mulVecLin, Submodule.map_span]
  have himage : (tensorEquivFun (K := K) (a := m) (b := p)).toLinearMap ''
      Set.range (Matrix.col (A ⊗ₖ (1 : Matrix p p K))) =
      Set.range (fun q : n × p => (Matrix.col A q.1) ⊗ₜ[K]
        (Pi.single q.2 1 : p → K)) := by
    ext t
    constructor
    · rintro ⟨x, ⟨q, rfl⟩, rfl⟩
      exact ⟨q, (tensorEquivFun_col_kronecker_one A q.1 q.2).symm⟩
    · rintro ⟨q, rfl⟩
      exact ⟨Matrix.col (A ⊗ₖ (1 : Matrix p p K)) q,
        ⟨q, rfl⟩, tensorEquivFun_col_kronecker_one A q.1 q.2⟩
  rw [himage]
  have hspan : Submodule.span K (Set.range fun k : p => (Pi.single k 1 : p → K)) = ⊤ := by
    convert (Pi.basisFun K p).span_eq using 2
    ext x
    simp [Pi.basisFun_apply]
  rw [show A.mulVecLin.range = Submodule.span K (Set.range A.col) from
    Matrix.range_mulVecLin A, ← hspan, Submodule.map₂_span_span]
  congr 1
  ext t
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨A.col q.1, ⟨q.1, rfl⟩, Pi.single q.2 1, ⟨q.2, rfl⟩, rfl⟩
  · rintro ⟨a, ⟨j, hj⟩, b, ⟨k, hk⟩, h⟩
    refine ⟨(j, k), ?_⟩
    rw [← h, ← hj, ← hk]
    rfl

/-- Source contract for `QecReproduction.tensorEquivFun_range_one_kronecker` with the stated hypotheses. -/
lemma tensorEquivFun_range_one_kronecker {K : Type*} [Field K] {m p q : Type*}
    [Fintype m] [Fintype p] [Fintype q] [DecidableEq m] [DecidableEq p]
    (C : Matrix p q K) :
    Submodule.map (tensorEquivFun (K := K) (a := m) (b := p)).toLinearMap
        (LinearMap.range (((1 : Matrix m m K) ⊗ₖ C).mulVecLin)) =
      Submodule.map₂ (TensorProduct.mk K (m → K) (p → K)) ⊤
        (LinearMap.range C.mulVecLin) := by
  classical
  rw [Matrix.range_mulVecLin, Submodule.map_span]
  have himage : (tensorEquivFun (K := K) (a := m) (b := p)).toLinearMap ''
      Set.range (Matrix.col ((1 : Matrix m m K) ⊗ₖ C)) =
      Set.range (fun q : m × q => (Pi.single q.1 1 : m → K) ⊗ₜ[K]
        (Matrix.col C q.2)) := by
    ext t
    constructor
    · rintro ⟨x, ⟨q, rfl⟩, rfl⟩
      exact ⟨q, (tensorEquivFun_col_one_kronecker C q.1 q.2).symm⟩
    · rintro ⟨q, rfl⟩
      exact ⟨Matrix.col ((1 : Matrix m m K) ⊗ₖ C) q,
        ⟨q, rfl⟩, tensorEquivFun_col_one_kronecker C q.1 q.2⟩
  rw [himage]
  have hspan : Submodule.span K (Set.range fun i : m => (Pi.single i 1 : m → K)) = ⊤ := by
    convert (Pi.basisFun K m).span_eq using 2
    ext x
    simp [Pi.basisFun_apply]
  rw [show C.mulVecLin.range = Submodule.span K (Set.range C.col) from
    Matrix.range_mulVecLin C, ← hspan, Submodule.map₂_span_span]
  congr 1
  ext t
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨Pi.single q.1 1, ⟨q.1, rfl⟩, C.col q.2, ⟨q.2, rfl⟩, rfl⟩
  · rintro ⟨a, ⟨i, hi⟩, b, ⟨k, hk⟩, h⟩
    refine ⟨(i, k), ?_⟩
    rw [← h, ← hi, ← hk]
    rfl

/-- Intersection of the two tensor-subspace images:
`(p ⊗ ⊤) ⊓ (⊤ ⊗ q) = p ⊗ q` over a field. -/
lemma map₂_mk_inf_top_eq {K P Q : Type*} [Field K]
    [AddCommGroup P] [Module K P] [AddCommGroup Q] [Module K Q]
    (p : Submodule K P) (q : Submodule K Q) :
    Submodule.map₂ (TensorProduct.mk K P Q) p ⊤ ⊓
      Submodule.map₂ (TensorProduct.mk K P Q) ⊤ q =
      Submodule.map₂ (TensorProduct.mk K P Q) p q := by
  classical
  obtain ⟨p', hp'⟩ := Submodule.exists_isCompl p
  obtain ⟨q', hq'⟩ := Submodule.exists_isCompl q
  let πp : P →ₗ[K] P := p.projection p' hp'
  let πp' : P →ₗ[K] P := p'.projection p hp'.symm
  let πq : Q →ₗ[K] Q := q.projection q' hq'
  let πq' : Q →ₗ[K] Q := q'.projection q hq'.symm
  have hsumP : πp + πp' = LinearMap.id := by
    simpa [πp, πp'] using Submodule.projection_add_projection_eq_id hp'
  have hsumQ : πq + πq' = LinearMap.id := by
    simpa [πq, πq'] using Submodule.projection_add_projection_eq_id hq'
  have hkillp (x : P ⊗[K] Q)
      (hx : x ∈ Submodule.map₂ (TensorProduct.mk K P Q) p ⊤) :
      TensorProduct.map πp' (LinearMap.id : Q →ₗ[K] Q) x = 0 := by
    have hle : Submodule.map₂ (TensorProduct.mk K P Q) p ⊤ ≤
        LinearMap.ker (TensorProduct.map πp' (LinearMap.id : Q →ₗ[K] Q)) := by
      rw [Submodule.map₂_le]
      intro a ha b hb
      have hpa : πp' a = 0 := by
        simpa [πp'] using
          (Submodule.projection_apply_right (p := p') (q := p) hp'.symm ⟨a, ha⟩)
      simp [TensorProduct.map_tmul, hpa]
    exact hle hx
  have hkillq (x : P ⊗[K] Q)
      (hx : x ∈ Submodule.map₂ (TensorProduct.mk K P Q) ⊤ q) :
      TensorProduct.map (LinearMap.id : P →ₗ[K] P) πq' x = 0 := by
    have hle : Submodule.map₂ (TensorProduct.mk K P Q) ⊤ q ≤
        LinearMap.ker (TensorProduct.map (LinearMap.id : P →ₗ[K] P) πq') := by
      rw [Submodule.map₂_le]
      intro a ha b hb
      have hqb : πq' b = 0 := by
        simpa [πq'] using
          (Submodule.projection_apply_right (p := q') (q := q) hq'.symm ⟨b, hb⟩)
      simp [TensorProduct.map_tmul, hqb]
    exact hle hx
  apply le_antisymm
  · intro x hx
    rcases hx with ⟨hxp, hxq⟩
    have hxp0 := hkillp x hxp
    have hxq0 := hkillq x hxq
    have hxdecomp : x = TensorProduct.map πp πq x := by
      calc
        x = TensorProduct.map (LinearMap.id : P →ₗ[K] P)
            (LinearMap.id : Q →ₗ[K] Q) x := by simp
        _ = TensorProduct.map (πp + πp') (πq + πq') x := by rw [hsumP, hsumQ]
        _ = TensorProduct.map πp πq x + TensorProduct.map πp πq' x +
            TensorProduct.map πp' πq x + TensorProduct.map πp' πq' x := by
          simp [TensorProduct.map_add_left, TensorProduct.map_add_right, add_assoc]
          abel
        _ = TensorProduct.map πp πq x := by
          have hp1 : TensorProduct.map πp' πq x = 0 := by
            simpa [TensorProduct.map_map] using
              congrArg (TensorProduct.map (LinearMap.id : P →ₗ[K] P) πq) hxp0
          have hp2 : TensorProduct.map πp' πq' x = 0 := by
            simpa [TensorProduct.map_map] using
              congrArg (TensorProduct.map (LinearMap.id : P →ₗ[K] P) πq') hxp0
          have hq1 : TensorProduct.map πp πq' x = 0 := by
            simpa [TensorProduct.map_map] using
              congrArg (TensorProduct.map πp (LinearMap.id : Q →ₗ[K] Q)) hxq0
          rw [hq1, hp1, hp2]
          simp
    rw [hxdecomp]
    have hrangeP : LinearMap.range πp = p := Submodule.range_projection hp'
    have hrangeQ : LinearMap.range πq = q := Submodule.range_projection hq'
    rw [← hrangeP, ← hrangeQ, ← TensorProduct.range_map]
    exact ⟨x, rfl⟩
  · apply le_inf
    · exact Submodule.map₂_le_map₂_right le_top
    · exact Submodule.map₂_le_map₂_left le_top

/-- Source contract for `QecReproduction.map₂_mk_top_inf_eq` with the stated hypotheses. -/
lemma map₂_mk_top_inf_eq {K P Q : Type*} [Field K]
    [AddCommGroup P] [Module K P] [AddCommGroup Q] [Module K Q]
    (p : Submodule K P) (q : Submodule K Q) :
    Submodule.map₂ (TensorProduct.mk K P Q) ⊤ q ⊓
      Submodule.map₂ (TensorProduct.mk K P Q) p ⊤ =
      Submodule.map₂ (TensorProduct.mk K P Q) p q := by
  rw [inf_comm, map₂_mk_inf_top_eq]

/-- Narrow Kronecker rank lemma for a right-invertible matrix:
`A ⊗ I` has full row rank `m*n`.  This is a proved special case of the
general Kronecker-rank theorem above. -/
theorem rank_kronecker_one_of_rightInverse {m n p : Nat}
    (A : Matrix (Fin m) (Fin n) (ZMod 2))
    (C : Matrix (Fin n) (Fin m) (ZMod 2))
    (hAC : A * C = 1) :
    (A ⊗ₖ (1 : Matrix (Fin p) (Fin p) (ZMod 2))).rank = m * p := by
  have hprod : (A ⊗ₖ (1 : Matrix (Fin p) (Fin p) (ZMod 2))) *
      (C ⊗ₖ (1 : Matrix (Fin p) (Fin p) (ZMod 2))) = 1 := by
    rw [← Matrix.mul_kronecker_mul]
    simp [hAC]
  have hprodrank : ((A ⊗ₖ (1 : Matrix (Fin p) (Fin p) (ZMod 2))) *
      (C ⊗ₖ (1 : Matrix (Fin p) (Fin p) (ZMod 2)))).rank = m * p := by
    rw [hprod]
    simp
  have hle : ((A ⊗ₖ (1 : Matrix (Fin p) (Fin p) (ZMod 2))) *
      (C ⊗ₖ (1 : Matrix (Fin p) (Fin p) (ZMod 2)))).rank ≤
      (A ⊗ₖ (1 : Matrix (Fin p) (Fin p) (ZMod 2))).rank :=
    Matrix.rank_mul_le_left _ _
  have hupper : (A ⊗ₖ (1 : Matrix (Fin p) (Fin p) (ZMod 2))).rank ≤ m * p := by
    simpa using Matrix.rank_le_card_height (A := A ⊗ₖ (1 : Matrix (Fin p) (Fin p) (ZMod 2)))
  exact le_antisymm hupper (by simpa [hprodrank] using hle)

/-- Symmetric narrow Kronecker rank lemma: `I ⊗ A` has full row rank
`p*m` when `A` has a right inverse. -/
theorem rank_one_kronecker_of_rightInverse {p m n : Nat}
    (A : Matrix (Fin m) (Fin n) (ZMod 2))
    (C : Matrix (Fin n) (Fin m) (ZMod 2))
    (hAC : A * C = 1) :
    ((1 : Matrix (Fin p) (Fin p) (ZMod 2)) ⊗ₖ A).rank = p * m := by
  have hprod : ((1 : Matrix (Fin p) (Fin p) (ZMod 2)) ⊗ₖ A) *
      ((1 : Matrix (Fin p) (Fin p) (ZMod 2)) ⊗ₖ C) = 1 := by
    rw [← Matrix.mul_kronecker_mul]
    simp [hAC]
  have hprodrank : (((1 : Matrix (Fin p) (Fin p) (ZMod 2)) ⊗ₖ A) *
      ((1 : Matrix (Fin p) (Fin p) (ZMod 2)) ⊗ₖ C)).rank = p * m := by
    rw [hprod]
    simp
  have hle : (((1 : Matrix (Fin p) (Fin p) (ZMod 2)) ⊗ₖ A) *
      ((1 : Matrix (Fin p) (Fin p) (ZMod 2)) ⊗ₖ C)).rank ≤
      ((1 : Matrix (Fin p) (Fin p) (ZMod 2)) ⊗ₖ A).rank :=
    Matrix.rank_mul_le_left _ _
  have hupper : ((1 : Matrix (Fin p) (Fin p) (ZMod 2)) ⊗ₖ A).rank ≤ p * m := by
    simpa using Matrix.rank_le_card_height (A := (1 : Matrix (Fin p) (Fin p) (ZMod 2)) ⊗ₖ A)
  exact le_antisymm hupper (by simpa [hprodrank] using hle)

/-- A sufficient full-row-rank condition for the HGP X-check matrix: if
`A` has a right inverse, then `Hx` has full row rank `m1*n2`.  This is a
proved special case; it does not prove the general rank formula. -/
theorem hgpHx_rank_of_rightInverse {m1 n1 m2 n2 : Nat}
    (A : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (B : Matrix (Fin m2) (Fin n2) (ZMod 2))
    (C : Matrix (Fin n1) (Fin m1) (ZMod 2))
    (hAC : A * C = 1) :
    (hgpHx A B).rank = m1 * n2 := by
  let R : Matrix (hgpCols n1 n2 m1 m2) (hgpXRows m1 n2) (ZMod 2) :=
    fromBlocks (C ⊗ₖ (1 : Matrix (Fin n2) (Fin n2) (ZMod 2))) 0 0 0
  have hright : hgpHx A B * R = 1 := by
    unfold hgpHx R
    rw [Matrix.fromBlocks_multiply]
    have hk : (A ⊗ₖ (1 : Matrix (Fin n2) (Fin n2) (ZMod 2))) *
        (C ⊗ₖ (1 : Matrix (Fin n2) (Fin n2) (ZMod 2))) = 1 := by
      rw [← Matrix.mul_kronecker_mul]
      simp [hAC]
    rw [hk]
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simp [fromBlocks, Matrix.one_apply]
    · simp [fromBlocks]
    · simp [fromBlocks]
    · exact Fin.elim0 i
  have hprod : (hgpHx A B * R).rank = m1 * n2 := by
    rw [hright]
    simp [hgpXRows]
  have hle : (hgpHx A B * R).rank ≤ (hgpHx A B).rank :=
    Matrix.rank_mul_le_left _ _
  have hupper : (hgpHx A B).rank ≤ m1 * n2 := by
    simpa [hgpXRows] using Matrix.rank_le_card_height (A := hgpHx A B)
  exact le_antisymm hupper (by simpa [hprod] using hle)

/-- Symmetric full-row-rank condition for the HGP Z-check matrix: if `B`
has a right inverse, then `Hz` has full row rank `n1*m2`. -/
theorem hgpHz_rank_of_rightInverse {m1 n1 m2 n2 : Nat}
    (A : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (B : Matrix (Fin m2) (Fin n2) (ZMod 2))
    (D : Matrix (Fin n2) (Fin m2) (ZMod 2))
    (hBD : B * D = 1) :
    (hgpHz A B).rank = n1 * m2 := by
  let R : Matrix (hgpCols n1 n2 m1 m2) (hgpZRows n1 m2) (ZMod 2) :=
    fromBlocks ((1 : Matrix (Fin n1) (Fin n1) (ZMod 2)) ⊗ₖ D) 0 0 0
  have hright : hgpHz A B * R = 1 := by
    unfold hgpHz R
    rw [Matrix.fromBlocks_multiply]
    have hk : ((1 : Matrix (Fin n1) (Fin n1) (ZMod 2)) ⊗ₖ B) *
        ((1 : Matrix (Fin n1) (Fin n1) (ZMod 2)) ⊗ₖ D) = 1 := by
      rw [← Matrix.mul_kronecker_mul]
      simp [hBD]
    rw [hk]
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simp [fromBlocks, Matrix.one_apply]
    · simp [fromBlocks]
    · simp [fromBlocks]
    · exact Fin.elim0 i
  have hprod : (hgpHz A B * R).rank = n1 * m2 := by
    rw [hright]
    simp [hgpZRows]
  have hle : (hgpHz A B * R).rank ≤ (hgpHz A B).rank :=
    Matrix.rank_mul_le_left _ _
  have hupper : (hgpHz A B).rank ≤ n1 * m2 := by
    simpa [hgpZRows] using Matrix.rank_le_card_height (A := hgpHz A B)
  exact le_antisymm hupper (by simpa [hprod] using hle)

/-! ## General rank/k formula

The general rank and k formulas are now proved below (`hgpRankFormula` and
`hgpKFormula`); numerical probing over all binary matrices with `m,n ≤ 2` and
500 random matrices with `m,n ≤ 4` remains an independent cross-check.  No
placeholder proof, axiom, or opaque assumption is used.
-/

/-- X checks of HGP(rep2,rep2): supports `{0,2,4}` and `{1,3,4}`. -/
def hgpRep2Hx : Matrix (Fin 2) (Fin 5) (ZMod 2) :=
  !![1, 0, 1, 0, 1;
     0, 1, 0, 1, 1]

/-- Z checks of HGP(rep2,rep2): supports `{0,1,4}` and `{2,3,4}`. -/
def hgpRep2Hz : Matrix (Fin 2) (Fin 5) (ZMod 2) :=
  !![1, 1, 0, 0, 1;
     0, 0, 1, 1, 1]

/-- Source contract for `QecReproduction.hgpRep2_compat` with the stated hypotheses. -/
theorem hgpRep2_compat : hgpRep2Hx * hgpRep2Hzᵀ = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- The finite CSS instance. -/
def hgpRep2 : CssData (Fin 5) (Fin 2) (Fin 2) where
  hX := hgpRep2Hx
  hZ := hgpRep2Hz
  hcompat := hgpRep2_compat

/-- The Python/GF(2) table says rank 4 and k=1; only the compatibility
statement is formalized here. -/
theorem hgpRep2_finite_parameters :
    Fintype.card (Fin 5) = 5 ∧ Fintype.card (Fin 2) = 2 := by
  decide

/-- General X-check rank formula.  The range-intersection equality for the two
Kronecker blocks is proved above via `tensorEquivFun_range_kronecker_one`,
`tensorEquivFun_range_one_kronecker`, and `map₂_mk_inf_top_eq`. -/
theorem hgpHx_rank_formula {m1 n1 m2 n2 : Nat}
    (A : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (B : Matrix (Fin m2) (Fin n2) (ZMod 2)) :
    (hgpHx A B).rank = A.rank * n2 + (m1 - A.rank) * B.rank := by
  classical
  let E : ((Fin m1 × Fin n2) → ZMod 2) ≃ₗ[ZMod 2]
      ((Fin m1 → ZMod 2) ⊗[ZMod 2] (Fin n2 → ZMod 2)) :=
    tensorEquivFun
  let M : Matrix (Fin m1 × Fin n2) (Fin n1 × Fin n2) (ZMod 2) :=
    A ⊗ₖ (1 : Matrix (Fin n2) (Fin n2) (ZMod 2))
  let N : Matrix (Fin m1 × Fin n2) (Fin m1 × Fin m2) (ZMod 2) :=
    (1 : Matrix (Fin m1) (Fin m1) (ZMod 2)) ⊗ₖ Bᵀ
  have hH : hgpHx A B = Matrix.fromBlocks M N
      (0 : Matrix (Fin 0) (Fin n1 × Fin n2) (ZMod 2))
      (0 : Matrix (Fin 0) (Fin m1 × Fin m2) (ZMod 2)) := by
    rfl
  have hM : M.rank = A.rank * n2 := by
    dsimp [M]
    simpa using rank_kronecker_of_field A
      (1 : Matrix (Fin n2) (Fin n2) (ZMod 2))
  have hN : N.rank = m1 * B.rank := by
    dsimp [N]
    have h := rank_kronecker_of_field
      (1 : Matrix (Fin m1) (Fin m1) (ZMod 2)) Bᵀ
    simpa [Matrix.rank_one, Matrix.rank_transpose, Nat.mul_comm] using h
  have hInter : Module.finrank (ZMod 2) ↥
      ((LinearMap.range M.mulVecLin) ⊓ (LinearMap.range N.mulVecLin)) =
      A.rank * B.rank := by
    have hmapinf : Submodule.map E.toLinearMap
        ((LinearMap.range M.mulVecLin) ⊓ (LinearMap.range N.mulVecLin)) =
        Submodule.map E.toLinearMap (LinearMap.range M.mulVecLin) ⊓
          Submodule.map E.toLinearMap (LinearMap.range N.mulVecLin) := by
      simpa using (Submodule.map_inf E.toLinearMap E.injective)
    have hEM : Submodule.map E.toLinearMap (LinearMap.range M.mulVecLin) =
        Submodule.map₂ (TensorProduct.mk (ZMod 2) (Fin m1 → ZMod 2)
          (Fin n2 → ZMod 2)) (LinearMap.range A.mulVecLin) ⊤ := by
      simpa [E, M] using tensorEquivFun_range_kronecker_one (K := ZMod 2) A
    have hEN : Submodule.map E.toLinearMap (LinearMap.range N.mulVecLin) =
        Submodule.map₂ (TensorProduct.mk (ZMod 2) (Fin m1 → ZMod 2)
          (Fin n2 → ZMod 2)) ⊤ (LinearMap.range Bᵀ.mulVecLin) := by
      simpa [E, N] using tensorEquivFun_range_one_kronecker (K := ZMod 2) (C := Bᵀ)
    rw [← LinearEquiv.finrank_map_eq E
      ((LinearMap.range M.mulVecLin) ⊓ (LinearMap.range N.mulVecLin))]
    rw [hmapinf, hEM, hEN]
    rw [map₂_mk_inf_top_eq]
    rw [finrank_map₂_mk_of_field]
    have hBT : Module.finrank (ZMod 2) ↥Bᵀ.mulVecLin.range = B.rank := by
      rw [← Matrix.rank, Matrix.rank_transpose]
    rw [hBT]
    change Module.finrank (ZMod 2) ↥A.mulVecLin.range * B.rank =
      A.rank * B.rank
    rfl
  rw [hH, rank_fromBlocks_zero_bottom_eq, hM, hN, hInter]
  have hle : A.rank ≤ m1 := Matrix.rank_le_height A
  rw [Nat.add_sub_assoc (Nat.mul_le_mul_right B.rank hle)]
  rw [← Nat.sub_mul]

/-- General Z-check rank formula, the Hz analogue of `hgpHx_rank_formula`. -/
theorem hgpHz_rank_formula {m1 n1 m2 n2 : Nat}
    (A : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (B : Matrix (Fin m2) (Fin n2) (ZMod 2)) :
    (hgpHz A B).rank = B.rank * n1 + (m2 - B.rank) * A.rank := by
  classical
  let E : ((Fin n1 × Fin m2) → ZMod 2) ≃ₗ[ZMod 2]
      ((Fin n1 → ZMod 2) ⊗[ZMod 2] (Fin m2 → ZMod 2)) :=
    tensorEquivFun
  let M : Matrix (Fin n1 × Fin m2) (Fin n1 × Fin n2) (ZMod 2) :=
    (1 : Matrix (Fin n1) (Fin n1) (ZMod 2)) ⊗ₖ B
  let N : Matrix (Fin n1 × Fin m2) (Fin m1 × Fin m2) (ZMod 2) :=
    Aᵀ ⊗ₖ (1 : Matrix (Fin m2) (Fin m2) (ZMod 2))
  have hH : hgpHz A B = Matrix.fromBlocks M N
      (0 : Matrix (Fin 0) (Fin n1 × Fin n2) (ZMod 2))
      (0 : Matrix (Fin 0) (Fin m1 × Fin m2) (ZMod 2)) := by
    rfl
  have hM : M.rank = n1 * B.rank := by
    dsimp [M]
    have h := rank_kronecker_of_field
      (1 : Matrix (Fin n1) (Fin n1) (ZMod 2)) B
    simpa [Matrix.rank_one] using h
  have hN : N.rank = m2 * A.rank := by
    dsimp [N]
    have h := rank_kronecker_of_field Aᵀ
      (1 : Matrix (Fin m2) (Fin m2) (ZMod 2))
    simpa [Matrix.rank_one, Matrix.rank_transpose, Nat.mul_comm] using h
  have hInter : Module.finrank (ZMod 2) ↥
      ((LinearMap.range M.mulVecLin) ⊓ (LinearMap.range N.mulVecLin)) =
      A.rank * B.rank := by
    have hmapinf : Submodule.map E.toLinearMap
        ((LinearMap.range M.mulVecLin) ⊓ (LinearMap.range N.mulVecLin)) =
        Submodule.map E.toLinearMap (LinearMap.range M.mulVecLin) ⊓
          Submodule.map E.toLinearMap (LinearMap.range N.mulVecLin) := by
      simpa using (Submodule.map_inf E.toLinearMap E.injective)
    have hEM : Submodule.map E.toLinearMap (LinearMap.range M.mulVecLin) =
        Submodule.map₂ (TensorProduct.mk (ZMod 2) (Fin n1 → ZMod 2)
          (Fin m2 → ZMod 2)) ⊤ (LinearMap.range B.mulVecLin) := by
      simpa [E, M] using tensorEquivFun_range_one_kronecker (K := ZMod 2) (C := B)
    have hEN : Submodule.map E.toLinearMap (LinearMap.range N.mulVecLin) =
        Submodule.map₂ (TensorProduct.mk (ZMod 2) (Fin n1 → ZMod 2)
          (Fin m2 → ZMod 2)) (LinearMap.range Aᵀ.mulVecLin) ⊤ := by
      simpa [E, N] using tensorEquivFun_range_kronecker_one (K := ZMod 2) Aᵀ
    rw [← LinearEquiv.finrank_map_eq E
      ((LinearMap.range M.mulVecLin) ⊓ (LinearMap.range N.mulVecLin))]
    rw [hmapinf, hEM, hEN]
    rw [map₂_mk_top_inf_eq]
    rw [finrank_map₂_mk_of_field]
    have hAT : Module.finrank (ZMod 2) ↥Aᵀ.mulVecLin.range = A.rank := by
      rw [← Matrix.rank, Matrix.rank_transpose]
    rw [hAT]
    change A.rank * B.rank = A.rank * B.rank
    rfl
  rw [hH, rank_fromBlocks_zero_bottom_eq, hM, hN, hInter]
  have hle : B.rank ≤ m2 := Matrix.rank_le_height B
  rw [Nat.mul_comm n1 B.rank, Nat.mul_comm A.rank B.rank]
  rw [Nat.add_sub_assoc (Nat.mul_le_mul_right A.rank hle)]
  rw [← Nat.sub_mul]

/-- The general HGP rank formula, now proved for arbitrary binary `A` and `B`. -/
theorem hgpRankFormula {m1 n1 m2 n2 : Nat}
    (A : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (B : Matrix (Fin m2) (Fin n2) (ZMod 2)) :
    (hgpHx A B).rank = A.rank * n2 + (m1 - A.rank) * B.rank ∧
      (hgpHz A B).rank = B.rank * n1 + (m2 - B.rank) * A.rank :=
  ⟨hgpHx_rank_formula A B, hgpHz_rank_formula A B⟩

/-- The HGP logical-qubit count follows from the two rank formulas and the
cardinality of the column index type. -/
theorem hgpKFormula {m1 n1 m2 n2 : Nat}
    (A : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (B : Matrix (Fin m2) (Fin n2) (ZMod 2)) :
    Fintype.card (hgpCols n1 n2 m1 m2) -
        (hgpHx A B).rank - (hgpHz A B).rank =
      (n1 - A.rank) * (n2 - B.rank) +
        (m1 - A.rank) * (m2 - B.rank) := by
  have hcard : Fintype.card (hgpCols n1 n2 m1 m2) = n1 * n2 + m1 * m2 := by
    simp [hgpCols]
  rw [hcard, hgpHx_rank_formula A B, hgpHz_rank_formula A B]
  set x := n1 - A.rank
  set y := n2 - B.rank
  set z := m1 - A.rank
  set w := m2 - B.rank
  have hx : x + A.rank = n1 := Nat.sub_add_cancel (Matrix.rank_le_width A)
  have hy : y + B.rank = n2 := Nat.sub_add_cancel (Matrix.rank_le_width B)
  have hz : z + A.rank = m1 := Nat.sub_add_cancel (Matrix.rank_le_height A)
  have hw : w + B.rank = m2 := Nat.sub_add_cancel (Matrix.rank_le_height B)
  have hpoly : n1 * n2 + m1 * m2 =
      x * y + z * w + (A.rank * n2 + z * B.rank) +
        (B.rank * n1 + w * A.rank) := by
    nlinarith
  rw [Nat.sub_sub]
  exact Nat.sub_eq_of_eq_add (by
    simpa [add_assoc, add_comm, add_left_comm] using hpoly)

/-- Nullity of a matrix as the dimension of its kernel. -/
lemma finrank_ker_mulVecLin {m n : Type*} [_fintypem : Fintype m] [Fintype n]
    (M : Matrix m n (ZMod 2)) :
    Module.finrank (ZMod 2) (LinearMap.ker M.mulVecLin) =
      Fintype.card n - M.rank := by
  have h := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have hdom : Module.finrank (ZMod 2) (n → ZMod 2) = Fintype.card n :=
    Module.finrank_fintype_fun_eq_card (ZMod 2)
  rw [hdom] at h
  have h' : M.rank + Module.finrank (ZMod 2) ↥(LinearMap.ker M.mulVecLin) =
      Fintype.card n := by
    simpa [Matrix.rank] using h
  omega

/-- The ranks of the X and Z checks fit in the physical space.  This follows
from `hgp_compat` and the orthogonal-row-space rank inequality. -/
lemma hgpHx_rank_add_hgpHz_rank_le_card {m1 n1 m2 n2 : Nat}
    (A : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (B : Matrix (Fin m2) (Fin n2) (ZMod 2)) :
    (hgpHx A B).rank + (hgpHz A B).rank ≤
      Fintype.card (hgpCols n1 n2 m1 m2) := by
  have h := Matrix.rank_add_rank_le_card_of_mul_eq_zero
    (A := hgpHx A B) (B := (hgpHz A B)ᵀ) (by
      simpa using hgp_compat A B)
  simpa [Matrix.rank_transpose] using h

/-- Total dimension decomposition of an HGP block: physical dimension equals
the two check ranks plus the logical dimension.  This is the arithmetic core
of the restricted-dimension identity. -/
theorem hgpHx_card_decomposition {m1 n1 m2 n2 : Nat}
    (A : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (B : Matrix (Fin m2) (Fin n2) (ZMod 2)) :
    Fintype.card (hgpCols n1 n2 m1 m2) =
      (hgpHx A B).rank + (hgpHz A B).rank
        + ((n1 - A.rank) * (n2 - B.rank) +
          (m1 - A.rank) * (m2 - B.rank)) := by
  have hk := hgpKFormula A B
  have hsum := hgpHx_rank_add_hgpHz_rank_le_card A B
  omega

/-- Nullity of the X-check matrix, written using the already proved HGP
rank/k formulas.  This is the algebraic core of the restricted-dimension
identity: it applies verbatim to a smaller HGP once the support restriction is
identified with that HGP. -/
theorem hgpHx_nullity_formula {m1 n1 m2 n2 : Nat}
    (A : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (B : Matrix (Fin m2) (Fin n2) (ZMod 2)) :
    Fintype.card (hgpCols n1 n2 m1 m2) - (hgpHx A B).rank =
      (hgpHz A B).rank +
        ((n1 - A.rank) * (n2 - B.rank) +
          (m1 - A.rank) * (m2 - B.rank)) := by
  have hcard := hgpHx_card_decomposition A B
  omega

/-- If the two restricted codes have zero kernel, the small HGP's X-kernel
equals the Z-stabilizer row space.  This is the algebraic form of the TZ
dimension lemma. -/
theorem hgpHx_ker_eq_hgpHz_range_of_subcodes_zero {m1 p q n2 : Nat}
    (A : Matrix (Fin m1) (Fin p) (ZMod 2))
    (B : Matrix (Fin q) (Fin n2) (ZMod 2))
    (hA : LinearMap.ker A.mulVecLin = ⊥)
    (hB : LinearMap.ker Bᵀ.mulVecLin = ⊥) :
    LinearMap.ker (hgpHx A B).mulVecLin =
      LinearMap.range (hgpHz A B)ᵀ.mulVecLin := by
  classical
  have hArank : A.rank = p := by
    have hk := finrank_ker_mulVecLin A
    have hzero : Module.finrank (ZMod 2) (LinearMap.ker A.mulVecLin) = 0 := by
      rw [hA]; simp
    have hle : A.rank ≤ p := by simpa using Matrix.rank_le_width A
    simp only [Fintype.card_fin] at hk
    omega
  have hBrank : B.rank = q := by
    have hk := finrank_ker_mulVecLin Bᵀ
    have hzero : Module.finrank (ZMod 2) (LinearMap.ker Bᵀ.mulVecLin) = 0 := by
      rw [hB]; simp
    have hle : Bᵀ.rank ≤ q := by simpa using Matrix.rank_le_width Bᵀ
    have hBt : Bᵀ.rank = B.rank := Matrix.rank_transpose B
    rw [hBt] at hle
    simp only [Fintype.card_fin] at hk
    omega
  have hk0 : (p - A.rank) * (n2 - B.rank) +
      (m1 - A.rank) * (q - B.rank) = 0 := by
    simp [hArank, hBrank]
  have hkerdim : Module.finrank (ZMod 2) (LinearMap.ker (hgpHx A B).mulVecLin) =
      Module.finrank (ZMod 2) (LinearMap.range (hgpHz A B)ᵀ.mulVecLin) := by
    rw [finrank_ker_mulVecLin (M := hgpHx A B)]
    have hnull := hgpHx_nullity_formula A B
    rw [hk0, Nat.add_zero] at hnull
    rw [hnull]
    rw [← Matrix.rank_transpose (hgpHz A B)]
    rfl
  have hle : LinearMap.range (hgpHz A B)ᵀ.mulVecLin ≤
      LinearMap.ker (hgpHx A B).mulVecLin := by
    rintro y ⟨z, rfl⟩
    rw [LinearMap.mem_ker]
    change hgpHx A B *ᵥ ((hgpHz A B)ᵀ *ᵥ z) = 0
    rw [Matrix.mulVec_mulVec, hgp_compat]
    simp
  exact (Submodule.eq_of_le_of_finrank_eq hle hkerdim.symm).symm


/-- The support-restricted X-kernel is the pullback of the small HGP's
Z-stabilizer row space, under the support/Finset reindexing.  This is the
dimension lemma on the support block. -/
theorem restrictedHx_ker_eq_supportHzRange_of_subcodes_zero
    {m1 n1 m2 n2 : Nat}
    (A : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (B : Matrix (Fin m2) (Fin n2) (ZMod 2))
    (s : Finset (Fin n1)) (t : Finset (Fin m2))
    (hA : LinearMap.ker (restrictColsFin A s).mulVecLin = ⊥)
    (hB : LinearMap.ker (restrictRowsFin B t)ᵀ.mulVecLin = ⊥) :
    LinearMap.ker (restrictedHx A B s t).mulVecLin =
      Submodule.comap (supportVecEquiv (n1 := n1) (n2 := n2) (m1 := m1) (m2 := m2) s t).toLinearMap
        (LinearMap.range (hgpHz (restrictColsFin A s) (restrictRowsFin B t))ᵀ.mulVecLin) := by
  classical
  let e := supportVecEquiv (n1 := n1) (n2 := n2) (m1 := m1) (m2 := m2) s t
  let N := hgpHx (restrictColsFin A s) (restrictRowsFin B t)
  have hN := hgpHx_ker_eq_hgpHz_range_of_subcodes_zero
    (A := restrictColsFin A s) (B := restrictRowsFin B t) hA hB
  ext x
  simp only [LinearMap.mem_ker, Submodule.mem_comap]
  change restrictedHx A B s t *ᵥ x = 0 ↔
    e x ∈ LinearMap.range (hgpHz (restrictColsFin A s) (restrictRowsFin B t))ᵀ.mulVecLin
  rw [restrictedHx_mulVec_eq_zero_iff_supportVec]
  change e x ∈ LinearMap.ker N.mulVecLin ↔
    e x ∈ LinearMap.range (hgpHz (restrictColsFin A s) (restrictRowsFin B t))ᵀ.mulVecLin
  rw [hN]

/-- Named form of the support-block TZ dimension lemma: the restricted X-kernel
is the pullback of the small HGP's Z-stabilizer row space. -/
theorem hgp_dimension_lemma {m1 n1 m2 n2 : Nat}
    (A : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (B : Matrix (Fin m2) (Fin n2) (ZMod 2))
    (s : Finset (Fin n1)) (t : Finset (Fin m2))
    (hA : LinearMap.ker (restrictColsFin A s).mulVecLin = ⊥)
    (hB : LinearMap.ker (restrictRowsFin B t)ᵀ.mulVecLin = ⊥) :
    LinearMap.ker (restrictedHx A B s t).mulVecLin =
      Submodule.comap (supportVecEquiv (n1 := n1) (n2 := n2) (m1 := m1) (m2 := m2) s t).toLinearMap
        (LinearMap.range (hgpHz (restrictColsFin A s) (restrictRowsFin B t))ᵀ.mulVecLin) :=
  restrictedHx_ker_eq_supportHzRange_of_subcodes_zero A B s t hA hB

/-- Reindexing the small HGP Z-columns maps its row space to the restricted
Z-row space. -/
lemma supportVecEquiv_symm_mem_range_restrictedHz {m1 n1 m2 n2 : Nat}
    (A : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (B : Matrix (Fin m2) (Fin n2) (ZMod 2))
    (s : Finset (Fin n1)) (t : Finset (Fin m2))
    {z : hgpCols s.card n2 m1 t.card → ZMod 2}
    (hz : z ∈ LinearMap.range
      (hgpHz (restrictColsFin A s) (restrictRowsFin B t))ᵀ.mulVecLin) :
    (supportVecEquiv (n1 := n1) (n2 := n2) (m1 := m1) (m2 := m2) s t).symm z ∈
      LinearMap.range (restrictedHz A B s t)ᵀ.mulVecLin := by
  classical
  let rowEq := hgpSupportZRowsEquiv s t
  let colEq := hgpSupportColsEquiv (n1 := n1) (n2 := n2) (m1 := m1) (m2 := m2) s t
  let N := hgpHz (restrictColsFin A s) (restrictRowsFin B t)
  have hEq : restrictedHz A B s t = Matrix.reindex rowEq colEq N := by
    simpa [rowEq, colEq, N] using (hgpHz_restrict_reindex A B s t).symm
  rcases hz with ⟨w, hw⟩
  refine ⟨LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) rowEq.symm w, ?_⟩
  have hT : (restrictedHz A B s t)ᵀ =
      Matrix.reindex colEq rowEq Nᵀ := by
    rw [hEq, Matrix.transpose_reindex]
  rw [hT]
  have hlin := Matrix.mulVecLin_reindex (R := ZMod 2)
    (e₁ := colEq) (e₂ := rowEq) (M := Nᵀ)
  rw [hlin]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  have hrow : (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) rowEq)
      ((LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) rowEq.symm) w) = w := by
    ext r
    simp [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft]
  rw [hrow]
  rw [Matrix.mulVecLin_apply] at hw
  change (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) colEq.symm)
      (Nᵀ *ᵥ w) =
    (supportVecEquiv (n1 := n1) (n2 := n2) (m1 := m1) (m2 := m2) s t).symm z
  rw [hw]
  simp [supportVecEquiv, colEq]

/-- Source contract for `QecReproduction.embedSupportVec_mem_range_hgpHz` with the stated hypotheses. -/
theorem embedSupportVec_mem_range_hgpHz {m1 n1 m2 n2 : Nat}
    (A : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (B : Matrix (Fin m2) (Fin n2) (ZMod 2))
    (s : Finset (Fin n1)) (t : Finset (Fin m2))
    {y : ((({i // i ∈ s}) × Fin n2) ⊕ (Fin m1 × ({j // j ∈ t}))) → ZMod 2}
    (hy : y ∈ LinearMap.range (restrictedHz A B s t)ᵀ.mulVecLin) :
    embedSupportVec s t y ∈ LinearMap.range (hgpHz A B)ᵀ.mulVecLin := by
  classical
  rcases hy with ⟨w, hw⟩
  rw [Matrix.mulVecLin_apply] at hw
  let e := hgpRestrictColEmbed (n1 := n1) (n2 := n2) (m1 := m1) (m2 := m2) s t
  let W : Matrix (hgpCols n1 n2 m1 m2)
      ((({i // i ∈ s}) × ({j // j ∈ t})) ⊕ Fin 0) (ZMod 2) :=
    (hgpHz A B)ᵀ.submatrix id
      (hgpRestrictZRowEmbed (n1 := n1) (m2 := m2) s t)
  have hzero : ∀ c, c ∉ Set.range e → ∀ r, W c r = 0 := by
    intro c hc r
    exact hgpHz_restrictZ_row_zero A B s t r c hc
  have hfull : (hgpHz A B)ᵀ *ᵥ embedZRowVec s t w = W *ᵥ w := by
    rw [mulVec_eq_submatrix_mulVec_of_support
      (M := (hgpHz A B)ᵀ) (e := hgpRestrictZRowEmbed (n1 := n1) (m2 := m2) s t)
      (hgpRestrictZRowEmbed_injective s t)
      (embedZRowVec s t w)
      (embedZRowVec_zero_of_not_mem_range s t w)]
    congr 1
    ext r
    rcases r with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ | r0
    · simp [embedZRowVec, hgpRestrictZRowEmbed, hi, hj]
    · exact Fin.elim0 r0
  have hsub : W.submatrix e id = (restrictedHz A B s t)ᵀ := by
    rw [restrictedHz_eq_submatrix, Matrix.transpose_submatrix]
    rfl
  have hcol : W *ᵥ w =
      embedSupportVec s t ((restrictedHz A B s t)ᵀ *ᵥ w) := by
    have h := mulVec_eq_embedSupportVec_of_submatrix_col W s t w hzero
    rw [hsub] at h
    exact h
  refine ⟨embedZRowVec s t w, ?_⟩
  rw [Matrix.mulVecLin_apply, hfull, hcol, hw]

/-- Full-space TZ dimension conclusion: a support-supported X-kernel vector
whose two restricted subcodes have zero kernel is a full Z-stabilizer. -/
theorem hgp_full_stable_of_support_subcodes_zero {m1 n1 m2 n2 : Nat}
    (A : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (B : Matrix (Fin m2) (Fin n2) (ZMod 2))
    (s : Finset (Fin n1)) (t : Finset (Fin m2))
    (y : ((({i // i ∈ s}) × Fin n2) ⊕ (Fin m1 × ({j // j ∈ t}))) → ZMod 2)
    (hx : hgpHx A B *ᵥ embedSupportVec s t y = 0)
    (hA : LinearMap.ker (restrictColsFin A s).mulVecLin = ⊥)
    (hB : LinearMap.ker (restrictRowsFin B t)ᵀ.mulVecLin = ⊥) :
    embedSupportVec s t y ∈ LinearMap.range (hgpHz A B)ᵀ.mulVecLin := by
  classical
  have hres : restrictedHx A B s t *ᵥ y = 0 := by
    rw [← hgpHx_mulVec_embedSupportVec]
    exact hx
  have hyker : y ∈ LinearMap.ker (restrictedHx A B s t).mulVecLin := by
    simpa [LinearMap.mem_ker] using hres
  have hcomap := hgp_dimension_lemma A B s t hA hB
  have hysmall : supportVecEquiv (n1 := n1) (n2 := n2) (m1 := m1) (m2 := m2) s t y ∈
      LinearMap.range
        (hgpHz (restrictColsFin A s) (restrictRowsFin B t))ᵀ.mulVecLin := by
    rw [hcomap] at hyker
    simpa [Submodule.mem_comap] using hyker
  have hyrestricted : y ∈ LinearMap.range (restrictedHz A B s t)ᵀ.mulVecLin := by
    have h := supportVecEquiv_symm_mem_range_restrictedHz A B s t hysmall
    simpa using h
  exact embedSupportVec_mem_range_hgpHz A B s t hyrestricted

/-- If a support-block vector is a non-stabilizer, at least one of the two
restricted subcodes is nonzero. -/
theorem hgp_pureZ_restricted_subcodes_nonzero {m1 n1 m2 n2 : Nat}
    (A : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (B : Matrix (Fin m2) (Fin n2) (ZMod 2))
    (u : Fin n1 × Fin n2 → ZMod 2) (v : Fin m1 × Fin m2 → ZMod 2)
    (hx : hgpHx A B *ᵥ ofBlocks u v = 0)
    (hnot : ofBlocks u v ∉ LinearMap.range (hgpHz A B)ᵀ.mulVecLin) :
    LinearMap.ker (restrictColsFin A (rowSupportU u)).mulVecLin ≠ ⊥ ∨
      LinearMap.ker (restrictRowsFin B (colSupportV v))ᵀ.mulVecLin ≠ ⊥ := by
  classical
  by_contra h
  push Not at h
  let y := supportRestrict (rowSupportU u) (colSupportV v) (ofBlocks u v)
  have hx' : hgpHx A B *ᵥ embedSupportVec (rowSupportU u) (colSupportV v) y = 0 := by
    rw [embedSupportVec_supportRestrict_ofBlocks]
    exact hx
  have hstable := hgp_full_stable_of_support_subcodes_zero
    A B (rowSupportU u) (colSupportV v) y hx' h.1 h.2
  apply hnot
  simpa [y, embedSupportVec_supportRestrict_ofBlocks] using hstable

/-- Conditional general-support case A: a nonzero restricted `ker A` word gives
the `d_A` bound. -/
theorem hgp_pureZ_support_caseA_weight_ge_dA {m1 n1 m2 n2 : Nat}
    (A : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (u : Fin n1 × Fin n2 → ZMod 2) (v : Fin m1 × Fin m2 → ZMod 2)
    (w : {i // i ∈ rowSupportU u} → ZMod 2)
    (hw : w ≠ 0) (hker : restrictCols A (rowSupportU u) *ᵥ w = 0) :
    classicalDistance A ≤ (classicalWeight (ofBlocks u v) : ℕ∞) := by
  let c := embedVec (rowSupportU u) w
  have hc : c ∈ classicalCode A :=
    embedVec_mem_classicalCode A (rowSupportU u) w hker
  have hc0 : c ≠ 0 := embedVec_ne_zero (rowSupportU u) w hw
  have hcard : classicalWeight w ≤ (rowSupportU u).card := by
    have h0 := Finset.card_filter_le
      (Finset.univ : Finset {i // i ∈ rowSupportU u}) (fun p => w p ≠ 0)
    have huniv : (Finset.univ : Finset {i // i ∈ rowSupportU u}).card =
        (rowSupportU u).card := by
      simp [Finset.card_attach]
    rw [huniv] at h0
    simpa [classicalWeight] using h0
  have hs : (rowSupportU u).card ≤ classicalWeight u := card_rowSupportU_le_weight u
  have hu : classicalWeight u ≤ classicalWeight (ofBlocks u v) := by
    rw [classicalWeight_ofBlocks]
    omega
  have hwt : classicalWeight c ≤ classicalWeight (ofBlocks u v) := by
    calc
      classicalWeight c = classicalWeight w := classicalWeight_embedVec_eq _ _
      _ ≤ (rowSupportU u).card := hcard
      _ ≤ classicalWeight u := hs
      _ ≤ classicalWeight (ofBlocks u v) := hu
  exact le_trans (classicalDistance_le_weight A hc hc0) (by exact_mod_cast hwt)


/-- Source contract for `QecReproduction.restrictRowsFin_transpose_kernel_to_subtype` with the stated hypotheses. -/
lemma restrictRowsFin_transpose_kernel_to_subtype {m n : Nat}
    (B : Matrix (Fin m) (Fin n) (ZMod 2)) (t : Finset (Fin m))
    (w : Fin t.card → ZMod 2)
    (h : (restrictRowsFin B t)ᵀ *ᵥ w = 0) :
    (restrictRows B t)ᵀ *ᵥ (fun p : {j // j ∈ t} =>
      w (Finset.equivFin t p)) = 0 := by
  classical
  have h' : restrictColsFin Bᵀ t *ᵥ w = 0 := by
    simpa only [restrictColsFin, restrictRowsFin, restrictCols_transpose_eq,
      Matrix.transpose_submatrix] using h
  have hsub := restrictColsFin_kernel_to_subtype Bᵀ t w h'
  simpa [restrictCols_transpose_eq] using hsub

/-- Pure-Z general-support min bound, covering `d_A` and `d_Bᵀ`. -/
theorem hgp_pureZ_weight_ge_min {m1 n1 m2 n2 : Nat}
    (A : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (B : Matrix (Fin m2) (Fin n2) (ZMod 2))
    (u : Fin n1 × Fin n2 → ZMod 2) (v : Fin m1 × Fin m2 → ZMod 2)
    (hx : hgpHx A B *ᵥ ofBlocks u v = 0)
    (hnot : ofBlocks u v ∉ LinearMap.range (hgpHz A B)ᵀ.mulVecLin) :
    min (classicalDistance A) (classicalDualDistance B) ≤
      (classicalWeight (ofBlocks u v) : ℕ∞) := by
  classical
  have hdis := hgp_pureZ_restricted_subcodes_nonzero A B u v hx hnot
  rcases hdis with hA | hB
  · obtain ⟨w, hwmem, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hA
    have hker : restrictColsFin A (rowSupportU u) *ᵥ w = 0 := by
      simpa [LinearMap.mem_ker] using hwmem
    let wsub : {i // i ∈ rowSupportU u} → ZMod 2 :=
      fun p => w (Finset.equivFin (rowSupportU u) p)
    have hwsub0 : wsub ≠ 0 := by
      intro h
      apply hw0
      ext q
      have := congrFun h ((Finset.equivFin (rowSupportU u)).symm q)
      simpa [wsub] using this
    have hkersub := restrictColsFin_kernel_to_subtype A (rowSupportU u) w hker
    have hbound := hgp_pureZ_support_caseA_weight_ge_dA A u v wsub hwsub0 hkersub
    exact le_trans (min_le_left _ _) hbound
  · obtain ⟨w, hwmem, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hB
    have hker : (restrictRowsFin B (colSupportV v))ᵀ *ᵥ w = 0 := by
      simpa [LinearMap.mem_ker, Matrix.mulVec_transpose] using hwmem
    let wsub : {j // j ∈ colSupportV v} → ZMod 2 :=
      fun p => w (Finset.equivFin (colSupportV v) p)
    have hwsub0 : wsub ≠ 0 := by
      intro h
      apply hw0
      ext q
      have := congrFun h ((Finset.equivFin (colSupportV v)).symm q)
      simpa [wsub] using this
    have hkersub := restrictRowsFin_transpose_kernel_to_subtype B (colSupportV v) w hker
    have hbound := hgp_pureZ_support_caseB_weight_ge_dBdual B u v wsub hwsub0 hkersub
    exact le_trans (min_le_right _ _) hbound

/-- Pure-Z four-distance form: the full TZ minimum is bounded by the pure-Z
two-distance bound.  This does not cover pure-X vectors; the pure-X dual is
still open. -/
theorem hgp_pureZ_weight_ge_fourMin {m1 n1 m2 n2 : Nat}
    (A : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (B : Matrix (Fin m2) (Fin n2) (ZMod 2))
    (u : Fin n1 × Fin n2 → ZMod 2) (v : Fin m1 × Fin m2 → ZMod 2)
    (hx : hgpHx A B *ᵥ ofBlocks u v = 0)
    (hnot : ofBlocks u v ∉ LinearMap.range (hgpHz A B)ᵀ.mulVecLin) :
    min (min (classicalDistance A) (classicalDualDistance B))
        (min (classicalDistance B) (classicalDualDistance A))
      ≤ (classicalWeight (ofBlocks u v) : ℕ∞) :=
  le_trans (min_le_left _ _)
    (hgp_pureZ_weight_ge_min A B u v hx hnot)

/-- Source contract for `QecReproduction.submatrix_rows_equiv_mulVec` with the stated hypotheses. -/
lemma submatrix_rows_equiv_mulVec {K α β γ : Type*} [Field K]
    [Fintype α] [_fintypeβ : Fintype β] [_fintypeγ : Fintype γ]
    (M : Matrix α β K) (e : β ≃ γ) (y : α → K) :
    (Mᵀ.submatrix e.symm id) *ᵥ y = (Mᵀ *ᵥ y) ∘ e.symm := by
  ext c
  simp [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]

/-- Source contract for `QecReproduction.mem_range_submatrix_transpose_iff` with the stated hypotheses. -/
lemma mem_range_submatrix_transpose_iff {K α β γ : Type*} [Field K]
    [Fintype α] [Fintype β] [Fintype γ]
    (M : Matrix α β K) (e : β ≃ γ) (x : β → K) :
    x ∈ LinearMap.range Mᵀ.mulVecLin ↔
      (x ∘ e.symm) ∈
        LinearMap.range (M.submatrix id e.symm)ᵀ.mulVecLin := by
  classical
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨y, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
      Matrix.transpose_submatrix, submatrix_rows_equiv_mulVec]
  · rintro ⟨y, hy⟩
    refine ⟨y, ?_⟩
    change Mᵀ *ᵥ y = x
    have h := submatrix_rows_equiv_mulVec M e y
    have hy' : (Mᵀ.submatrix e.symm id) *ᵥ y = x ∘ e.symm := by
      simpa [Matrix.mulVecLin_apply, Matrix.transpose_submatrix] using hy
    rw [hy'] at h
    ext b
    have := congrFun h (e b)
    simpa [eq_comm] using this


/-- The X-check matrix of the transposed seed matrices is the Z-check matrix
of the original HGP with its two column blocks swapped. -/
lemma hgpHx_transpose_eq_hgpHz_submatrix {m1 n1 m2 n2 : Nat}
    (A : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (B : Matrix (Fin m2) (Fin n2) (ZMod 2)) :
    hgpHx Aᵀ Bᵀ =
      (hgpHz A B).submatrix id
        (Equiv.sumComm (Fin n1 × Fin n2) (Fin m1 × Fin m2)).symm := by
  classical
  ext i j
  rcases i with ⟨ri, rj⟩ | i0
  · rcases j with ⟨ci, cj⟩ | ⟨ci, cj⟩
    · simp [hgpHx, hgpHz, Matrix.fromBlocks_apply₁₁, Matrix.one_apply,
        Matrix.transpose_apply]
    · simp [hgpHx, hgpHz, Matrix.fromBlocks_apply₁₂, Matrix.one_apply]
  · exact Fin.elim0 i0

/-- The Z-check matrix of the transposed seed matrices is the X-check matrix
of the original HGP with its two column blocks swapped. -/
lemma hgpHz_transpose_eq_hgpHx_submatrix {m1 n1 m2 n2 : Nat}
    (A : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (B : Matrix (Fin m2) (Fin n2) (ZMod 2)) :
    hgpHz Aᵀ Bᵀ =
      (hgpHx A B).submatrix id
        (Equiv.sumComm (Fin n1 × Fin n2) (Fin m1 × Fin m2)).symm := by
  classical
  ext i j
  rcases i with ⟨ri, rj⟩ | i0
  · rcases j with ⟨ci, cj⟩ | ⟨ci, cj⟩
    · simp [hgpHx, hgpHz, Matrix.fromBlocks_apply₁₁, Matrix.one_apply]
    · simp [hgpHx, hgpHz, Matrix.fromBlocks_apply₁₂, Matrix.one_apply]
  · exact Fin.elim0 i0

/-- Source contract for `QecReproduction.submatrix_equiv_mulVec` with the stated hypotheses. -/
lemma submatrix_equiv_mulVec {K α β γ : Type*} [Field K] [Fintype β] [Fintype γ]
    (M : Matrix α β K) (e : β ≃ γ) (x : β → K) :
    (M.submatrix id e.symm) *ᵥ (x ∘ e.symm) = M *ᵥ x := by
  ext i
  rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
  exact Fintype.sum_equiv e.symm
    (fun c : γ => M i (e.symm c) * x (e.symm c))
    (fun b : β => M i b * x b)
    (by intro c; rfl)

/-- Source contract for `QecReproduction.swap_ofBlocks` with the stated hypotheses. -/
lemma swap_ofBlocks {n1 n2 m1 m2 : Nat}
    (u : Fin n1 × Fin n2 → ZMod 2) (v : Fin m1 × Fin m2 → ZMod 2) :
    (ofBlocks u v) ∘
        (Equiv.sumComm (Fin n1 × Fin n2) (Fin m1 × Fin m2)).symm =
      ofBlocks v u := by
  ext c
  rcases c with ⟨i, j⟩ | ⟨i, j⟩ <;> rfl

/-- Pure-X min bound, obtained by applying the pure-Z theorem to the
transposed seed matrices and swapping the two column blocks. -/
theorem hgp_pureX_weight_ge_min {m1 n1 m2 n2 : Nat}
    (A : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (B : Matrix (Fin m2) (Fin n2) (ZMod 2))
    (u : Fin n1 × Fin n2 → ZMod 2) (v : Fin m1 × Fin m2 → ZMod 2)
    (hz : hgpHz A B *ᵥ ofBlocks u v = 0)
    (hnot : ofBlocks u v ∉ LinearMap.range (hgpHx A B)ᵀ.mulVecLin) :
    min (classicalDistance B) (classicalDualDistance A) ≤
      (classicalWeight (ofBlocks u v) : ℕ∞) := by
  classical
  let e : hgpCols n1 n2 m1 m2 ≃ hgpCols m1 m2 n1 n2 :=
    Equiv.sumComm (Fin n1 × Fin n2) (Fin m1 × Fin m2)
  let x' : hgpCols m1 m2 n1 n2 → ZMod 2 := ofBlocks v u
  have hx' : hgpHx Aᵀ Bᵀ *ᵥ x' = 0 := by
    have hmat := hgpHx_transpose_eq_hgpHz_submatrix A B
    rw [hmat]
    change (hgpHz A B).submatrix id e.symm *ᵥ (ofBlocks v u) = 0
    rw [← swap_ofBlocks u v]
    rw [submatrix_equiv_mulVec]
    exact hz
  have hnot' : x' ∉ LinearMap.range (hgpHz Aᵀ Bᵀ)ᵀ.mulVecLin := by
    intro hxr
    apply hnot
    have hmat := hgpHz_transpose_eq_hgpHx_submatrix A B
    rw [hmat] at hxr
    have hswap : ofBlocks v u = (ofBlocks u v) ∘ Sum.swap := by
      simpa [e] using (swap_ofBlocks u v).symm
    have h0 : (ofBlocks u v) ∘ Sum.swap ∈
        LinearMap.range
          (((hgpHx A B)ᵀ.submatrix Sum.swap id)).mulVecLin := by
      simpa [x', hswap] using hxr
    have hxr' : (ofBlocks u v) ∘ e.symm ∈
        LinearMap.range
          (((hgpHx A B).submatrix id e.symm)ᵀ).mulVecLin := by
      simpa [e] using h0
    exact (mem_range_submatrix_transpose_iff (hgpHx A B) e (ofBlocks u v)).mpr hxr'
  have hz' := hgp_pureZ_weight_ge_min Aᵀ Bᵀ v u hx' hnot'
  -- distance and weight bookkeeping
  have hdA : classicalDistance Aᵀ = classicalDualDistance A := rfl
  have hdB : classicalDualDistance Bᵀ = classicalDistance B := rfl
  have hwt : classicalWeight (ofBlocks v u) = classicalWeight (ofBlocks u v) := by
    rw [classicalWeight_ofBlocks, classicalWeight_ofBlocks]
    omega
  rw [hdA, hdB, hwt] at hz'
  simpa [min_comm] using hz'

/-- Pure-X four-distance form. -/
theorem hgp_pureX_weight_ge_fourMin {m1 n1 m2 n2 : Nat}
    (A : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (B : Matrix (Fin m2) (Fin n2) (ZMod 2))
    (u : Fin n1 × Fin n2 → ZMod 2) (v : Fin m1 × Fin m2 → ZMod 2)
    (hz : hgpHz A B *ᵥ ofBlocks u v = 0)
    (hnot : ofBlocks u v ∉ LinearMap.range (hgpHx A B)ᵀ.mulVecLin) :
    min (min (classicalDistance A) (classicalDualDistance B))
        (min (classicalDistance B) (classicalDualDistance A))
      ≤ (classicalWeight (ofBlocks u v) : ℕ∞) :=
  le_trans (min_le_right _ _)
    (hgp_pureX_weight_ge_min A B u v hz hnot)

/-- Four-distance TZ min bound for a pure-Z or pure-X non-stabilizer.  This is
the two-sided assembly for HGP physical vectors; the `cssDistance` interface is
still a separate final step. -/
theorem hgp_css_weight_ge_min {m1 n1 m2 n2 : Nat}
    (A : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (B : Matrix (Fin m2) (Fin n2) (ZMod 2))
    (u : Fin n1 × Fin n2 → ZMod 2) (v : Fin m1 × Fin m2 → ZMod 2)
    (hcase :
      (hgpHx A B *ᵥ ofBlocks u v = 0 ∧
        ofBlocks u v ∉ LinearMap.range (hgpHz A B)ᵀ.mulVecLin) ∨
      (hgpHz A B *ᵥ ofBlocks u v = 0 ∧
        ofBlocks u v ∉ LinearMap.range (hgpHx A B)ᵀ.mulVecLin)) :
    min (min (classicalDistance A) (classicalDualDistance B))
        (min (classicalDistance B) (classicalDualDistance A))
      ≤ (classicalWeight (ofBlocks u v) : ℕ∞) := by
  rcases hcase with hZ | hX
  · exact hgp_pureZ_weight_ge_fourMin A B u v hZ.1 hZ.2
  · exact hgp_pureX_weight_ge_fourMin A B u v hX.1 hX.2

/-- TZ lower bound for the packaged HGP CSS code.  This is the four-distance
minimum against `cssDistance (hgp A B)`. -/
theorem hgp_cssDistance_ge_fourMin {m1 n1 m2 n2 : Nat}
    (A : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (B : Matrix (Fin m2) (Fin n2) (ZMod 2)) :
    min (min (classicalDistance A) (classicalDualDistance B))
        (min (classicalDistance B) (classicalDualDistance A))
      ≤ cssDistance (hgp A B) := by
  classical
  let M : ℕ∞ :=
    min (min (classicalDistance A) (classicalDualDistance B))
      (min (classicalDistance B) (classicalDualDistance A))
  have hZ : M ≤ sInf {w : ℕ∞ | ∃ z : hgpCols n1 n2 m1 m2 → ZMod 2,
      hgpHx A B *ᵥ z = 0 ∧
      z ∉ LinearMap.range (Matrix.mulVecLin (hgpHz A B)ᵀ) ∧
      (bitWeight z : ℕ∞) = w} := by
    apply le_sInf
    intro w hw
    rcases hw with ⟨z, hz, hznot, hw⟩
    rw [← hw]
    let u := (toBlocks z).1
    let v := (toBlocks z).2
    have hzo : ofBlocks u v = z := ofBlocks_toBlocks z
    have hbound := hgp_css_weight_ge_min A B u v (Or.inl ⟨by simpa [hzo] using hz, by simpa [hzo] using hznot⟩)
    simpa [M, hzo, bitWeight, classicalWeight] using hbound
  have hX : M ≤ sInf {w : ℕ∞ | ∃ x : hgpCols n1 n2 m1 m2 → ZMod 2,
      hgpHz A B *ᵥ x = 0 ∧
      x ∉ LinearMap.range (Matrix.mulVecLin (hgpHx A B)ᵀ) ∧
      (bitWeight x : ℕ∞) = w} := by
    apply le_sInf
    intro w hw
    rcases hw with ⟨x, hx, hxnot, hw⟩
    rw [← hw]
    let u := (toBlocks x).1
    let v := (toBlocks x).2
    have hxo : ofBlocks u v = x := ofBlocks_toBlocks x
    have hbound := hgp_css_weight_ge_min A B u v (Or.inr ⟨by simpa [hxo] using hx, by simpa [hxo] using hxnot⟩)
    simpa [M, hxo, bitWeight, classicalWeight] using hbound
  change M ≤ min (sInf {w : ℕ∞ | ∃ z : hgpCols n1 n2 m1 m2 → ZMod 2,
      hgpHx A B *ᵥ z = 0 ∧
      z ∉ LinearMap.range (Matrix.mulVecLin (hgpHz A B)ᵀ) ∧
      (bitWeight z : ℕ∞) = w})
    (sInf {w : ℕ∞ | ∃ x : hgpCols n1 n2 m1 m2 → ZMod 2,
      hgpHz A B *ᵥ x = 0 ∧
      x ∉ LinearMap.range (Matrix.mulVecLin (hgpHx A B)ᵀ) ∧
      (bitWeight x : ℕ∞) = w})
  exact le_min hZ hX



/-- The `V₁ ⊗ V₂` block of the pure-Z lift: `c` on one fixed column `j`. -/
def hgpZLiftU {n1 n2 : Nat} (c : Fin n1 → ZMod 2) (j : Fin n2) :
    Fin n1 × Fin n2 → ZMod 2 :=
  fun p => if p.2 = j then c p.1 else 0

/-- A pure-Z lift of a classical codeword `c ∈ ker A` to the HGP column space. -/
def hgpZLift {n1 n2 m1 m2 : Nat} (c : Fin n1 → ZMod 2) (j : Fin n2) :
    hgpCols n1 n2 m1 m2 → ZMod 2 :=
  ofBlocks (hgpZLiftU c j) 0

/-- The dual vector used to witness that the lift is not in the Z-stabilizer
row space. -/
def hgpZLiftDual {n1 n2 m1 m2 : Nat} (w : Fin n1 → ZMod 2)
    (b : Fin n2 → ZMod 2) : hgpCols n1 n2 m1 m2 → ZMod 2 :=
  ofBlocks (fun p => w p.1 * b p.2) 0

/-- Source contract for `QecReproduction.hgpZLiftU_weight` with the stated hypotheses. -/
lemma hgpZLiftU_weight {n1 n2 : Nat} (c : Fin n1 → ZMod 2) (j : Fin n2) :
    classicalWeight (hgpZLiftU c j) = classicalWeight c := by
  classical
  let T : Finset (Fin n1) := Finset.univ.filter fun i => c i ≠ 0
  let S : Finset (Fin n1 × Fin n2) :=
    Finset.univ.filter fun p => hgpZLiftU c j p ≠ 0
  have hS : S = T.image (fun i => (i, j)) := by
    ext p
    rcases p with ⟨i, k⟩
    by_cases hk : k = j
    · simp [S, T, hgpZLiftU, hk]
    · simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image, Prod.mk.injEq]
      constructor
      · intro hci
        exact False.elim (hci (by simp [hgpZLiftU, hk]))
      · rintro ⟨i', hi', hik⟩
        exact False.elim (hk hik.2.symm)
  change S.card = T.card
  rw [hS, Finset.card_image_of_injective]
  · intro i i' h
    simpa using congrArg Prod.fst h

/-- Source contract for `QecReproduction.hgpZLift_weight` with the stated hypotheses. -/
lemma hgpZLift_weight {n1 n2 m1 m2 : Nat} (c : Fin n1 → ZMod 2) (j : Fin n2) :
    classicalWeight (hgpZLift (m1 := m1) (m2 := m2) c j) = classicalWeight c := by
  rw [hgpZLift, classicalWeight_ofBlocks, hgpZLiftU_weight]
  simp

/-- Source contract for `QecReproduction.hgpZLift_ne_zero` with the stated hypotheses. -/
lemma hgpZLift_ne_zero {n1 n2 m1 m2 : Nat} {c : Fin n1 → ZMod 2} {j : Fin n2}
    (hc0 : c ≠ 0) :
    hgpZLift (m1 := m1) (m2 := m2) c j ≠ 0 := by
  intro h
  apply hc0
  funext i
  have := congrFun h (Sum.inl (i, j))
  simpa [hgpZLift, hgpZLiftU, ofBlocks] using this

/-- Source contract for `QecReproduction.hgpZLift_mem_ker` with the stated hypotheses. -/
lemma hgpZLift_mem_ker {m1 n1 m2 n2 : Nat}
    (A : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (B : Matrix (Fin m2) (Fin n2) (ZMod 2))
    (c : Fin n1 → ZMod 2) (hc : A *ᵥ c = 0) (j : Fin n2) :
    hgpHx A B *ᵥ hgpZLift (m1 := m1) (m2 := m2) c j = 0 := by
  rw [hgpHx_mulVec_eq_zero_iff]
  intro i k
  have hc' := congrFun hc i
  by_cases hk : k = j
  · subst hk
    simpa [hgpZLift, hgpZLiftU, ofBlocks, hgpHx_mulVec_apply,
      Matrix.mulVec, dotProduct] using hc'
  · simp [hgpZLift, hgpZLiftU, ofBlocks, hk]

/-- Source contract for `QecReproduction.hgpZLiftDual_mem_ker` with the stated hypotheses. -/
lemma hgpZLiftDual_mem_ker {m1 n1 m2 n2 : Nat}
    (A : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (B : Matrix (Fin m2) (Fin n2) (ZMod 2))
    (w : Fin n1 → ZMod 2) (b : Fin n2 → ZMod 2)
    (hb : B *ᵥ b = 0) :
    hgpHz A B *ᵥ hgpZLiftDual (m1 := m1) (m2 := m2) w b = 0 := by
  rw [hgpHz_mulVec_eq_zero_iff]
  intro i j
  have hb' : (B *ᵥ b) j = 0 := congrFun hb j
  have hsum : (∑ x : Fin n2, B j x * (w i * b x)) = 0 := by
    calc
      (∑ x : Fin n2, B j x * (w i * b x)) =
          ∑ x : Fin n2, w i * (B j x * b x) := by
        apply Finset.sum_congr rfl
        intro x _
        ring
      _ = w i * (∑ x : Fin n2, B j x * b x) := by
        rw [Finset.mul_sum]
      _ = w i * (B *ᵥ b) j := by
        rw [Matrix.mulVec, dotProduct]
      _ = 0 := by
        rw [hb']
        simp
  simpa [hgpZLiftDual, ofBlocks, hgpHz_mulVec_apply] using hsum


/-- Source contract for `QecReproduction.hgpZLiftU_dot_unit` with the stated hypotheses. -/
lemma hgpZLiftU_dot_unit {n1 n2 : Nat} (c : Fin n1 → ZMod 2)
    (b : Fin n2 → ZMod 2) (j : Fin n2) (i0 : Fin n1) :
    (hgpZLiftU c j) ⬝ᵥ (fun p : Fin n1 × Fin n2 =>
      if p.1 = i0 then b p.2 else 0) = c i0 * b j := by
  classical
  change (∑ p : Fin n1 × Fin n2,
    (if p.2 = j then c p.1 else 0) *
      (if p.1 = i0 then b p.2 else 0)) = c i0 * b j
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i0]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      simp [hk]
    · intro hj
      simp at hj
  · intro i _ hi
    simp [hi]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i0))

/-- Source contract for `QecReproduction.bitDot_ofBlocks` with the stated hypotheses. -/
lemma bitDot_ofBlocks {n1 n2 m1 m2 : Nat}
    (u u' : Fin n1 × Fin n2 → ZMod 2) (v v' : Fin m1 × Fin m2 → ZMod 2) :
    bitDot (ofBlocks u v) (ofBlocks u' v') = bitDot u u' + bitDot v v' := by
  simp [bitDot, ofBlocks]

/-- Source contract for `QecReproduction.hgpZLiftDual_bitDot` with the stated hypotheses. -/
lemma hgpZLiftDual_bitDot {n1 n2 m1 m2 : Nat} (c : Fin n1 → ZMod 2)
    (b : Fin n2 → ZMod 2) (j : Fin n2) (i0 : Fin n1) :
    bitDot (hgpZLift (m1 := m1) (m2 := m2) c j)
      (hgpZLiftDual (m1 := m1) (m2 := m2) (Pi.single i0 1) b) =
      c i0 * b j := by
  classical
  rw [hgpZLift, hgpZLiftDual, bitDot_ofBlocks]
  simpa [Pi.single_apply, bitDot] using hgpZLiftU_dot_unit c b j i0

/-- Source contract for `QecReproduction.bitDot_eq_zero_of_mem_range_transpose` with the stated hypotheses. -/
lemma bitDot_eq_zero_of_mem_range_transpose {α β : Type*}
    [Fintype α] [Fintype β] [_decidableEqβ : DecidableEq β]
    (M : Matrix α β (ZMod 2)) {x y : β → ZMod 2}
    (hx : x ∈ LinearMap.range (Matrix.mulVecLin Mᵀ)) (hy : M *ᵥ y = 0) :
    bitDot x y = 0 := by
  obtain ⟨v, hv⟩ := hx
  rw [← hv]
  change (Mᵀ *ᵥ v) ⬝ᵥ y = 0
  rw [dotProduct_comm, dotProduct_mulVec, vecMul_transpose, hy]
  simp

/-- Source contract for `QecReproduction.hgpZLift_not_mem_range` with the stated hypotheses. -/
lemma hgpZLift_not_mem_range {m1 n1 m2 n2 : Nat}
    (A : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (B : Matrix (Fin m2) (Fin n2) (ZMod 2))
    (c : Fin n1 → ZMod 2)
    (i0 : Fin n1) (hi0 : c i0 ≠ 0)
    (b : Fin n2 → ZMod 2) (hb : B *ᵥ b = 0)
    (j : Fin n2) (hbj : b j ≠ 0) :
    hgpZLift (m1 := m1) (m2 := m2) c j ∉
      LinearMap.range (Matrix.mulVecLin (hgpHz A B)ᵀ) := by
  intro hmem
  have hy : hgpHz A B *ᵥ
      hgpZLiftDual (m1 := m1) (m2 := m2) (Pi.single i0 1) b = 0 :=
    hgpZLiftDual_mem_ker A B (Pi.single i0 1) b hb
  have hzero : bitDot (hgpZLift (m1 := m1) (m2 := m2) c j)
      (hgpZLiftDual (m1 := m1) (m2 := m2) (Pi.single i0 1) b) = 0 :=
    bitDot_eq_zero_of_mem_range_transpose (hgpHz A B) hmem hy
  have hdot := hgpZLiftDual_bitDot (m1 := m1) (m2 := m2) c b j i0
  rw [hdot] at hzero
  exact (mul_ne_zero hi0 hbj) hzero

/-- Source contract for `QecReproduction.hgp_cssDistance_le_of_pureZ_lift` with the stated hypotheses. -/
theorem hgp_cssDistance_le_of_pureZ_lift {m1 n1 m2 n2 : Nat}
    (A : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (B : Matrix (Fin m2) (Fin n2) (ZMod 2))
    (c : Fin n1 → ZMod 2) (hc : A *ᵥ c = 0)
    (i0 : Fin n1) (hi0 : c i0 ≠ 0)
    (b : Fin n2 → ZMod 2) (hb : B *ᵥ b = 0)
    (j : Fin n2) (hbj : b j ≠ 0) :
    cssDistance (hgp A B) ≤ (classicalWeight c : ℕ∞) := by
  let z := hgpZLift (m1 := m1) (m2 := m2) c j
  have hz : hgpHx A B *ᵥ z = 0 :=
    hgpZLift_mem_ker A B c hc j
  have hznot : z ∉ LinearMap.range (Matrix.mulVecLin (hgpHz A B)ᵀ) :=
    hgpZLift_not_mem_range A B c i0 hi0 b hb j hbj
  have hwt : (bitWeight z : ℕ∞) = (classicalWeight c : ℕ∞) := by
    have h := hgpZLift_weight (m1 := m1) (m2 := m2) c j
    simpa [z, bitWeight, classicalWeight] using congrArg (fun n : Nat => (n : ℕ∞)) h
  change min
      (sInf {w : ℕ∞ | ∃ z : hgpCols n1 n2 m1 m2 → ZMod 2,
        hgpHx A B *ᵥ z = 0 ∧
        z ∉ LinearMap.range (Matrix.mulVecLin (hgpHz A B)ᵀ) ∧
        (bitWeight z : ℕ∞) = w})
      (sInf {w : ℕ∞ | ∃ x : hgpCols n1 n2 m1 m2 → ZMod 2,
        hgpHz A B *ᵥ x = 0 ∧
        x ∉ LinearMap.range (Matrix.mulVecLin (hgpHx A B)ᵀ) ∧
        (bitWeight x : ℕ∞) = w}) ≤ (classicalWeight c : ℕ∞)
  apply le_trans (min_le_left _ _)
  have hle : sInf {w : ℕ∞ | ∃ z : hgpCols n1 n2 m1 m2 → ZMod 2,
        hgpHx A B *ᵥ z = 0 ∧
        z ∉ LinearMap.range (Matrix.mulVecLin (hgpHz A B)ᵀ) ∧
        (bitWeight z : ℕ∞) = w} ≤ (bitWeight z : ℕ∞) :=
    sInf_le ⟨z, hz, hznot, rfl⟩
  exact hle.trans (le_of_eq hwt)

/-- Source contract for `QecReproduction.hgp_cssDistance_le_classicalDistance_of_pureZ_lift` with the stated hypotheses. -/
theorem hgp_cssDistance_le_classicalDistance_of_pureZ_lift {m1 n1 m2 n2 : Nat}
    (A : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (B : Matrix (Fin m2) (Fin n2) (ZMod 2))
    (c : Fin n1 → ZMod 2) (hc : A *ᵥ c = 0)
    (i0 : Fin n1) (hi0 : c i0 ≠ 0)
    (hcmin : ∀ c' : Fin n1 → ZMod 2, c' ∈ classicalCode A → c' ≠ 0 →
      classicalWeight c ≤ classicalWeight c')
    (b : Fin n2 → ZMod 2) (hb : B *ᵥ b = 0)
    (j : Fin n2) (hbj : b j ≠ 0) :
    cssDistance (hgp A B) ≤ classicalDistance A := by
  have hc0 : c ≠ 0 := by
    intro h
    exact hi0 (by simp [h])
  have hlift := hgp_cssDistance_le_of_pureZ_lift A B c hc i0 hi0 b hb j hbj
  have hle : classicalDistance A ≤ (classicalWeight c : ℕ∞) :=
    classicalDistance_le_weight A hc hc0
  have hge : (classicalWeight c : ℕ∞) ≤ classicalDistance A := by
    unfold classicalDistance
    apply le_sInf
    rintro w ⟨x, hx, hx0, hw⟩
    rw [← hw]
    exact_mod_cast hcmin x hx hx0
  have heq : classicalDistance A = (classicalWeight c : ℕ∞) := le_antisymm hle hge
  simpa [heq] using hlift

/-- The fixed-row `V₁ ⊗ V₂` block of a pure-X lift. -/
def hgpXLiftU {n1 n2 : Nat} (b : Fin n2 → ZMod 2) (i : Fin n1) :
    Fin n1 × Fin n2 → ZMod 2 :=
  fun p => if p.1 = i then b p.2 else 0

/-- A pure-X lift of a classical codeword `b ∈ ker B`. -/
def hgpXLift {n1 n2 m1 m2 : Nat} (b : Fin n2 → ZMod 2) (i : Fin n1) :
    hgpCols n1 n2 m1 m2 → ZMod 2 :=
  ofBlocks (hgpXLiftU b i) 0

/-- Source contract for `QecReproduction.hgpXLiftU_weight` with the stated hypotheses. -/
lemma hgpXLiftU_weight {n1 n2 : Nat} (b : Fin n2 → ZMod 2) (i : Fin n1) :
    classicalWeight (hgpXLiftU b i) = classicalWeight b := by
  classical
  let S : Finset (Fin n1 × Fin n2) :=
    Finset.univ.filter fun p => hgpXLiftU b i p ≠ 0
  let T : Finset (Fin n2) := Finset.univ.filter fun k => b k ≠ 0
  have hS : S = T.image (fun k => (i, k)) := by
    ext p
    rcases p with ⟨i', k⟩
    by_cases hi : i' = i
    · simp [S, T, hgpXLiftU, hi]
    · simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image, Prod.mk.injEq]
      constructor
      · intro hbk
        exact False.elim (hbk (by simp [hgpXLiftU, hi]))
      · rintro ⟨k', hk', hik⟩
        exact False.elim (hi hik.1.symm)
  change S.card = T.card
  rw [hS, Finset.card_image_of_injective]
  · intro k k' h
    simpa using congrArg Prod.snd h

/-- Source contract for `QecReproduction.hgpXLift_weight` with the stated hypotheses. -/
lemma hgpXLift_weight {n1 n2 m1 m2 : Nat} (b : Fin n2 → ZMod 2) (i : Fin n1) :
    classicalWeight (hgpXLift (m1 := m1) (m2 := m2) b i) = classicalWeight b := by
  rw [hgpXLift, classicalWeight_ofBlocks, hgpXLiftU_weight]
  simp

/-- Source contract for `QecReproduction.hgpXLift_mem_ker` with the stated hypotheses. -/
lemma hgpXLift_mem_ker {m1 n1 m2 n2 : Nat}
    (A : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (B : Matrix (Fin m2) (Fin n2) (ZMod 2))
    (b : Fin n2 → ZMod 2) (hb : B *ᵥ b = 0) (i : Fin n1) :
    hgpHz A B *ᵥ hgpXLift (m1 := m1) (m2 := m2) b i = 0 := by
  rw [hgpHz_mulVec_eq_zero_iff]
  intro i0 j
  have hb' := congrFun hb j
  by_cases hi : i0 = i
  · subst hi
    simpa [hgpXLift, hgpXLiftU, ofBlocks, hgpHz_mulVec_apply,
      Matrix.mulVec, dotProduct] using hb'
  · simp [hgpXLift, hgpXLiftU, ofBlocks, hi]

/-- Source contract for `QecReproduction.hgpXLiftU_dot_zLiftU` with the stated hypotheses. -/
lemma hgpXLiftU_dot_zLiftU {n1 n2 : Nat} (b : Fin n2 → ZMod 2)
    (c : Fin n1 → ZMod 2) (i : Fin n1) (k : Fin n2) :
    (hgpXLiftU b i) ⬝ᵥ (hgpZLiftU c k) = c i * b k := by
  classical
  change (∑ p : Fin n1 × Fin n2,
    (if p.1 = i then b p.2 else 0) *
      (if p.2 = k then c p.1 else 0)) = c i * b k
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single k]
    · simp only [ite_true]
      exact mul_comm _ _
    · intro l _ hl
      simp [hl]
    · intro hk
      simp at hk
  · intro i' _ hi
    simp [hi]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- Source contract for `QecReproduction.hgpXLift_dot_zLift` with the stated hypotheses. -/
lemma hgpXLift_dot_zLift {n1 n2 m1 m2 : Nat} (b : Fin n2 → ZMod 2)
    (c : Fin n1 → ZMod 2) (i : Fin n1) (k : Fin n2) :
    bitDot (hgpXLift (m1 := m1) (m2 := m2) b i)
      (hgpZLift (m1 := m1) (m2 := m2) c k) = c i * b k := by
  classical
  rw [hgpXLift, hgpZLift, bitDot_ofBlocks]
  simpa [bitDot] using hgpXLiftU_dot_zLiftU b c i k

/-- Source contract for `QecReproduction.hgpXLift_not_mem_range` with the stated hypotheses. -/
lemma hgpXLift_not_mem_range {m1 n1 m2 n2 : Nat}
    (A : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (B : Matrix (Fin m2) (Fin n2) (ZMod 2))
    (b : Fin n2 → ZMod 2)
    (i0 : Fin n1) (k : Fin n2) (hbk : b k ≠ 0)
    (c : Fin n1 → ZMod 2) (hc : A *ᵥ c = 0)
    (hi0 : c i0 ≠ 0) :
    hgpXLift (m1 := m1) (m2 := m2) b i0 ∉
      LinearMap.range (Matrix.mulVecLin (hgpHx A B)ᵀ) := by
  intro hmem
  have hy : hgpHx A B *ᵥ hgpZLift (m1 := m1) (m2 := m2) c k = 0 :=
    hgpZLift_mem_ker A B c hc k
  have hzero : bitDot (hgpXLift (m1 := m1) (m2 := m2) b i0)
      (hgpZLift (m1 := m1) (m2 := m2) c k) = 0 :=
    bitDot_eq_zero_of_mem_range_transpose (hgpHx A B) hmem hy
  have hdot := hgpXLift_dot_zLift (m1 := m1) (m2 := m2) b c i0 k
  rw [hdot] at hzero
  exact (mul_ne_zero hi0 hbk) hzero

/-- Source contract for `QecReproduction.hgp_cssDistance_le_of_pureX_lift` with the stated hypotheses. -/
theorem hgp_cssDistance_le_of_pureX_lift {m1 n1 m2 n2 : Nat}
    (A : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (B : Matrix (Fin m2) (Fin n2) (ZMod 2))
    (b : Fin n2 → ZMod 2) (hb : B *ᵥ b = 0)
    (i0 : Fin n1) (k : Fin n2) (hbk : b k ≠ 0)
    (c : Fin n1 → ZMod 2) (hc : A *ᵥ c = 0)
    (hi0 : c i0 ≠ 0) :
    cssDistance (hgp A B) ≤ (classicalWeight b : ℕ∞) := by
  let x := hgpXLift (m1 := m1) (m2 := m2) b i0
  have hx : hgpHz A B *ᵥ x = 0 := hgpXLift_mem_ker A B b hb i0
  have hxnot : x ∉ LinearMap.range (Matrix.mulVecLin (hgpHx A B)ᵀ) :=
    hgpXLift_not_mem_range A B b i0 k hbk c hc hi0
  have hwt : (bitWeight x : ℕ∞) = (classicalWeight b : ℕ∞) := by
    have h := hgpXLift_weight (m1 := m1) (m2 := m2) b i0
    simpa [x, bitWeight, classicalWeight] using congrArg (fun n : Nat => (n : ℕ∞)) h
  change min
      (sInf {w : ℕ∞ | ∃ z : hgpCols n1 n2 m1 m2 → ZMod 2,
        hgpHx A B *ᵥ z = 0 ∧
        z ∉ LinearMap.range (Matrix.mulVecLin (hgpHz A B)ᵀ) ∧
        (bitWeight z : ℕ∞) = w})
      (sInf {w : ℕ∞ | ∃ x : hgpCols n1 n2 m1 m2 → ZMod 2,
        hgpHz A B *ᵥ x = 0 ∧
        x ∉ LinearMap.range (Matrix.mulVecLin (hgpHx A B)ᵀ) ∧
        (bitWeight x : ℕ∞) = w}) ≤ (classicalWeight b : ℕ∞)
  apply le_trans (min_le_right _ _)
  have hle : sInf {w : ℕ∞ | ∃ x : hgpCols n1 n2 m1 m2 → ZMod 2,
        hgpHz A B *ᵥ x = 0 ∧
        x ∉ LinearMap.range (Matrix.mulVecLin (hgpHx A B)ᵀ) ∧
        (bitWeight x : ℕ∞) = w} ≤ (bitWeight x : ℕ∞) :=
    sInf_le ⟨x, hx, hxnot, rfl⟩
  exact hle.trans (le_of_eq hwt)

/-- Source contract for `QecReproduction.hgp_cssDistance_le_classicalDistance_of_pureX_lift` with the stated hypotheses. -/
theorem hgp_cssDistance_le_classicalDistance_of_pureX_lift {m1 n1 m2 n2 : Nat}
    (A : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (B : Matrix (Fin m2) (Fin n2) (ZMod 2))
    (b : Fin n2 → ZMod 2) (hb : B *ᵥ b = 0)
    (i0 : Fin n1) (k : Fin n2) (hbk : b k ≠ 0)
    (hcmin : ∀ b' : Fin n2 → ZMod 2, b' ∈ classicalCode B → b' ≠ 0 →
      classicalWeight b ≤ classicalWeight b')
    (c : Fin n1 → ZMod 2) (hc : A *ᵥ c = 0)
    (hi0 : c i0 ≠ 0) :
    cssDistance (hgp A B) ≤ classicalDistance B := by
  have hb0 : b ≠ 0 := by
    intro h
    exact hbk (by simp [h])
  have hlift := hgp_cssDistance_le_of_pureX_lift A B b hb i0 k hbk c hc hi0
  have hle : classicalDistance B ≤ (classicalWeight b : ℕ∞) :=
    classicalDistance_le_weight B hb hb0
  have hge : (classicalWeight b : ℕ∞) ≤ classicalDistance B := by
    unfold classicalDistance
    apply le_sInf
    rintro w ⟨x, hx, hx0, hw⟩
    rw [← hw]
    exact_mod_cast hcmin x hx hx0
  have heq : classicalDistance B = (classicalWeight b : ℕ∞) := le_antisymm hle hge
  simpa [heq] using hlift

/-- The `W₁ ⊗ W₂` block of a pure-X lift from `ker Aᵀ`. -/
def hgpXDualLiftV {m1 m2 : Nat} (a : Fin m1 → ZMod 2) (j : Fin m2) :
    Fin m1 × Fin m2 → ZMod 2 :=
  fun p => if p.2 = j then a p.1 else 0

/-- A pure-X lift from a codeword of the transpose code `ker Aᵀ`. -/
def hgpXDualLift {n1 n2 m1 m2 : Nat} (a : Fin m1 → ZMod 2) (j : Fin m2) :
    hgpCols n1 n2 m1 m2 → ZMod 2 :=
  ofBlocks 0 (hgpXDualLiftV a j)

/-- Source contract for `QecReproduction.hgpXDualLiftV_weight` with the stated hypotheses. -/
lemma hgpXDualLiftV_weight {m1 m2 : Nat} (a : Fin m1 → ZMod 2) (j : Fin m2) :
    classicalWeight (hgpXDualLiftV a j) = classicalWeight a := by
  classical
  let S : Finset (Fin m1 × Fin m2) :=
    Finset.univ.filter fun p => hgpXDualLiftV a j p ≠ 0
  let T : Finset (Fin m1) := Finset.univ.filter fun i => a i ≠ 0
  have hS : S = T.image (fun i => (i, j)) := by
    ext p
    rcases p with ⟨i, k⟩
    by_cases hk : k = j
    · simp [S, T, hgpXDualLiftV, hk]
    · simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image, Prod.mk.injEq]
      constructor
      · intro hai
        exact False.elim (hai (by simp [hgpXDualLiftV, hk]))
      · rintro ⟨i', hi', hik⟩
        exact False.elim (hk hik.2.symm)
  change S.card = T.card
  rw [hS, Finset.card_image_of_injective]
  · intro i i' h
    simpa using congrArg Prod.fst h

/-- Source contract for `QecReproduction.hgpXDualLift_weight` with the stated hypotheses. -/
lemma hgpXDualLift_weight {n1 n2 m1 m2 : Nat} (a : Fin m1 → ZMod 2)
    (j : Fin m2) :
    classicalWeight (hgpXDualLift (n1 := n1) (n2 := n2) a j) =
      classicalWeight a := by
  rw [hgpXDualLift, classicalWeight_ofBlocks, hgpXDualLiftV_weight]
  simp

/-- Source contract for `QecReproduction.hgpXDualLift_mem_ker` with the stated hypotheses. -/
lemma hgpXDualLift_mem_ker {m1 n1 m2 n2 : Nat}
    (A : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (B : Matrix (Fin m2) (Fin n2) (ZMod 2))
    (a : Fin m1 → ZMod 2) (ha : Aᵀ *ᵥ a = 0) (j : Fin m2) :
    hgpHz A B *ᵥ hgpXDualLift (n1 := n1) (n2 := n2) a j = 0 := by
  rw [hgpHz_mulVec_eq_zero_iff]
  intro i j0
  have ha' := congrFun ha i
  by_cases hj : j0 = j
  · subst hj
    simpa [hgpXDualLift, hgpXDualLiftV, ofBlocks, hgpHz_mulVec_apply,
      Matrix.mulVec, dotProduct] using ha'
  · simp [hgpXDualLift, hgpXDualLiftV, ofBlocks, hj]

/-- Source contract for `QecReproduction.hgpXDualLiftV_dot` with the stated hypotheses. -/
lemma hgpXDualLiftV_dot {m1 m2 : Nat} (a : Fin m1 → ZMod 2)
    (b : Fin m2 → ZMod 2) (j : Fin m2) (k : Fin m1) :
    (hgpXDualLiftV a j) ⬝ᵥ (fun p : Fin m1 × Fin m2 =>
      if p.1 = k then b p.2 else 0) = a k * b j := by
  classical
  change (∑ p : Fin m1 × Fin m2,
    (if p.2 = j then a p.1 else 0) *
      (if p.1 = k then b p.2 else 0)) = a k * b j
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single j]
    · simp only [ite_true]
    · intro l _ hl
      simp [hl]
    · intro hj
      simp at hj
  · intro i _ hi
    simp [hi]
  · intro hk
    exact False.elim (hk (Finset.mem_univ k))

/-- Source contract for `QecReproduction.hgpXDualLift_dot` with the stated hypotheses. -/
lemma hgpXDualLift_dot {n1 n2 m1 m2 : Nat} (a : Fin m1 → ZMod 2)
    (b : Fin m2 → ZMod 2) (j : Fin m2) (k : Fin m1) :
    bitDot (hgpXDualLift (n1 := n1) (n2 := n2) a j)
      (ofBlocks (0 : Fin n1 × Fin n2 → ZMod 2)
        (fun p : Fin m1 × Fin m2 => if p.1 = k then b p.2 else 0)) =
      a k * b j := by
  classical
  rw [hgpXDualLift, bitDot_ofBlocks]
  simpa [bitDot] using hgpXDualLiftV_dot a b j k

def hgpXDualWitnessV {m1 m2 : Nat} (b : Fin m2 → ZMod 2) (k : Fin m1) :
    Fin m1 × Fin m2 → ZMod 2 :=
  fun p => if p.1 = k then b p.2 else 0

/-- Source contract for `QecReproduction.hgpXDualWitnessV_mem_ker` with the stated hypotheses. -/
lemma hgpXDualWitnessV_mem_ker {m1 n1 m2 n2 : Nat}
    (A : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (B : Matrix (Fin m2) (Fin n2) (ZMod 2))
    (b : Fin m2 → ZMod 2) (hb : Bᵀ *ᵥ b = 0) (k : Fin m1) :
    hgpHx A B *ᵥ
      (ofBlocks (0 : Fin n1 × Fin n2 → ZMod 2) (hgpXDualWitnessV b k)) = 0 := by
  rw [hgpHx_mulVec_eq_zero_iff]
  intro i j
  have hb' := congrFun hb j
  by_cases hi : i = k
  · subst hi
    simpa [hgpXDualWitnessV, ofBlocks, hgpHx_mulVec_apply,
      Matrix.mulVec, dotProduct] using hb'
  · simp [hgpXDualWitnessV, ofBlocks, hi]

/-- Source contract for `QecReproduction.hgpXDualLift_not_mem_range` with the stated hypotheses. -/
lemma hgpXDualLift_not_mem_range {m1 n1 m2 n2 : Nat}
    (A : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (B : Matrix (Fin m2) (Fin n2) (ZMod 2))
    (a : Fin m1 → ZMod 2)
    (k : Fin m1) (hak : a k ≠ 0)
    (b : Fin m2 → ZMod 2) (hb : Bᵀ *ᵥ b = 0)
    (j : Fin m2) (hbj : b j ≠ 0) :
    hgpXDualLift (n1 := n1) (n2 := n2) a j ∉
      LinearMap.range (Matrix.mulVecLin (hgpHx A B)ᵀ) := by
  intro hmem
  have hy : hgpHx A B *ᵥ
      (ofBlocks (0 : Fin n1 × Fin n2 → ZMod 2) (hgpXDualWitnessV b k)) = 0 :=
    hgpXDualWitnessV_mem_ker A B b hb k
  have hzero : bitDot (hgpXDualLift (n1 := n1) (n2 := n2) a j)
      (ofBlocks (0 : Fin n1 × Fin n2 → ZMod 2) (hgpXDualWitnessV b k)) = 0 :=
    bitDot_eq_zero_of_mem_range_transpose (hgpHx A B) hmem hy
  have hdot := hgpXDualLift_dot (n1 := n1) (n2 := n2) a b j k
  change bitDot (hgpXDualLift (n1 := n1) (n2 := n2) a j)
    (ofBlocks (0 : Fin n1 × Fin n2 → ZMod 2)
      (fun p : Fin m1 × Fin m2 => if p.1 = k then b p.2 else 0)) = 0 at hzero
  rw [hdot] at hzero
  exact (mul_ne_zero hak hbj) hzero

/-- Source contract for `QecReproduction.hgp_cssDistance_le_of_pureX_dual_lift` with the stated hypotheses. -/
theorem hgp_cssDistance_le_of_pureX_dual_lift {m1 n1 m2 n2 : Nat}
    (A : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (B : Matrix (Fin m2) (Fin n2) (ZMod 2))
    (a : Fin m1 → ZMod 2) (ha : Aᵀ *ᵥ a = 0)
    (k : Fin m1) (hak : a k ≠ 0)
    (b : Fin m2 → ZMod 2) (hb : Bᵀ *ᵥ b = 0)
    (j : Fin m2) (hbj : b j ≠ 0) :
    cssDistance (hgp A B) ≤ (classicalWeight a : ℕ∞) := by
  let x := hgpXDualLift (n1 := n1) (n2 := n2) a j
  have hx : hgpHz A B *ᵥ x = 0 := hgpXDualLift_mem_ker A B a ha j
  have hxnot : x ∉ LinearMap.range (Matrix.mulVecLin (hgpHx A B)ᵀ) :=
    hgpXDualLift_not_mem_range A B a k hak b hb j hbj
  have hwt : (bitWeight x : ℕ∞) = (classicalWeight a : ℕ∞) := by
    have h := hgpXDualLift_weight (n1 := n1) (n2 := n2) a j
    simpa [x, bitWeight, classicalWeight] using congrArg (fun n : Nat => (n : ℕ∞)) h
  change min
      (sInf {w : ℕ∞ | ∃ z : hgpCols n1 n2 m1 m2 → ZMod 2,
        hgpHx A B *ᵥ z = 0 ∧
        z ∉ LinearMap.range (Matrix.mulVecLin (hgpHz A B)ᵀ) ∧
        (bitWeight z : ℕ∞) = w})
      (sInf {w : ℕ∞ | ∃ x : hgpCols n1 n2 m1 m2 → ZMod 2,
        hgpHz A B *ᵥ x = 0 ∧
        x ∉ LinearMap.range (Matrix.mulVecLin (hgpHx A B)ᵀ) ∧
        (bitWeight x : ℕ∞) = w}) ≤ (classicalWeight a : ℕ∞)
  apply le_trans (min_le_right _ _)
  have hle : sInf {w : ℕ∞ | ∃ x : hgpCols n1 n2 m1 m2 → ZMod 2,
        hgpHz A B *ᵥ x = 0 ∧
        x ∉ LinearMap.range (Matrix.mulVecLin (hgpHx A B)ᵀ) ∧
        (bitWeight x : ℕ∞) = w} ≤ (bitWeight x : ℕ∞) :=
    sInf_le ⟨x, hx, hxnot, rfl⟩
  exact hle.trans (le_of_eq hwt)

/-- Source contract for `QecReproduction.hgp_cssDistance_le_classicalDualDistance_of_pureX_lift` with the stated hypotheses. -/
theorem hgp_cssDistance_le_classicalDualDistance_of_pureX_lift {m1 n1 m2 n2 : Nat}
    (A : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (B : Matrix (Fin m2) (Fin n2) (ZMod 2))
    (a : Fin m1 → ZMod 2) (ha : Aᵀ *ᵥ a = 0)
    (k : Fin m1) (hak : a k ≠ 0)
    (hcmin : ∀ a' : Fin m1 → ZMod 2, a' ∈ classicalDualCode A → a' ≠ 0 →
      classicalWeight a ≤ classicalWeight a')
    (b : Fin m2 → ZMod 2) (hb : Bᵀ *ᵥ b = 0)
    (j : Fin m2) (hbj : b j ≠ 0) :
    cssDistance (hgp A B) ≤ classicalDualDistance A := by
  have ha0 : a ≠ 0 := by
    intro h
    exact hak (by simp [h])
  have hlift := hgp_cssDistance_le_of_pureX_dual_lift A B a ha k hak b hb j hbj
  have hle : classicalDualDistance A ≤ (classicalWeight a : ℕ∞) :=
    classicalDualDistance_le_weight A ha ha0
  have hge : (classicalWeight a : ℕ∞) ≤ classicalDualDistance A := by
    unfold classicalDualDistance
    apply le_sInf
    rintro w ⟨x, hx, hx0, hw⟩
    rw [← hw]
    exact_mod_cast hcmin x hx hx0
  have heq : classicalDualDistance A = (classicalWeight a : ℕ∞) := le_antisymm hle hge
  simpa [heq] using hlift

/-- The `W₁ ⊗ W₂` block of a pure-Z lift from `ker Bᵀ`. -/
def hgpZDualLiftV {m1 m2 : Nat} (b : Fin m2 → ZMod 2) (i : Fin m1) :
    Fin m1 × Fin m2 → ZMod 2 :=
  fun p => if p.1 = i then b p.2 else 0

/-- A pure-Z lift from a codeword of the transpose code `ker Bᵀ`. -/
def hgpZDualLift {n1 n2 m1 m2 : Nat} (b : Fin m2 → ZMod 2) (i : Fin m1) :
    hgpCols n1 n2 m1 m2 → ZMod 2 :=
  ofBlocks 0 (hgpZDualLiftV b i)

/-- Source contract for `QecReproduction.hgpZDualLiftV_weight` with the stated hypotheses. -/
lemma hgpZDualLiftV_weight {m1 m2 : Nat} (b : Fin m2 → ZMod 2) (i : Fin m1) :
    classicalWeight (hgpZDualLiftV b i) = classicalWeight b := by
  classical
  let S : Finset (Fin m1 × Fin m2) :=
    Finset.univ.filter fun p => hgpZDualLiftV b i p ≠ 0
  let T : Finset (Fin m2) := Finset.univ.filter fun k => b k ≠ 0
  have hS : S = T.image (fun k => (i, k)) := by
    ext p
    rcases p with ⟨i', k⟩
    by_cases hi : i' = i
    · simp [S, T, hgpZDualLiftV, hi]
    · simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image, Prod.mk.injEq]
      constructor
      · intro hbk
        exact False.elim (hbk (by simp [hgpZDualLiftV, hi]))
      · rintro ⟨k', hk', hik⟩
        exact False.elim (hi hik.1.symm)
  change S.card = T.card
  rw [hS, Finset.card_image_of_injective]
  · intro k k' h
    simpa using congrArg Prod.snd h

/-- Source contract for `QecReproduction.hgpZDualLift_weight` with the stated hypotheses. -/
lemma hgpZDualLift_weight {n1 n2 m1 m2 : Nat} (b : Fin m2 → ZMod 2)
    (i : Fin m1) :
    classicalWeight (hgpZDualLift (n1 := n1) (n2 := n2) b i) =
      classicalWeight b := by
  rw [hgpZDualLift, classicalWeight_ofBlocks, hgpZDualLiftV_weight]
  simp

/-- Source contract for `QecReproduction.hgpZDualLift_mem_ker` with the stated hypotheses. -/
lemma hgpZDualLift_mem_ker {m1 n1 m2 n2 : Nat}
    (A : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (B : Matrix (Fin m2) (Fin n2) (ZMod 2))
    (b : Fin m2 → ZMod 2) (hb : Bᵀ *ᵥ b = 0) (i : Fin m1) :
    hgpHx A B *ᵥ hgpZDualLift (n1 := n1) (n2 := n2) b i = 0 := by
  rw [hgpHx_mulVec_eq_zero_iff]
  intro i0 j
  have hb' := congrFun hb j
  by_cases hi : i0 = i
  · subst hi
    simpa [hgpZDualLift, hgpZDualLiftV, ofBlocks, hgpHx_mulVec_apply,
      Matrix.mulVec, dotProduct] using hb'
  · simp [hgpZDualLift, hgpZDualLiftV, ofBlocks, hi]

/-- Source contract for `QecReproduction.hgpZDualWitnessV_mem_ker` with the stated hypotheses. -/
lemma hgpZDualWitnessV_mem_ker {m1 n1 m2 n2 : Nat}
    (A : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (B : Matrix (Fin m2) (Fin n2) (ZMod 2))
    (c : Fin m1 → ZMod 2) (hc : Aᵀ *ᵥ c = 0) (k : Fin m2) :
    hgpHz A B *ᵥ
      (ofBlocks (0 : Fin n1 × Fin n2 → ZMod 2)
        (fun p : Fin m1 × Fin m2 => if p.2 = k then c p.1 else 0)) = 0 := by
  rw [hgpHz_mulVec_eq_zero_iff]
  intro i j
  have hc' := congrFun hc i
  by_cases hj : j = k
  · subst hj
    simpa [ofBlocks, hgpHz_mulVec_apply, Matrix.mulVec, dotProduct] using hc'
  · simp [ofBlocks, hj]

/-- Source contract for `QecReproduction.hgpZDualLiftV_dot` with the stated hypotheses. -/
lemma hgpZDualLiftV_dot {m1 m2 : Nat} (b : Fin m2 → ZMod 2)
    (c : Fin m1 → ZMod 2) (i : Fin m1) (k : Fin m2) :
    (hgpZDualLiftV b i) ⬝ᵥ (fun p : Fin m1 × Fin m2 =>
      if p.2 = k then c p.1 else 0) = c i * b k := by
  classical
  change (∑ p : Fin m1 × Fin m2,
    (if p.1 = i then b p.2 else 0) *
      (if p.2 = k then c p.1 else 0)) = c i * b k
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single k]
    · simp only [ite_true]
      exact mul_comm _ _
    · intro l _ hl
      simp [hl]
    · intro hk
      simp at hk
  · intro i' _ hi
    simp [hi]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- Source contract for `QecReproduction.hgpZDualLift_dot` with the stated hypotheses. -/
lemma hgpZDualLift_dot {n1 n2 m1 m2 : Nat} (b : Fin m2 → ZMod 2)
    (c : Fin m1 → ZMod 2) (i : Fin m1) (k : Fin m2) :
    bitDot (hgpZDualLift (n1 := n1) (n2 := n2) b i)
      (ofBlocks (0 : Fin n1 × Fin n2 → ZMod 2)
        (fun p : Fin m1 × Fin m2 => if p.2 = k then c p.1 else 0)) =
      c i * b k := by
  classical
  rw [hgpZDualLift, bitDot_ofBlocks]
  simpa [bitDot] using hgpZDualLiftV_dot b c i k

/-- Source contract for `QecReproduction.hgpZDualLift_not_mem_range` with the stated hypotheses. -/
lemma hgpZDualLift_not_mem_range {m1 n1 m2 n2 : Nat}
    (A : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (B : Matrix (Fin m2) (Fin n2) (ZMod 2))
    (b : Fin m2 → ZMod 2)
    (i : Fin m1) (k : Fin m2) (hbk : b k ≠ 0)
    (c : Fin m1 → ZMod 2) (hc : Aᵀ *ᵥ c = 0)
    (hi : c i ≠ 0) :
    hgpZDualLift (n1 := n1) (n2 := n2) b i ∉
      LinearMap.range (Matrix.mulVecLin (hgpHz A B)ᵀ) := by
  intro hmem
  have hy : hgpHz A B *ᵥ
      (ofBlocks (0 : Fin n1 × Fin n2 → ZMod 2)
        (fun p : Fin m1 × Fin m2 => if p.2 = k then c p.1 else 0)) = 0 :=
    hgpZDualWitnessV_mem_ker A B c hc k
  have hzero : bitDot (hgpZDualLift (n1 := n1) (n2 := n2) b i)
      (ofBlocks (0 : Fin n1 × Fin n2 → ZMod 2)
        (fun p : Fin m1 × Fin m2 => if p.2 = k then c p.1 else 0)) = 0 :=
    bitDot_eq_zero_of_mem_range_transpose (hgpHz A B) hmem hy
  have hdot := hgpZDualLift_dot (n1 := n1) (n2 := n2) b c i k
  change bitDot (hgpZDualLift (n1 := n1) (n2 := n2) b i)
    (ofBlocks (0 : Fin n1 × Fin n2 → ZMod 2)
      (fun p : Fin m1 × Fin m2 => if p.2 = k then c p.1 else 0)) = 0 at hzero
  rw [hdot] at hzero
  exact (mul_ne_zero hi hbk) hzero

/-- Source contract for `QecReproduction.hgp_cssDistance_le_of_pureZ_dual_lift` with the stated hypotheses. -/
theorem hgp_cssDistance_le_of_pureZ_dual_lift {m1 n1 m2 n2 : Nat}
    (A : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (B : Matrix (Fin m2) (Fin n2) (ZMod 2))
    (b : Fin m2 → ZMod 2) (hb : Bᵀ *ᵥ b = 0)
    (i : Fin m1) (k : Fin m2) (hbk : b k ≠ 0)
    (c : Fin m1 → ZMod 2) (hc : Aᵀ *ᵥ c = 0)
    (hi : c i ≠ 0) :
    cssDistance (hgp A B) ≤ (classicalWeight b : ℕ∞) := by
  let x := hgpZDualLift (n1 := n1) (n2 := n2) b i
  have hx : hgpHx A B *ᵥ x = 0 := hgpZDualLift_mem_ker A B b hb i
  have hxnot : x ∉ LinearMap.range (Matrix.mulVecLin (hgpHz A B)ᵀ) :=
    hgpZDualLift_not_mem_range A B b i k hbk c hc hi
  have hwt : (bitWeight x : ℕ∞) = (classicalWeight b : ℕ∞) := by
    have h := hgpZDualLift_weight (n1 := n1) (n2 := n2) b i
    simpa [x, bitWeight, classicalWeight] using congrArg (fun n : Nat => (n : ℕ∞)) h
  change min
      (sInf {w : ℕ∞ | ∃ z : hgpCols n1 n2 m1 m2 → ZMod 2,
        hgpHx A B *ᵥ z = 0 ∧
        z ∉ LinearMap.range (Matrix.mulVecLin (hgpHz A B)ᵀ) ∧
        (bitWeight z : ℕ∞) = w})
      (sInf {w : ℕ∞ | ∃ x : hgpCols n1 n2 m1 m2 → ZMod 2,
        hgpHz A B *ᵥ x = 0 ∧
        x ∉ LinearMap.range (Matrix.mulVecLin (hgpHx A B)ᵀ) ∧
        (bitWeight x : ℕ∞) = w}) ≤ (classicalWeight b : ℕ∞)
  apply le_trans (min_le_left _ _)
  have hle : sInf {w : ℕ∞ | ∃ z : hgpCols n1 n2 m1 m2 → ZMod 2,
        hgpHx A B *ᵥ z = 0 ∧
        z ∉ LinearMap.range (Matrix.mulVecLin (hgpHz A B)ᵀ) ∧
        (bitWeight z : ℕ∞) = w} ≤ (bitWeight x : ℕ∞) :=
    sInf_le ⟨x, hx, hxnot, rfl⟩
  exact hle.trans (le_of_eq hwt)

/-- Source contract for `QecReproduction.hgp_cssDistance_le_classicalDualDistance_of_pureZ_lift` with the stated hypotheses. -/
theorem hgp_cssDistance_le_classicalDualDistance_of_pureZ_lift {m1 n1 m2 n2 : Nat}
    (A : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (B : Matrix (Fin m2) (Fin n2) (ZMod 2))
    (b : Fin m2 → ZMod 2) (hb : Bᵀ *ᵥ b = 0)
    (i : Fin m1) (k : Fin m2) (hbk : b k ≠ 0)
    (hcmin : ∀ b' : Fin m2 → ZMod 2, b' ∈ classicalDualCode B → b' ≠ 0 →
      classicalWeight b ≤ classicalWeight b')
    (c : Fin m1 → ZMod 2) (hc : Aᵀ *ᵥ c = 0)
    (hi : c i ≠ 0) :
    cssDistance (hgp A B) ≤ classicalDualDistance B := by
  have hb0 : b ≠ 0 := by
    intro h
    exact hbk (by simp [h])
  have hlift := hgp_cssDistance_le_of_pureZ_dual_lift A B b hb i k hbk c hc hi
  have hle : classicalDualDistance B ≤ (classicalWeight b : ℕ∞) :=
    classicalDualDistance_le_weight B hb hb0
  have hge : (classicalWeight b : ℕ∞) ≤ classicalDualDistance B := by
    unfold classicalDualDistance
    apply le_sInf
    rintro w ⟨x, hx, hx0, hw⟩
    rw [← hw]
    exact_mod_cast hcmin x hx hx0
  have heq : classicalDualDistance B = (classicalWeight b : ℕ∞) := le_antisymm hle hge
  simpa [heq] using hlift

/-- If the four conditional lifts provide upper bounds, their minimum is a
valid upper bound for the packaged CSS distance. -/
theorem hgp_cssDistance_le_fourMin_of_bounds {m1 n1 m2 n2 : Nat}
    (A : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (B : Matrix (Fin m2) (Fin n2) (ZMod 2))
    (hA : cssDistance (hgp A B) ≤ classicalDistance A)
    (hB : cssDistance (hgp A B) ≤ classicalDistance B)
    (hAT : cssDistance (hgp A B) ≤ classicalDualDistance A)
    (hBT : cssDistance (hgp A B) ≤ classicalDualDistance B) :
    cssDistance (hgp A B) ≤
      min (min (classicalDistance A) (classicalDualDistance B))
        (min (classicalDistance B) (classicalDualDistance A)) :=
  le_min (le_min hA hBT) (le_min hB hAT)

/-- HGP finite-weight correctness: two errors of weight at most `t` with the
same `Hx`/`Hz` syndrome differ by a stabilizer whenever the four-distance
lower bound gives `cssDistance (hgp A B) ≥ 2t+1`.  This is a distance guarantee,
not an efficient decoder construction. -/
theorem hgp_sameSyndrome_stabilizer_of_weight_le {m1 n1 m2 n2 t : Nat}
    (A : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (B : Matrix (Fin m2) (Fin n2) (ZMod 2))
    (e e' : PauliLabel (hgpCols n1 n2 m1 m2))
    (hX : (hgp A B).hX *ᵥ e'.2 = (hgp A B).hX *ᵥ e.2)
    (hZ : (hgp A B).hZ *ᵥ e'.1 = (hgp A B).hZ *ᵥ e.1)
    (he : pauliWeight e.1 e.2 ≤ t)
    (he' : pauliWeight e'.1 e'.2 ≤ t)
    (hd : ((2 * t + 1 : Nat) : ℕ∞) ≤ cssDistance (hgp A B)) :
    IsStabilizerLabel (hgp A B) (e.1 + e'.1, e.2 + e'.2) := by
  have hsyn : pauliSyndrome (hgp A B) (e.1 + e'.1, e.2 + e'.2) = (0, 0) := by
    apply Prod.ext
    · show (hgp A B).hX *ᵥ (e.2 + e'.2) = 0
      rw [Matrix.mulVec_add, hX, binary_add_self]
    · show (hgp A B).hZ *ᵥ (e.1 + e'.1) = 0
      rw [Matrix.mulVec_add, hZ, binary_add_self]
  have hw : pauliWeight (e.1 + e'.1) (e.2 + e'.2) ≤ 2 * t := by
    have h := pauliWeight_add_le e.1 e'.1 e.2 e'.2
    omega
  exact isStabilizerLabel_of_syndrome_zero (hgp A B) t
    (e.1 + e'.1, e.2 + e'.2) hsyn hw hd

/-- HGP finite-weight correctness from the proved four-distance lower bound:
the minimum of the four classical distances is at least `2t+1`, so two
weight-`t` errors with the same syndrome differ by a stabilizer. -/
theorem hgp_sameSyndrome_stabilizer_of_fourMin {m1 n1 m2 n2 t : Nat}
    (A : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (B : Matrix (Fin m2) (Fin n2) (ZMod 2))
    (e e' : PauliLabel (hgpCols n1 n2 m1 m2))
    (hX : (hgp A B).hX *ᵥ e'.2 = (hgp A B).hX *ᵥ e.2)
    (hZ : (hgp A B).hZ *ᵥ e'.1 = (hgp A B).hZ *ᵥ e.1)
    (he : pauliWeight e.1 e.2 ≤ t)
    (he' : pauliWeight e'.1 e'.2 ≤ t)
    (hd : ((2 * t + 1 : Nat) : ℕ∞) ≤
      min (min (classicalDistance A) (classicalDualDistance B))
        (min (classicalDistance B) (classicalDualDistance A))) :
    IsStabilizerLabel (hgp A B) (e.1 + e'.1, e.2 + e'.2) :=
  hgp_sameSyndrome_stabilizer_of_weight_le A B e e' hX hZ he he'
    (le_trans hd (hgp_cssDistance_ge_fourMin A B))


/-- Minimum-weight HGP decoder correctness from the four-distance lower bound.
This is a finite-weight guarantee, not an efficient decoder implementation. -/
theorem hgp_minWeightDecoder_correctsUpTo {m1 n1 m2 n2 t : Nat}
    (A : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (B : Matrix (Fin m2) (Fin n2) (ZMod 2))
    (hd : ((2 * t + 1 : Nat) : ℕ∞) ≤
      min (min (classicalDistance A) (classicalDualDistance B))
        (min (classicalDistance B) (classicalDualDistance A))) :
    CorrectsUpTo (clause1Prog (hgp A B)) t :=
  clause1Prog_correctsUpTo (hgp A B) t
    (le_trans hd (hgp_cssDistance_ge_fourMin A B))


end QecReproduction
