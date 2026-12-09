module

public import QuantumInformationStructures.NptWerner8.Tensor

@[expose] public section

/-! Crossed-block positivity for a Choi certificate with a fixed-input kernel.

-/

set_option autoImplicit false

open Matrix
open scoped ComplexOrder

namespace NptWerner8

/-- The action of the Choi operator on a rank-one input xyᴴ. -/
def applyChoi {ι ο : Type*} [Fintype ι] (A : Choi ι ο) (x y : ι → ℂ) :
    Matrix ο ο ℂ := fun a b =>
  ∑ i, x i * contract A (star y) (i,a) b

/-- The ordinary block matrix of images of the four rank-one inputs. -/
def imageBlocks {ι ο : Type*} [Fintype ι] (A : Choi ι ο) (z : Bool → ι → ℂ) :
    Matrix (Bool × ο) (Bool × ο) ℂ :=
  fun r c => applyChoi A (z r.1) (z c.1) r.2 c.2

/-- The block matrix with the two off-diagonal input dyads exchanged. -/
def crossedBlocks {ι ο : Type*} [Fintype ι] (A : Choi ι ο) (z : Bool → ι → ℂ) :
    Matrix (Bool × ο) (Bool × ο) ℂ :=
  fun r c => applyChoi A (z c.1) (z r.1) r.2 c.2

/-- A compression matrix realizing the ordinary block output. -/
def compression {ι ο : Type*} [DecidableEq ο] (z : Bool → ι → ℂ) :
    Matrix (ι × ο) (Bool × ο) ℂ :=
  fun r c => if r.2 = c.2 then star (z c.1 r.1) else 0

/-- Ordinary block outputs are compressions of the Choi matrix. -/
theorem imageBlocks_compression {ι ο : Type*} [Fintype ι] [Fintype ο] [DecidableEq ο]
    (A : Choi ι ο) (z : Bool → ι → ℂ) :
    imageBlocks A z = (compression z)ᴴ * A * compression z := by
  rw [Matrix.mul_assoc]
  ext ⟨r,a⟩ ⟨c,b⟩
  simp [imageBlocks, applyChoi, contract, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.conjTranspose_apply, compression, mul_ite, ite_mul, apply_ite star]

/-- Ordinary block outputs of a positive semidefinite Choi matrix are PSD. -/
theorem imageBlocks_psd {ι ο : Type*} [Fintype ι] [Fintype ο]
    {A : Choi ι ο} (hA : A.PosSemidef) (z : Bool → ι → ℂ) :
    (imageBlocks A z).PosSemidef := by
  classical
  rw [imageBlocks_compression]
  exact hA.conjTranspose_mul_mul_same _

/-- The input transpose produces the crossed matrix when the input vectors are conjugated. -/
theorem crossed_eq_inputPT {ι ο : Type*} [Fintype ι] (A : Choi ι ο) (z : Bool → ι → ℂ) :
    crossedBlocks A z = imageBlocks (inputPT A) (fun i => star (z i)) := by
  ext a b
  unfold crossedBlocks imageBlocks applyChoi contract inputPT
  conv_rhs =>
    simp only [Pi.star_apply, star_star, Finset.mul_sum]
    rw [Finset.sum_comm]
  simp only [Finset.mul_sum, Pi.star_apply, mul_comm, mul_assoc]

/-- Choi action is additive in the certificate. -/
theorem applyChoi_add {ι ο : Type*} [Fintype ι] (A B : Choi ι ο) (x y : ι → ℂ) :
    applyChoi (A + B) x y = applyChoi A x y + applyChoi B x y := by
  ext a b
  simp [applyChoi, contract, add_mul, mul_add, Finset.sum_add_distrib]

/-- Choi action is additive in its first input. -/
theorem applyChoi_add_left {ι ο : Type*} [Fintype ι] (A : Choi ι ο) (x y z : ι → ℂ) :
    applyChoi A (x + y) z = applyChoi A x z + applyChoi A y z := by
  ext a b
  simp [applyChoi, add_mul, Finset.sum_add_distrib]

/-- Choi action is additive in its second input. -/
theorem applyChoi_add_right {ι ο : Type*} [Fintype ι] (A : Choi ι ο) (x y z : ι → ℂ) :
    applyChoi A x (y + z) = applyChoi A x y + applyChoi A x z := by
  ext a b
  simp [applyChoi, contract, mul_add, Finset.sum_add_distrib]

/-- Taking the adjoint exchanges the dyad factors for a Hermitian Choi matrix. -/
theorem applyChoi_adjoint {ι ο : Type*} [Fintype ι] {A : Choi ι ο} (hA : A.IsHermitian)
    (x y : ι → ℂ) : (applyChoi A x y)ᴴ = applyChoi A y x := by
  ext a b
  have hstar (i j : ι) : star (A (i,b) (j,a)) = A (j,a) (i,b) :=
    congrFun (congrFun hA.eq (j,a)) (i,b)
  simp only [Matrix.conjTranspose_apply, applyChoi, contract, Pi.star_apply, Finset.mul_sum,
    star_sum, star_mul, star_star, hstar]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The crossed block positivity implication of the four certificate conditions. -/
theorem crossed_psd {ι ο : Type*} [Fintype ι] [Fintype ο] (A B : Choi ι ο)
    (hD : (A - B).PosSemidef) (hB : (inputPT B).PosSemidef)
    (u : ι → ℂ) (z : Bool → ι → ℂ) (hz : z false + z true = u)
    (hKernel : contract (A - B) (star u) = 0) : (crossedBlocks A z).PosSemidef := by
  let D := A - B
  have hright (x : ι → ℂ) : applyChoi D x u = 0 := by
    ext a b
    change (∑ i, x i * contract D (star u) (i,a) b) = 0
    simp [show contract D (star u) = 0 by exact hKernel]
  have hleft (x : ι → ℂ) : applyChoi D u x = 0 := by
    rw [← applyChoi_adjoint (A := D) hD.isHermitian, hright, Matrix.conjTranspose_zero]
  have heq : applyChoi D (z false) (z true) = applyChoi D (z true) (z false) := by
    have h₁ := hright (z false)
    have h₂ := hleft (z false)
    rw [← hz, applyChoi_add_right] at h₁
    rw [← hz, applyChoi_add_left] at h₂
    exact add_left_cancel (h₁.trans h₂.symm)
  have hC : crossedBlocks A z = crossedBlocks B z + imageBlocks D z := by
    have hA : B + D = A := by dsimp [D]; abel
    ext ⟨r,a⟩ ⟨c,b⟩
    simp only [crossedBlocks, imageBlocks, Matrix.add_apply]
    rw [← hA, applyChoi_add]
    cases r <;> cases c <;> simp [heq]
  rw [hC, crossed_eq_inputPT]
  exact (imageBlocks_psd hB _).add (imageBlocks_psd hD _)

/-- Choi action on tensor-product dyads factors into the individual actions. -/
theorem applyChoi_tensor {ι ο ι' ο' : Type*} [Fintype ι] [Fintype ι']
    (A : Choi ι ο) (B : Choi ι' ο') (x y : ι → ℂ) (z w : ι' → ℂ)
    (a b : ο × ο') :
    applyChoi (tensorChoi A B) (fun i => x i.1 * z i.2) (fun i => y i.1 * w i.2) a b =
      applyChoi A x y a.1 b.1 * applyChoi B z w a.2 b.2 := by
  have hstar : star (fun (i : ι × ι') => y i.1 * w i.2) =
      fun i => star y i.1 * star w i.2 := by
    funext i
    simp
  simp only [applyChoi, hstar, Fintype.sum_prod_type, contract_tensor, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

end NptWerner8
