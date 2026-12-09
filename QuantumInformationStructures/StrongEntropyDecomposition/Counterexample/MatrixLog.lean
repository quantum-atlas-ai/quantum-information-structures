module

public import QuantumInformationStructures.StrongEntropyDecomposition.Counterexample.Coefficients
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic

/-! Exact spectral logarithms of the complex matrices used in the example. -/

@[expose] public section

set_option autoImplicit false

open Matrix Unitary
open scoped BigOperators Matrix.Norms.L2Operator ComplexOrder

namespace QuantumInformationStructures.StrongEntropyDecomposition.Counterexample

noncomputable section

abbrev Mat (I : Type*) := Matrix I I ℂ

def sym (a b z : ℝ) : Mat Bit := !![a, z; z, b]

def logSym (a b z : ℝ) : Mat Bit :=
  let A := eigA a b (z^2)
  let c := dividedLog a b (z^2)
  (Real.log A - c*A) • (1 : Mat Bit) + c • sym a b z

/-- A real symmetric block is Hermitian over the complex scalars. -/
theorem sym_hermitian (a b z : ℝ) : (sym a b z).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sym, Matrix.conjTranspose_apply]

/-- The closed-form logarithm acts by the scalar logarithm on each eigenvector. -/
def LogAction {I : Type*} [Fintype I] (P S : Mat I) : Prop :=
  ∀ (l : ℝ) (v : I → ℂ), P *ᵥ v = l • v → S *ᵥ v = Real.log l • v

/-- A matrix with the logarithmic action on eigenvectors is the functional-calculus log. -/
theorem cfcLog_of_action {I : Type*} [Fintype I] [DecidableEq I] {P S : Mat I}
    (hP : P.IsHermitian) (hS : LogAction P S) : CFC.log P = S := by
  apply Matrix.toEuclideanLin.injective
  apply hP.eigenvectorBasis.toBasis.ext
  intro i
  apply PiLp.ext
  intro k
  simp only [Matrix.toLpLin_apply, OrthonormalBasis.coe_toBasis]
  apply congrFun
  rw [hS _ _ (hP.mulVec_eigenvectorBasis i), CFC.log, hP.cfc_eq, Matrix.IsHermitian.cfc,
    Unitary.conjStarAlgAut_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    hP.star_eigenvectorUnitary_mulVec, Matrix.diagonal_mulVec_single, mul_one]
  simp only [Function.comp_apply]
  rw [← hP.eigenvectorUnitary_mulVec i, ← Matrix.mulVec_smul]
  congr 1
  ext j
  by_cases hj : j = i
  · subst j
    simp
  · simp [Pi.single_eq_of_ne hj]

/-- The two algebraic roots have sum equal to the trace and product equal to the determinant. -/
theorem eig_identities {a b z : ℝ} (hab : a ≠ b) :
    eigA a b (z^2) + eigB a b (z^2) = a+b ∧
    eigA a b (z^2) * eigB a b (z^2) = a*b-z^2 ∧
    eigB a b (z^2) ≠ eigA a b (z^2) := by
  have hd : b-a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hu : 0 < 1 + 4 * z^2/(b-a)^2 := by positivity
  have hs : gap a b (z^2)^2 = (b-a)^2 + 4*z^2 := by
    rw [gap, mul_pow, Real.sq_sqrt hu.le]
    field_simp [hd]
  refine ⟨by unfold eigA eigB; ring, ?_, ?_⟩
  · unfold eigA eigB
    nlinarith only [hs]
  · apply sub_ne_zero.mp
    have hgap : eigB a b (z^2) - eigA a b (z^2) = gap a b (z^2) := by
      unfold eigA eigB
      ring
    rw [hgap, gap]
    exact mul_ne_zero hd (Real.sqrt_pos.mpr hu).ne'

/-- Every real eigenvalue on a nonzero vector is one of the explicit roots. -/
theorem eigenvalue_sym {a b z l : ℝ} {v : Bit → ℂ}
    (hab : a ≠ b) (hv : v ≠ 0) (he : sym a b z *ᵥ v = l • v) :
    l = eigA a b (z^2) ∨ l = eigB a b (z^2) := by
  have hz : (sym a b z - l • (1 : Mat Bit)) *ᵥ v = 0 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, he, sub_self]
  have hd := Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, hz⟩
  have hd' : (a-l)*(b-l)-z^2 = 0 := by
    have he' := congrArg Complex.re hd
    simpa [Matrix.det_fin_two, sym, Matrix.one_apply, RCLike.real_smul_eq_coe_smul,
      Complex.mul_re, pow_two] using he'
  rcases eig_identities (z := z) hab with ⟨hadd, hmul, _⟩
  have hp : (l - eigA a b (z^2)) * (l - eigB a b (z^2)) = 0 := by
    calc
      _ = l^2 - l * (eigA a b (z^2) + eigB a b (z^2)) +
          eigA a b (z^2) * eigB a b (z^2) := by ring
      _ = 0 := by rw [hadd, hmul]; nlinarith only [hd']
  exact (mul_eq_zero.mp hp).imp sub_eq_zero.mp sub_eq_zero.mp

/-- A positive first diagonal entry and positive determinant certify both roots. -/
theorem eig_pos {a b z : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hdet : z^2 < a*b) :
    0 < eigA a b (z^2) ∧ 0 < eigB a b (z^2) := by
  rcases eig_identities (z := z) hab with ⟨hadd, hmul, _⟩
  rcases mul_pos_iff.mp (show 0 < eigA a b (z^2) * eigB a b (z^2) by linarith) with h | h
  · exact h
  · exfalso
    linarith [h.1, h.2]

/-- The interpolating affine function is exactly the logarithm on the two roots. -/
theorem logSym_action {a b z : ℝ} (hab : a ≠ b) : LogAction (sym a b z) (logSym a b z) := by
  let A := eigA a b (z^2)
  let B := eigB a b (z^2)
  let c := dividedLog a b (z^2)
  have hBA : B ≠ A := (eig_identities (z := z) hab).2.2
  have he : Real.log A + c * (B-A) = Real.log B := by
    change Real.log A + ((Real.log B - Real.log A)/(B-A)) * (B-A) = Real.log B
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hBA)]
    ring
  intro l v hv
  by_cases h0 : v = 0
  · simp [h0]
  have hv' := eigenvalue_sym hab h0 hv
  rw [logSym, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    hv, smul_smul, ← add_smul]
  change (Real.log A - c*A + c*l) • v = Real.log l • v
  congr 1
  rcases hv' with hA | hB
  · change l = A at hA
    rw [hA]
    ring
  · change l = B at hB
    rw [hB, ← he]
    ring

/-- Scaling a block adds the logarithm of the scalar to its spectral logarithm. -/
theorem scaledLog_action {s a b z : ℝ} (hs : 0 < s) (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) (hdet : z^2 < a*b) :
    LogAction (s • sym a b z) (Real.log s • (1 : Mat Bit) + logSym a b z) := by
  intro l v hv
  by_cases hv0 : v = 0
  · simp [hv0]
  have huv : sym a b z *ᵥ v = (l/s) • v := by
    rw [Matrix.smul_mulVec] at hv
    calc
      _ = s⁻¹ • (s • (sym a b z *ᵥ v)) := by simp [smul_smul, hs.ne']
      _ = _ := by rw [hv, smul_smul, div_eq_mul_inv, mul_comm]
  have hp : 0 < l/s := by
    rcases eigenvalue_sym hab hv0 huv with he | he
    · rw [he]
      exact (eig_pos ha hb hab hdet).1
    · rw [he]
      exact (eig_pos ha hb hab hdet).2
  have hl : s * (l / s) = l := by field_simp
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, logSym_action hab _ _ huv,
    ← add_smul, ← Real.log_mul hs.ne' hp.ne', hl]

/-- Applying a block diagonal matrix restricts to applying one block. -/
theorem blockDiagonal_mulVec_apply {I K : Type*} [Fintype I] [Fintype K] [DecidableEq K]
    (P : K → Mat I) (v : I × K → ℂ) (i : I) (k : K) :
    (Matrix.blockDiagonal P *ᵥ v) (i,k) = (P k *ᵥ fun j => v (j,k)) i := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.blockDiagonal_apply, ite_mul,
    Finset.sum_ite_eq]

/-- Functional calculus on a direct sum applies the spectral logarithm to its blocks. -/
theorem cfcLog_blockDiagonal {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    {P S : K → Mat I} (hP : ∀ k, (P k).IsHermitian)
    (hS : ∀ k, LogAction (P k) (S k)) :
    CFC.log (Matrix.blockDiagonal P) = Matrix.blockDiagonal S := by
  apply cfcLog_of_action (Matrix.isHermitian_blockDiagonal_iff.mpr hP)
  intro l v hv
  ext ⟨i,k⟩
  rw [blockDiagonal_mulVec_apply]
  apply congrFun (hS k l (fun j => v (j,k)) ?_) i
  ext j
  exact (blockDiagonal_mulVec_apply P v j k).symm.trans (congrFun hv (j,k))

/-- The logarithm of a real diagonal matrix is entrywise on its diagonal. -/
theorem cfcLog_diagonal {I : Type*} [Fintype I] [DecidableEq I] (p : I → ℝ) :
    CFC.log (Matrix.diagonal fun i => (p i : ℂ)) =
      Matrix.diagonal fun i => (Real.log (p i) : ℂ) := by
  apply cfcLog_of_action
  · simp [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
  · intro l v hv
    ext i
    have hi := congrFun hv i
    rw [Matrix.mulVec_diagonal] at hi ⊢
    by_cases h0 : v i = 0
    · simp [h0]
    have he : (p i : ℂ) = (l : ℂ) := by
      apply mul_right_cancel₀ h0
      simpa [RCLike.real_smul_eq_coe_smul] using hi
    have hre : p i = l := Complex.ofReal_injective he
    simp [hre]

/-- Blockwise positive eigenvalues imply positivity of the full complex matrix. -/
theorem positive_blockDiagonal {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K] {P : K → Mat I}
    (hP : ∀ k, (P k).IsHermitian)
    (h : ∀ k l (v : I → ℂ), v ≠ 0 → P k *ᵥ v = (l : ℝ) • v → 0 < l) :
    (Matrix.blockDiagonal P).PosDef := by
  have hm := Matrix.isHermitian_blockDiagonal_iff.mpr hP
  refine hm.posDef_iff_eigenvalues_pos.mpr fun i => ?_
  have hi := hm.mulVec_eigenvectorBasis i
  let v : I × K → ℂ := ⇑(hm.eigenvectorBasis i)
  have hv : v ≠ 0 := by
    intro e
    apply hm.eigenvectorBasis.orthonormal.ne_zero i
    exact PiLp.ext fun j => congrFun e j
  have hk : ∃ k : K, (fun j => v (j,k)) ≠ 0 := by
    by_contra! hh
    apply hv
    funext ⟨j,k⟩
    exact congrFun (hh k) j
  obtain ⟨k,hk⟩ := hk
  apply h k _ _ hk
  ext j
  exact (blockDiagonal_mulVec_apply P v j k).symm.trans (congrFun hi (j,k))

end

end QuantumInformationStructures.StrongEntropyDecomposition.Counterexample
