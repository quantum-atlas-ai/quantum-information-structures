module

public import QuantumInformationStructures.StrongEntropyDecomposition.Counterexample.MatrixLog

/-! Four-qubit states and their partial traces. The matrix indices put D first, followed by
A, B, C. Each constituent index is `Fin 2`. -/

@[expose] public section

set_option autoImplicit false

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator ComplexOrder

namespace QuantumInformationStructures.StrongEntropyDecomposition.Counterexample

noncomputable section

abbrev ABC := Bit × Bit × Bit
abbrev AC := Bit × Bit
abbrev ABCD := Bit × ABC
abbrev ACD := Bit × AC
abbrev AD := Bit × Bit
abbrev CD := Bit × Bit

def jointABC (k : ABC) : Block := joint k.1 k.2.2

def jointAC (k : AC) : Block := joint k.1 k.2

def refs {K : Type*} [DecidableEq K] (p : K → Block) (s t : ℝ) : Mat (Bit × K) :=
  Matrix.blockDiagonal fun k => s • sym (p k).a (p k).b (t*(p k).x)

def weight (p : Block) (d : Bit) : ℝ := ![q*p.a, (1-q)*p.b] d

def inputs {K : Type*} [DecidableEq K] (p : K → Block) (s : ℝ) : Mat (Bit × K) :=
  Matrix.diagonal fun i => (2*s * weight (p i.2) i.1 : ℝ)

def sigma (t : ℝ) : Mat ABCD := refs jointABC (1/4) t
def rho : Mat ABCD := inputs jointABC (1/4)

def partialB (P : Mat ABCD) : Mat ACD :=
  fun i j => ∑ b : Bit, P (i.1,i.2.1,b,i.2.2) (j.1,j.2.1,b,j.2.2)

def partialC (P : Mat ACD) : Mat AD :=
  fun i j => ∑ c : Bit, P (i.1,i.2,c) (j.1,j.2,c)

def partialA (P : Mat ACD) : Mat CD :=
  fun i j => ∑ a : Bit, P (i.1,a,i.2) (j.1,a,j.2)

def partialAD_A (P : Mat AD) : Mat Bit :=
  fun i j => ∑ a : Bit, P (i,a) (j,a)

def refD : Mat Bit := Matrix.diagonal fun _ => (1/2 : ℝ)
def inputD : Mat Bit := Matrix.diagonal fun d => (![q, 1-q] d : ℝ)

def Good (p : Block) (t : ℝ) : Prop :=
  0 < p.a ∧ 0 < p.b ∧ p.a ≠ p.b ∧ (t*p.x)^2 < p.a*p.b

/-- The joint blocks are positive definite throughout the chosen parameter interval. -/
theorem joint_good {t : ℝ} (ht : |t| ≤ 1/256) (a c : Bit) :
    Good (joint a c) t := by
  have ht₂ : t^2 ≤ (1/256 : ℝ)^2 := by
    exact sq_le_sq.mpr (by rwa [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/256)])
  fin_cases a <;> fin_cases c <;> norm_num [Good, joint, mul_pow] <;> nlinarith only [ht₂]

/-- The partial traces retain positive definite two-dimensional blocks. -/
theorem marginal_good {t : ℝ} (ht : |t| ≤ 1/256) (a : Bit) :
    Good (marginal a) t := by
  have ht₂ : t^2 ≤ (1/256 : ℝ)^2 := by
    exact sq_le_sq.mpr (by rwa [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/256)])
  fin_cases a <;> norm_num [Good, marginal, mul_pow] <;> nlinarith only [ht₂]

/-- The full reference operator is positive definite if each block is. -/
theorem refs_posDef {K : Type*} [Fintype K] [DecidableEq K] {p : K → Block} {s t : ℝ}
    (hs : 0 < s) (hg : ∀ k, Good (p k) t) : (refs p s t).PosDef := by
  apply positive_blockDiagonal
  · intro k
    exact (sym_hermitian _ _ _).smul (show IsSelfAdjoint s from rfl)
  · intro k l v hv he
    rw [Matrix.smul_mulVec] at he
    have huv : sym (p k).a (p k).b (t*(p k).x) *ᵥ v = (l/s) • v := by
      calc
        _ = s⁻¹ • (s • (sym (p k).a (p k).b (t*(p k).x) *ᵥ v)) := by
          simp [smul_smul, hs.ne']
        _ = _ := by rw [he, smul_smul, div_eq_mul_inv, mul_comm]
    rcases hg k with ⟨ha,hb,hab,hd⟩
    have hr := eig_pos ha hb hab hd
    exact (div_pos_iff_of_pos_right hs).mp ((eigenvalue_sym hab hv huv).elim
      (fun e => e.symm ▸ hr.1) (fun e => e.symm ▸ hr.2))

/-- The four-qubit reference is positive definite. -/
theorem sigma_posDef {t : ℝ} (ht : |t| ≤ 1/256) : (sigma t).PosDef :=
  refs_posDef (by norm_num) fun k => joint_good ht k.1 k.2.2

/-- The reference spectrum is strictly above 7/32768 throughout the parameter interval. -/
theorem sigma_uniform_floor {t : ℝ} (ht : |t| ≤ 1/256) :
    (sigma t - (7/32768 : ℝ) • (1 : Mat ABCD)).PosDef := by
  let shifted (k : ABC) : Block :=
    ⟨(jointABC k).a - 7/8192, (jointABC k).b - 7/8192, (jointABC k).x⟩
  have ht₂ : t^2 ≤ (1/256 : ℝ)^2 := by
    exact sq_le_sq.mpr (by rwa [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/256)])
  have hg (k : ABC) : Good (shifted k) t := by
    obtain ⟨a,b,c⟩ := k
    fin_cases a <;> fin_cases c <;> norm_num [Good, shifted, jointABC, joint, mul_pow] <;>
      nlinarith only [ht₂]
  have he : refs shifted (1/4) t = sigma t - (7/32768 : ℝ) • (1 : Mat ABCD) := by
    ext ⟨d,k⟩ ⟨e,l⟩
    by_cases hk : k = l
    · subst l
      fin_cases d <;> fin_cases e <;>
        simp [refs, sigma, shifted, Matrix.blockDiagonal_apply, sym, Complex.real_smul]
      all_goals ring
    · simp [refs, sigma, Matrix.blockDiagonal_apply, hk]
  rw [← he]
  exact refs_posDef (by norm_num) hg

/-- The input state has positive diagonal entries. -/
theorem rho_posDef : rho.PosDef := by
  apply Matrix.posDef_diagonal_iff.mpr
  rintro ⟨d,a,b,c⟩
  fin_cases d <;> fin_cases a <;> fin_cases c <;>
    norm_num [rho, inputs, weight, jointABC, joint, q, Complex.pos_iff]

/-- The full reference state has trace one. -/
theorem sigma_trace (t : ℝ) : (sigma t).trace = 1 := by
  norm_num [sigma, refs, Matrix.trace_blockDiagonal, Matrix.trace, Fintype.sum_prod_type,
    Fin.sum_univ_two, jointABC, joint, sym, RCLike.real_smul_eq_coe_smul]

/-- The input state has trace one. -/
theorem rho_trace : rho.trace = 1 := by
  norm_num [rho, inputs, weight, Matrix.trace_diagonal, Fintype.sum_prod_type,
    Fin.sum_univ_two, jointABC, joint, q]

/-- Tracing B gives the four joint reference blocks at scale one half. -/
theorem partialB_sigma (t : ℝ) : partialB (sigma t) = refs jointAC (1/2) t := by
  ext ⟨d,a,c⟩ ⟨d',a',c'⟩
  simp only [partialB, sigma, refs, Matrix.blockDiagonal_apply, Prod.mk.injEq, true_and,
    jointABC, jointAC, Fin.sum_univ_two]
  split <;> simp_all [Matrix.smul_apply]
  ring

/-- Tracing B gives the four joint input blocks with the same conditional weights. -/
theorem partialB_rho : partialB rho = inputs jointAC (1/2) := by
  ext ⟨d,a,c⟩ ⟨d',a',c'⟩
  simp only [partialB, rho, inputs, Matrix.diagonal_apply, Prod.mk.injEq, true_and,
    jointABC, jointAC, Fin.sum_univ_two]
  split <;> push_cast <;> simp_all
  ring

/-- Row sums of the reference blocks give AD. -/
theorem partialC_refs (t : ℝ) :
    partialC (refs jointAC (1/2) t) = refs marginal (1/2) t := by
  ext ⟨d,a⟩ ⟨d',a'⟩
  simp only [partialC, refs, Matrix.blockDiagonal_apply, Prod.mk.injEq, and_true,
    jointAC, Fin.sum_univ_two]
  split
  · subst a'
    fin_cases a <;> fin_cases d <;> fin_cases d' <;>
      norm_num [joint, marginal, sym, Matrix.smul_apply, RCLike.real_smul_eq_coe_smul] <;> ring
  · simp_all

/-- Column sums of the reference blocks give CD. -/
theorem partialA_refs (t : ℝ) :
    partialA (refs jointAC (1/2) t) = refs marginal (1/2) t := by
  ext ⟨d,c⟩ ⟨d',c'⟩
  simp only [partialA, refs, Matrix.blockDiagonal_apply, Prod.mk.injEq, true_and,
    jointAC, Fin.sum_univ_two]
  split
  · subst c'
    fin_cases c <;> fin_cases d <;> fin_cases d' <;>
      norm_num [joint, marginal, sym, Matrix.smul_apply, RCLike.real_smul_eq_coe_smul] <;> ring
  · simp_all

/-- Row sums of the input blocks give AD. -/
theorem partialC_inputs :
    partialC (inputs jointAC (1/2)) = inputs marginal (1/2) := by
  ext ⟨d,a⟩ ⟨d',a'⟩
  simp only [partialC, inputs, Matrix.diagonal_apply, Prod.mk.injEq, and_true,
    jointAC, Fin.sum_univ_two]
  split
  · obtain ⟨rfl,rfl⟩ := ‹d = d' ∧ a = a'›
    fin_cases a <;> fin_cases d <;> norm_num [joint, marginal, weight, q]
  · simp_all

/-- Column sums of the input blocks give CD. -/
theorem partialA_inputs :
    partialA (inputs jointAC (1/2)) = inputs marginal (1/2) := by
  ext ⟨d,c⟩ ⟨d',c'⟩
  simp only [partialA, inputs, Matrix.diagonal_apply, Prod.mk.injEq, true_and,
    jointAC, Fin.sum_univ_two]
  split
  · obtain ⟨rfl,rfl⟩ := ‹d = d' ∧ c = c'›
    fin_cases c <;> fin_cases d <;> norm_num [joint, marginal, weight, q]
  · simp_all

/-- The reference on the conditioning qubit is maximally mixed. -/
theorem partialAD_A_refs (t : ℝ) : partialAD_A (refs marginal (1/2) t) = refD := by
  ext d d'
  fin_cases d <;> fin_cases d' <;>
    norm_num [partialAD_A, refs, refD, marginal, sym, Matrix.diagonal_apply,
      Matrix.blockDiagonal_apply, Matrix.smul_apply, Fin.sum_univ_two,
      RCLike.real_smul_eq_coe_smul]

/-- The input on the conditioning qubit carries weights q and 1-q. -/
theorem partialAD_A_inputs : partialAD_A (inputs marginal (1/2)) = inputD := by
  ext d d'
  fin_cases d <;> fin_cases d' <;>
    norm_num [partialAD_A, inputs, inputD, marginal, weight, q, Matrix.diagonal_apply,
      Fin.sum_univ_two]

/-- The full input and reference do not commute at a positive parameter. -/
theorem noncommuting {t : ℝ} (ht : 0 < t) : rho * sigma t ≠ sigma t * rho := by
  intro he
  have h := congrArg (fun P : Mat ABCD => (P (0,0,0,0) (1,0,0,0)).re) he
  norm_num [rho, inputs, sigma, refs, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.blockDiagonal_apply, sym, jointABC, joint, weight, q, Matrix.smul_apply,
    RCLike.real_smul_eq_coe_smul, Complex.mul_re] at h
  linarith

end

end QuantumInformationStructures.StrongEntropyDecomposition.Counterexample
