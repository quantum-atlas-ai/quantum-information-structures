module

public import QuantumInformationStructures.AbsolutePptSpectrum.BoundarySegment
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!

# One separable representative of the outer kernel endpoint

The normalized `H₁`-kernel segment at `t = 1/21` has spectrum six copies of
`1/7` and three copies of `1/21`. On `ℚ⁹` indexed by `i + 3j`, the flip matrix
acts by `|ij⟩ ↦ |ji⟩`. The rational matrix `(2/21) I + (1/21) F` takes the
value `1/7` on the listed symmetric vectors and `1/21` on the listed
antisymmetric vectors. Its partial transpose has quadratic form
`(2/21) ∑ vᵢ² + (1/21) (v₀₀ + v₁₁ + v₂₂)²`.

The uniform mixture of nine computational product states and twelve
mutually-unbiased `|v⟩⊗|v⟩` states is checked in
the accompanying Hildebrand certificate computation.
That identity shows this one matrix is separable. It does not quantify over
all unitaries, and it is not an entanglement witness.
-/

@[expose] public section

namespace QuantumInformationStructures.AbsolutePptSpectrum

open Matrix

/-- Swap the two qutrit factors in the computational basis `i + 3j`. -/
def swapIdx : Fin 9 → Fin 9
  | 0 => 0
  | 1 => 3
  | 2 => 6
  | 3 => 1
  | 4 => 4
  | 5 => 7
  | 6 => 2
  | 7 => 5
  | 8 => 8

theorem swapIdx_involutive (j : Fin 9) : swapIdx (swapIdx j) = j := by
  fin_cases j <;> rfl

theorem swapIdx_injective {i j : Fin 9} (h : swapIdx i = swapIdx j) : i = j := by
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact absurd h (by decide)

/-- Flip matrix, `(F v)ᵢ = v_{swap i}`. -/
def flip9 : Matrix (Fin 9) (Fin 9) ℚ :=
  fun i j => if i = swapIdx j then 1 else 0

theorem flip9_mulVec (v : Fin 9 → ℚ) (i : Fin 9) : (flip9 *ᵥ v) i = v (swapIdx i) := by
  simp only [Matrix.mulVec, dotProduct, flip9]
  calc
    ∑ j : Fin 9, (if i = swapIdx j then (1 : ℚ) else 0) * v j =
        (if i = swapIdx (swapIdx i) then (1 : ℚ) else 0) * v (swapIdx i) := by
      apply Finset.sum_eq_single (swapIdx i)
      · intro j _ hj
        have hne : i ≠ swapIdx j := by
          intro hij
          have hswap : swapIdx i = j := by
            rw [hij]
            exact swapIdx_involutive j
          exact hj hswap.symm
        simp [hne]
      · intro hmiss
        exact absurd (Finset.mem_univ (swapIdx i)) hmiss
    _ = v (swapIdx i) := by
      rw [swapIdx_involutive i]
      simp

theorem flip9_sq : flip9 * flip9 = 1 := by
  ext i j
  have hentry : (flip9 * flip9) i j = (flip9 *ᵥ fun k => flip9 k j) i := by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [hentry, flip9_mulVec]
  by_cases hij : i = j
  · subst hij
    simp [flip9]
  · have hne : swapIdx i ≠ swapIdx j := fun hs => hij (swapIdx_injective hs)
    simp [flip9, hij, hne]

/-- Representative `(2/21) I + (1/21) F`. -/
def outerRho : Matrix (Fin 9) (Fin 9) ℚ :=
  (2 / 21) • (1 : Matrix (Fin 9) (Fin 9) ℚ) + (1 / 21) • flip9

theorem outerRho_plus {v : Fin 9 → ℚ} (hv : flip9 *ᵥ v = v) :
    outerRho *ᵥ v = (1 / 7) • v := by
  rw [outerRho, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, hv,
    Matrix.one_mulVec]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply]
  ring

theorem outerRho_minus {v : Fin 9 → ℚ} (hv : flip9 *ᵥ v = -v) :
    outerRho *ᵥ v = (1 / 21) • v := by
  rw [outerRho, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, hv,
    Matrix.one_mulVec]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply]
  ring

def sym00 : Fin 9 → ℚ := ![1, 0, 0, 0, 0, 0, 0, 0, 0]

def sym11 : Fin 9 → ℚ := ![0, 0, 0, 0, 1, 0, 0, 0, 0]

def sym22 : Fin 9 → ℚ := ![0, 0, 0, 0, 0, 0, 0, 0, 1]

def sym01 : Fin 9 → ℚ := ![0, 1, 0, 1, 0, 0, 0, 0, 0]

def sym02 : Fin 9 → ℚ := ![0, 0, 1, 0, 0, 0, 1, 0, 0]

def sym12 : Fin 9 → ℚ := ![0, 0, 0, 0, 0, 1, 0, 1, 0]

def anti01 : Fin 9 → ℚ := ![0, 1, 0, -1, 0, 0, 0, 0, 0]

def anti02 : Fin 9 → ℚ := ![0, 0, 1, 0, 0, 0, -1, 0, 0]

def anti12 : Fin 9 → ℚ := ![0, 0, 0, 0, 0, 1, 0, -1, 0]

theorem outer_flip_action :
    flip9 *ᵥ sym00 = sym00 ∧ flip9 *ᵥ sym11 = sym11 ∧ flip9 *ᵥ sym22 = sym22 ∧
      flip9 *ᵥ sym01 = sym01 ∧ flip9 *ᵥ sym02 = sym02 ∧ flip9 *ᵥ sym12 = sym12 ∧
      flip9 *ᵥ anti01 = -anti01 ∧ flip9 *ᵥ anti02 = -anti02 ∧
      flip9 *ᵥ anti12 = -anti12 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    ext i
    rw [flip9_mulVec]
    fin_cases i <;> rfl

theorem outer_endpoint_match :
    segmentSpectrum (1 / 21) 0 = 1 / 7 ∧ segmentSpectrum (1 / 21) 1 = 1 / 7 ∧
      segmentSpectrum (1 / 21) 5 = 1 / 7 ∧ segmentSpectrum (1 / 21) 6 = 1 / 21 ∧
      segmentSpectrum (1 / 21) 8 = 1 / 21 := by
  simp [segmentSpectrum, segmentTail]
  norm_num

/-- Partial transpose of `F` in the same basis: `|Ω⟩⟨Ω|` on the diagonal pairs. -/
def ptFlip : Matrix (Fin 9) (Fin 9) ℚ :=
  fun i j =>
    if (i = 0 ∨ i = 4 ∨ i = 8) ∧ (j = 0 ∨ j = 4 ∨ j = 8) then 1 else 0

theorem ptFlip_mulVec (v : Fin 9 → ℚ) (i : Fin 9) :
    (ptFlip *ᵥ v) i = if i = 0 ∨ i = 4 ∨ i = 8 then v 0 + v 4 + v 8 else 0 := by
  fin_cases i <;>
    simp [ptFlip, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;>
    ring

theorem ptFlip_quad (v : Fin 9 → ℚ) :
    v ⬝ᵥ ptFlip *ᵥ v = (v 0 + v 4 + v 8) ^ 2 := by
  have h0 : (ptFlip *ᵥ v) 0 = v 0 + v 4 + v 8 := by
    rw [ptFlip_mulVec]
    simp
  have h1 : (ptFlip *ᵥ v) 1 = 0 := by
    rw [ptFlip_mulVec]
    simp
  have h2 : (ptFlip *ᵥ v) 2 = 0 := by
    rw [ptFlip_mulVec]
    simp
  have h3 : (ptFlip *ᵥ v) 3 = 0 := by
    rw [ptFlip_mulVec]
    simp
  have h4 : (ptFlip *ᵥ v) 4 = v 0 + v 4 + v 8 := by
    rw [ptFlip_mulVec]
    simp
  have h5 : (ptFlip *ᵥ v) 5 = 0 := by
    rw [ptFlip_mulVec]
    simp
  have h6 : (ptFlip *ᵥ v) 6 = 0 := by
    rw [ptFlip_mulVec]
    simp
  have h7 : (ptFlip *ᵥ v) 7 = 0 := by
    rw [ptFlip_mulVec]
    simp
  have h8 : (ptFlip *ᵥ v) 8 = v 0 + v 4 + v 8 := by
    rw [ptFlip_mulVec]
    simp
  rw [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_eight]
  change v 0 * (ptFlip *ᵥ v) 0 +
      (v 1 * (ptFlip *ᵥ v) 1 + v 2 * (ptFlip *ᵥ v) 2 + v 3 * (ptFlip *ᵥ v) 3 +
        v 4 * (ptFlip *ᵥ v) 4 + v 5 * (ptFlip *ᵥ v) 5 + v 6 * (ptFlip *ᵥ v) 6 +
        v 7 * (ptFlip *ᵥ v) 7 + v 8 * (ptFlip *ᵥ v) 8) = _
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8]
  ring

def outerPt : Matrix (Fin 9) (Fin 9) ℚ :=
  fun i j => (2 / 21) * (if i = j then 1 else 0) + (1 / 21) * ptFlip i j

theorem outerPt_quad (v : Fin 9 → ℚ) :
    v ⬝ᵥ outerPt *ᵥ v =
      (2 / 21) * (∑ i : Fin 9, v i ^ 2) + (1 / 21) * (v 0 + v 4 + v 8) ^ 2 := by
  have hcoord (i : Fin 9) :
      (outerPt *ᵥ v) i = (2 / 21) * v i + (1 / 21) * (ptFlip *ᵥ v) i := by
    simp only [Matrix.mulVec, dotProduct, outerPt]
    have hterm (j : Fin 9) :
        ((2 / 21) * (if i = j then (1 : ℚ) else 0) + (1 / 21) * ptFlip i j) * v j =
          (2 / 21) * ((if i = j then (1 : ℚ) else 0) * v j) +
            (1 / 21) * (ptFlip i j * v j) := by
      ring
    simp_rw [hterm, Finset.sum_add_distrib]
    have hdiag : ∑ j : Fin 9, (2 / 21) * ((if i = j then (1 : ℚ) else 0) * v j) =
        (2 / 21) * v i := by
      rw [← Finset.mul_sum]
      have hsingle : ∑ j : Fin 9, (if i = j then (1 : ℚ) else 0) * v j = v i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj
          simp [show i ≠ j from hj.symm]
        · intro hmiss
          exact absurd (Finset.mem_univ i) hmiss
      rw [hsingle]
    have hpt : ∑ j : Fin 9, (1 / 21) * (ptFlip i j * v j) =
        (1 / 21) * (ptFlip *ᵥ v) i := by
      rw [← Finset.mul_sum]
      simp [Matrix.mulVec, dotProduct]
    rw [hdiag, hpt]
    simp [Matrix.mulVec, dotProduct]
  simp only [dotProduct]
  have hlin : ∑ i : Fin 9, v i * (outerPt *ᵥ v) i =
      ∑ i : Fin 9, v i * ((2 / 21) * v i + (1 / 21) * (ptFlip *ᵥ v) i) := by
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [hcoord i]
  rw [hlin]
  have hsplit : ∑ i : Fin 9,
      v i * ((2 / 21) * v i + (1 / 21) * (ptFlip *ᵥ v) i) =
      ∑ i : Fin 9, (2 / 21) * (v i * v i) +
        ∑ i : Fin 9, (1 / 21) * (v i * (ptFlip *ᵥ v) i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    ring
  rw [hsplit]
  have hA : ∑ i : Fin 9, (2 / 21) * (v i * v i) = (2 / 21) * ∑ i : Fin 9, v i ^ 2 := by
    rw [← Finset.mul_sum]
    refine congrArg (fun t : ℚ => (2 / 21) * t) ?_
    refine Finset.sum_congr rfl ?_
    intro i _
    ring
  have hB : ∑ i : Fin 9, (1 / 21) * (v i * (ptFlip *ᵥ v) i) =
      (1 / 21) * (v 0 + v 4 + v 8) ^ 2 := by
    rw [← Finset.mul_sum]
    have hdot : ∑ i : Fin 9, v i * (ptFlip *ᵥ v) i = v ⬝ᵥ ptFlip *ᵥ v := by
      simp [dotProduct]
    rw [hdot, ptFlip_quad]
  rw [hA, hB]

theorem outerPt_nonneg (v : Fin 9 → ℚ) : 0 ≤ v ⬝ᵥ outerPt *ᵥ v := by
  rw [outerPt_quad]
  have hsum : 0 ≤ ∑ i : Fin 9, v i ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact add_nonneg (mul_nonneg (by norm_num) hsum)
    (mul_nonneg (by norm_num) (sq_nonneg _))

end QuantumInformationStructures.AbsolutePptSpectrum
