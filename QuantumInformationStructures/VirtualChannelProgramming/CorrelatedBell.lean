module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!

# Two-copy classically correlated Bell programs

Problem statement: two-copy classically correlated Bell programs.
Primary source: Jing–Guo–Yao–Wang, arXiv:2609.01419v1, Discussion (the open
question on correlated program memories) and the exact virtual-programming model
of Section “Exact virtual programming”.

This module certifies one explicit finite-copy family. It does not claim a
general correlated-memory improvement, and it does not re-prove the product-Choi
overheads `ν₁` or `ν_k`.

Access model used here, matching the problem statement:

* dimension `d = 2`, copy count `n = 2`, program register `(ℂ²)⊗⁴`;
* the input `τ` is target-independent, and each program is obtained by two calls
  of the unknown channel on the two output legs;
* the retriever is an arbitrary target-independent real estimator of one fixed
  output observable, hence a function of the program matrix alone;
* signed quasiprobability weights are allowed, but they still induce such a
  function, so they cannot separate identical program states;
* physical heralded retrieval is not identified with this signed estimator.

The family collides on `id` and `Ad_Z`. For the signal `|+\rangle\langle+|` and the
observable `X`, the two true expectations are `1` and `-1`, so every common
estimator has minimax absolute bias at least `1`. The constant estimator `0`
meets this bound. Exact unbiased virtual programming of this pair is therefore
impossible from the family. The identity member is not a Kronecker product, and
the product of the two unnormalized Choi matrices does separate `id` from `Ad_Z`.
-/

set_option autoImplicit false

@[expose] public section

namespace QuantumInformationStructures.VirtualChannelProgramming

/-- One qubit pair, ordered as input leg then output leg. -/
abbrev Pair := Fin 2 × Fin 2

/-- Two qubit pairs: the `n = 2` program register. -/
abbrev Prog := Pair × Pair

/-- Unnormalized vector `√2 |Φ⁺⟩ = |00⟩ + |11⟩`. -/
def phiPlus : Pair → ℚ
  | (0, 0) => 1
  | (1, 1) => 1
  | _ => 0

/-- Unnormalized vector `√2 |Φ⁻⟩ = |00⟩ - |11⟩`. -/
def phiMinus : Pair → ℚ
  | (0, 0) => 1
  | (1, 1) => -1
  | _ => 0

/-- Diagonal sign of `I ⊗ Z` on a computational-basis vector of one pair. -/
def zSign (p : Pair) : ℚ :=
  if p.2 = 0 then 1 else -1

/-- Action of `I ⊗ Z` on a real vector of one pair. -/
def applyZ (v : Pair → ℚ) : Pair → ℚ :=
  fun p => zSign p * v p

/-- `I ⊗ Z` swaps the two unnormalized Bell vectors. -/
theorem applyZ_phiPlus : applyZ phiPlus = phiMinus := by
  funext p
  rcases p with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp [applyZ, zSign, phiPlus, phiMinus]

/-- `I ⊗ Z` swaps the two unnormalized Bell vectors, in the other direction. -/
theorem applyZ_phiMinus : applyZ phiMinus = phiPlus := by
  funext p
  rcases p with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp [applyZ, zSign, phiPlus, phiMinus]

/-- Product amplitude on the two-pair register. -/
def kronV (v w : Pair → ℚ) : Prog → ℚ
  | (p, q) => v p * w q

/-- Real rank-one operator `|v⟩⟨v|`. -/
def outer {ι : Type*} (v : ι → ℚ) : Matrix ι ι ℚ :=
  fun i j => v i * v j

/-- Action of `(I ⊗ Z) ⊗ (I ⊗ Z)` on a real vector of the two-pair register. -/
def zBoth (v : Prog → ℚ) : Prog → ℚ
  | (p, q) => zSign p * zSign q * v (p, q)

/-- The two-pair `Z` action factors across the two pairs. -/
theorem zBoth_kron (v w : Pair → ℚ) :
    zBoth (kronV v w) = kronV (applyZ v) (applyZ w) := by
  funext x
  rcases x with ⟨p, q⟩
  simp [zBoth, kronV, applyZ]
  ring

/-- Unnormalized classically correlated input
`2|Φ⁺⟩⟨Φ⁺| ⊗ 2|Φ⁺⟩⟨Φ⁺| + 2|Φ⁻⟩⟨Φ⁻| ⊗ 2|Φ⁻⟩⟨Φ⁻|`,
equivalently `8τ` for the normalized state
`τ = ½ |Φ⁺⟩⟨Φ⁺|⊗|Φ⁺⟩⟨Φ⁺| + ½ |Φ⁻⟩⟨Φ⁻|⊗|Φ⁻⟩⟨Φ⁻|`. -/
def tauUnnorm : Matrix Prog Prog ℚ :=
  outer (kronV phiPlus phiPlus) + outer (kronV phiMinus phiMinus)

/-- Image of `tauUnnorm` under `(id ⊗ Ad_Z) ⊗ (id ⊗ Ad_Z)`. -/
def sigmaZUnnorm : Matrix Prog Prog ℚ :=
  outer (zBoth (kronV phiPlus phiPlus)) + outer (zBoth (kronV phiMinus phiMinus))

/-- Two calls of `Ad_Z` leave the correlated Bell mixture unchanged, so the
program states of `id` and `Ad_Z` coincide. -/
theorem sigmaZUnnorm_eq_tauUnnorm : sigmaZUnnorm = tauUnnorm := by
  unfold sigmaZUnnorm tauUnnorm
  rw [zBoth_kron, zBoth_kron, applyZ_phiPlus, applyZ_phiMinus]
  exact add_comm _ _

/-- Entry formula for the correlated mixture. -/
theorem tauUnnorm_apply (p q p' q' : Pair) :
    tauUnnorm (p, q) (p', q') =
      (phiPlus p * phiPlus q) * (phiPlus p' * phiPlus q') +
        (phiMinus p * phiMinus q) * (phiMinus p' * phiMinus q') := by
  simp [tauUnnorm, outer, kronV]

/-- The `(00,00)` diagonal entry of the unnormalized mixture is `2`. -/
theorem tauUnnorm_00_00 :
    tauUnnorm ((0, 0), (0, 0)) ((0, 0), (0, 0)) = 2 := by
  rw [tauUnnorm_apply]
  dsimp [phiPlus, phiMinus]
  norm_num

/-- The coherence between `(00,00)` and `(00,11)` vanishes. -/
theorem tauUnnorm_00_01 :
    tauUnnorm ((0, 0), (0, 0)) ((0, 0), (1, 1)) = 0 := by
  rw [tauUnnorm_apply]
  dsimp [phiPlus, phiMinus]
  norm_num

/-- The corner between `(00,00)` and `(11,11)` equals `2`. -/
theorem tauUnnorm_00_11 :
    tauUnnorm ((0, 0), (0, 0)) ((1, 1), (1, 1)) = 2 := by
  rw [tauUnnorm_apply]
  dsimp [phiPlus, phiMinus]
  norm_num

/-- Kronecker product of two pair operators, written without the general
library abbreviation so the witness stays on `M₂` blocks. -/
def kron (A B : Matrix Pair Pair ℚ) : Matrix Prog Prog ℚ :=
  fun x y => A x.1 y.1 * B x.2 y.2

/-- `tauUnnorm` is not a product operator. The identity member of the family is
therefore a genuinely correlated two-copy state, not `ρ ⊗ ρ`. -/
theorem tauUnnorm_not_kron :
    ∀ A B : Matrix Pair Pair ℚ, kron A B ≠ tauUnnorm := by
  intro A B h
  have h00 : A (0, 0) (0, 0) * B (0, 0) (0, 0) = 2 := by
    have := congr_fun (congr_fun h ((0, 0), (0, 0))) ((0, 0), (0, 0))
    simpa [kron, tauUnnorm_00_00] using this
  have h0c : A (0, 0) (0, 0) * B (0, 0) (1, 1) = 0 := by
    have := congr_fun (congr_fun h ((0, 0), (0, 0))) ((0, 0), (1, 1))
    simpa [kron, tauUnnorm_00_01] using this
  have hCorner : A (0, 0) (1, 1) * B (0, 0) (1, 1) = 2 := by
    have := congr_fun (congr_fun h ((0, 0), (0, 0))) ((1, 1), (1, 1))
    simpa [kron, tauUnnorm_00_11] using this
  have hA : A (0, 0) (0, 0) ≠ 0 := by
    intro hA0
    simp [hA0] at h00
  have hB : B (0, 0) (1, 1) = 0 :=
    (mul_eq_zero.mp h0c).resolve_left hA
  simp [hB] at hCorner

/-- Sum of the sixteen diagonal entries. On `Fin 2 × Fin 2 × Fin 2 × Fin 2`
this is the matrix trace. -/
def programTrace (A : Matrix Prog Prog ℚ) : ℚ :=
  A ((0, 0), (0, 0)) ((0, 0), (0, 0)) +
    A ((0, 0), (0, 1)) ((0, 0), (0, 1)) +
    A ((0, 0), (1, 0)) ((0, 0), (1, 0)) +
    A ((0, 0), (1, 1)) ((0, 0), (1, 1)) +
    A ((0, 1), (0, 0)) ((0, 1), (0, 0)) +
    A ((0, 1), (0, 1)) ((0, 1), (0, 1)) +
    A ((0, 1), (1, 0)) ((0, 1), (1, 0)) +
    A ((0, 1), (1, 1)) ((0, 1), (1, 1)) +
    A ((1, 0), (0, 0)) ((1, 0), (0, 0)) +
    A ((1, 0), (0, 1)) ((1, 0), (0, 1)) +
    A ((1, 0), (1, 0)) ((1, 0), (1, 0)) +
    A ((1, 0), (1, 1)) ((1, 0), (1, 1)) +
    A ((1, 1), (0, 0)) ((1, 1), (0, 0)) +
    A ((1, 1), (0, 1)) ((1, 1), (0, 1)) +
    A ((1, 1), (1, 0)) ((1, 1), (1, 0)) +
    A ((1, 1), (1, 1)) ((1, 1), (1, 1))

/-- The unnormalized mixture has diagonal sum `8`, so dividing by `8` normalizes
it. Positivity is the Bell-mixture definition, not a separate spectral claim. -/
theorem programTrace_tauUnnorm : programTrace tauUnnorm = 8 := by
  unfold programTrace
  simp only [tauUnnorm_apply]
  dsimp [phiPlus, phiMinus]
  norm_num

/-- Pauli `X`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℚ
  | 0, 0 => 0
  | 0, 1 => 1
  | 1, 0 => 1
  | 1, 1 => 0

/-- Pauli `Z`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℚ
  | 0, 0 => 1
  | 0, 1 => 0
  | 1, 0 => 0
  | 1, 1 => -1

/-- Projector `|+\rangle\langle+|`. -/
def plusState : Matrix (Fin 2) (Fin 2) ℚ
  | 0, 0 => 1 / 2
  | 0, 1 => 1 / 2
  | 1, 0 => 1 / 2
  | 1, 1 => 1 / 2

/-- Projector `|-\rangle\langle-|`. -/
def minusState : Matrix (Fin 2) (Fin 2) ℚ
  | 0, 0 => 1 / 2
  | 0, 1 => -(1 / 2)
  | 1, 0 => -(1 / 2)
  | 1, 1 => 1 / 2

/-- Trace of a qubit matrix. -/
def qubitTrace (A : Matrix (Fin 2) (Fin 2) ℚ) : ℚ :=
  A 0 0 + A 1 1

/-- `Tr(X |+\rangle\langle+|) = 1`, the identity-channel expectation. -/
theorem qubitTrace_X_plus : qubitTrace (pauliX * plusState) = 1 := by
  simp [qubitTrace, Matrix.mul_apply, Fin.sum_univ_two, pauliX, plusState]
  norm_num

/-- `Tr(X |-\rangle\langle-|) = -1`, the `Ad_Z` expectation on `|+\rangle`. -/
theorem qubitTrace_X_minus : qubitTrace (pauliX * minusState) = -1 := by
  simp [qubitTrace, Matrix.mul_apply, Fin.sum_univ_two, pauliX, minusState]
  norm_num

/-- `Z |+\rangle\langle+| Z = |-\rangle\langle-|`. -/
theorem adZ_plusState : pauliZ * plusState * pauliZ = minusState := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, pauliZ, plusState, minusState]

/-- Distances from a common estimate `α` to the two true expectations `1` and
`-1` cannot both lie strictly below `1`. Equivalently, the larger absolute bias
is at least `1`. -/
theorem max_bias_ge_one (α : ℚ) : 1 ≤ max |α - 1| |α + 1| := by
  rcases le_total α 0 with hα | hα
  · have hshift : α + (-1) ≤ 0 + (-1) := add_le_add_left hα (-1)
    have hnonpos : α - 1 ≤ 0 := by
      have hA : α + (-1) = α - 1 := by ring
      have hB : (0 : ℚ) + (-1) = -1 := by ring
      rw [hA, hB] at hshift
      exact le_trans hshift (by norm_num)
    have hdist : 1 ≤ 1 - α := by
      have h := add_le_add_left hα (1 - α)
      have hA : α + (1 - α) = 1 := by ring
      have hB : (0 : ℚ) + (1 - α) = 1 - α := by ring
      rw [hA, hB] at h
      exact h
    rw [abs_of_nonpos hnonpos]
    have hrw : -(α - 1) = 1 - α := by ring
    rw [hrw]
    exact le_trans hdist (le_max_left _ _)
  · have hshift : (0 : ℚ) + 1 ≤ α + 1 := add_le_add_left hα 1
    have hge : 1 ≤ α + 1 := by
      have hA : (0 : ℚ) + 1 = 1 := by ring
      rw [hA] at hshift
      exact hshift
    have hnonneg : 0 ≤ α + 1 := le_trans (by norm_num : (0 : ℚ) ≤ 1) hge
    rw [abs_of_nonneg hnonneg]
    exact le_trans hge (le_max_right _ _)

/-- The constant estimator `0` has absolute bias exactly `1` on both targets. -/
theorem constant_zero_bias : max |(0 : ℚ) - 1| |0 + 1| = 1 := by
  norm_num

/-- Every target-independent estimator of `Tr(X E(|+\rangle\langle+|))`, viewed as a
function of the program matrix, has minimax absolute bias at least `1` on
`{id, Ad_Z}` for this family. -/
theorem estimator_minimax_bias (f : Matrix Prog Prog ℚ → ℚ) :
    1 ≤ max |f tauUnnorm - 1| |f sigmaZUnnorm - (-1)| := by
  rw [sigmaZUnnorm_eq_tauUnnorm]
  have hsub : f tauUnnorm - (-1) = f tauUnnorm + 1 := by ring
  rw [hsub]
  exact max_bias_ge_one (f tauUnnorm)

/-- No target-independent estimator is simultaneously unbiased for `id` and
`Ad_Z` on `Tr(X E(|+\rangle\langle+|))`. Finite quasiprobability weight does not
remove the obstruction, because any signed estimator still has an expectation
determined by the program matrix. -/
theorem no_exact_unbiased_estimator (f : Matrix Prog Prog ℚ → ℚ)
    (hid : f tauUnnorm = 1) (hz : f sigmaZUnnorm = -1) : False := by
  rw [sigmaZUnnorm_eq_tauUnnorm] at hz
  rw [hid] at hz
  exact absurd hz (by norm_num)

/-- Product of the two unnormalized Choi operators of `id`. -/
def productChoiId : Matrix Prog Prog ℚ :=
  kron (outer phiPlus) (outer phiPlus)

/-- Product of the two unnormalized Choi operators of `Ad_Z`. -/
def productChoiZ : Matrix Prog Prog ℚ :=
  kron (outer phiMinus) (outer phiMinus)

/-- At the same two-copy memory, the product Choi encoding separates `id` from
`Ad_Z`. The collision above is caused by this particular correlation, not by
the dimension of the register. -/
theorem productChoiId_ne_productChoiZ : productChoiId ≠ productChoiZ := by
  intro h
  have := congr_fun (congr_fun h ((0, 0), (0, 0))) ((0, 0), (1, 1))
  dsimp [productChoiId, productChoiZ, kron, outer, phiPlus, phiMinus] at this
  norm_num at this

end QuantumInformationStructures.VirtualChannelProgramming
