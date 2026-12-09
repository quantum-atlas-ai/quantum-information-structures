module

/-
# Finite real Choi matrices for one-qubit Kraus channels

For a finite real Kraus family `A : Fin k → Matrix (Fin 2) (Fin 2) ℝ`, this
file defines the vectorization `vec (A i) : Fin 4 → ℝ` and the unnormalized
Choi matrix

`choi A = ∑ i, outer (vec (A i))`,

where `outer v` is the rank-one matrix `v vᵀ`.  This is the finite real matrix
counterpart of `(Φ ⊗ id)(|Ω⟩⟨Ω|)` with `|Ω⟩ = Σ_j |j⟩|j⟩`; the state-vector
inner product used by that formula is not formalized here.

The main results are:

* `choi_isPSD`: every such Choi matrix is positive semidefinite, because it is
  a sum of rank-one outer products;
* `choi_trace`: its trace is the sum of the squares of all Kraus entries;
* `choiNormalized_trace_one`: for a Kraus set
  `∑ i, A_iᵀ A_i = 1`, the normalization `(1/2) • choi A` has trace one.

The PSD statement is the finite real one-qubit version of the Choi side of
complete positivity.  It agrees with the existing
`ChannelCompletelyPositive.channelMap_CP_2qubit`: both are consequences of
writing the channel as a sum of rank-one Kraus terms.  This file does **not**
prove the general equivalence "CP iff the Choi matrix is PSD", the converse
direction, Stinespring dilation, or any complex Hilbert-space statement.
-/

public import QuantumInformationStructures.Concepts.QecReproduction.ChannelCompletelyPositive
public import QuantumInformationStructures.Concepts.QecReproduction.QuantumChannelKraus
public import QuantumInformationStructures.Concepts.QecReproduction.PovmAxioms

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

open scoped BigOperators

namespace QecReproduction
namespace ChannelChoi

open ChannelCompletelyPositive
open QuantumChannelKraus
open PovmAxioms
open ProjectiveMeasurementAxioms
open DensityMatrixEnsemble

/-- Flatten a `2 × 2` matrix as `(i,j) ↦ 2*i+j` on `Fin 4`, using
`finProdFinEquiv`. -/
def vec (M : Matrix (Fin 2) (Fin 2) ℝ) : Fin 4 → ℝ :=
  fun k =>
    let p := finProdFinEquiv.symm k
    M p.1 p.2

/-- Rank-one outer product `v vᵀ` of a four-vector. -/
def outer (v : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => v i * v j

/-- The unnormalized Choi matrix of a finite real one-qubit Kraus family. -/
noncomputable def choi {k : Nat}
    (A : Fin k → Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  ∑ i, outer (vec (A i))

/-- Source contract for `QecReproduction.ChannelChoi.vec_apply` with the stated hypotheses. -/
lemma vec_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (a b : Fin 2) :
    vec M (finProdFinEquiv (a, b)) = M a b := by
  simp [vec]

/-- Source contract for `QecReproduction.ChannelChoi.sum_vec_sq` with the stated hypotheses. -/
lemma sum_vec_sq (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (∑ k : Fin 4, vec M k * vec M k) =
      ∑ a : Fin 2, ∑ b : Fin 2, M a b * M a b := by
  simpa [vec, Fintype.sum_prod_type] using
    (Equiv.sum_comp (finProdFinEquiv (m := 2) (n := 2))
      (fun k : Fin 4 => vec M k * vec M k)).symm

/-- Source contract for `QecReproduction.ChannelChoi.outer_trace` with the stated hypotheses. -/
lemma outer_trace (v : Fin 4 → ℝ) :
    (outer v).trace = ∑ k : Fin 4, v k * v k := by
  simp [outer, Matrix.trace]

/-- Source contract for `QecReproduction.ChannelChoi.outer_isPSD` with the stated hypotheses. -/
lemma outer_isPSD (v : Fin 4 → ℝ) : IsPSD (outer v) := by
  intro x
  have houter : ChannelChoi.outer v = DensityMatrixEnsemble.outer v := by
    ext i j
    rfl
  rw [houter, DensityMatrixEnsemble.outer_qinner]
  exact sq_nonneg _

/-- The Choi matrix of a finite real one-qubit Kraus family is PSD. -/
theorem choi_isPSD {k : Nat}
    (A : Fin k → Matrix (Fin 2) (Fin 2) ℝ) : IsPSD (choi A) := by
  unfold choi
  apply isPSD_sum
  intro i
  exact outer_isPSD (vec (A i))

/-- Exact trace of the unnormalized Choi matrix. -/
theorem choi_trace {k : Nat}
    (A : Fin k → Matrix (Fin 2) (Fin 2) ℝ) :
    (choi A).trace =
      ∑ i : Fin k, ∑ a : Fin 2, ∑ b : Fin 2,
        (A i) a b * (A i) a b := by
  unfold choi
  rw [Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [outer_trace, sum_vec_sq]

/-- The normalized Choi matrix `(1/2) • choi A`, normalized to unit trace for
a one-qubit Kraus set. -/
noncomputable def choiNormalized {k : Nat}
    (A : Fin k → Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / 2 : ℝ) • choi A

/-- Source contract for `QecReproduction.ChannelChoi.trace_transpose_mul` with the stated hypotheses. -/
lemma trace_transpose_mul (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (M.transpose * M).trace = ∑ a : Fin 2, ∑ b : Fin 2,
      M a b * M a b := by
  rw [Matrix.trace]
  change (∑ i : Fin 2, ∑ j : Fin 2, M j i * M j i) =
    ∑ a : Fin 2, ∑ b : Fin 2, M a b * M a b
  rw [Finset.sum_comm]

/-- For a one-qubit Kraus set, the normalized Choi matrix has trace one. -/
theorem choiNormalized_trace_one {k : Nat}
    (A : Fin k → Matrix (Fin 2) (Fin 2) ℝ) (hA : IsKrausSet A) :
    (choiNormalized A).trace = 1 := by
  unfold choiNormalized
  rw [Matrix.trace_smul, choi_trace]
  have h := congrArg Matrix.trace hA
  rw [Matrix.trace_sum, Matrix.trace_one] at h
  simp_rw [trace_transpose_mul] at h
  rw [h]
  norm_num

end ChannelChoi
end QecReproduction
