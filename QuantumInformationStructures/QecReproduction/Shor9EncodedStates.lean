module

/-
# Shor9 512-dimensional encoded states

This file constructs the two Shor nine-qubit encoded states in the real
amplitude model:

* `blockPlus` and `blockMinus` are the normalized 3-qubit GHZ combinations
  `(|000> + |111>)/sqrt(2)` and `(|000> - |111>)/sqrt(2)`;
* `tensor3` tensors three 8-dimensional block vectors into `Fin 512 → ℝ`;
* `shor0 = blockPlus ⊗ blockPlus ⊗ blockPlus` and
  `shor1 = blockMinus ⊗ blockMinus ⊗ blockMinus`.

The main results are normalization of both 512-dimensional states and
orthogonality of `shor0` and `shor1`.  The index convention is the nine-bit
flattening `(b0,...,b8) ↦ Σ b_i 2^i`; `idx512_eq_triEquiv` records the
underlying bijection.

The constructions are the GHZ-block tensor product of the Shor code.  This
file does **not** prove that they form the `+1` eigenspace of the eight Shor
stabilizer generators, does not provide Pauli action on the 512-dimensional
state, and does not implement state-vector single-error correction or a
gate-level circuit.
-/

public import QuantumInformationStructures.QecReproduction.Shor9Distance
public import QuantumInformationStructures.QecReproduction.PhaseFlipCircuit

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

namespace QecReproduction
namespace Shor9EncodedStates

open PhaseFlipCircuit

def bitVal (b : Bool) : Nat := if b then 1 else 0

/-- Source contract for `QecReproduction.Shor9EncodedStates.bitVal_le_one` with the stated hypotheses. -/
lemma bitVal_le_one (b : Bool) : bitVal b ≤ 1 := by
  cases b <;> simp [bitVal]

def idx3 (b0 b1 b2 : Bool) : Fin 8 :=
  ⟨bitVal b0 + 2 * bitVal b1 + 4 * bitVal b2, by
    have h0 := bitVal_le_one b0
    have h1 := bitVal_le_one b1
    have h2 := bitVal_le_one b2
    omega⟩

noncomputable def blockPlus : Fin 8 → ℝ :=
  fun i => if i = idx3 false false false then s2 else
    if i = idx3 true true true then s2 else 0

noncomputable def blockMinus : Fin 8 → ℝ :=
  fun i => if i = idx3 false false false then s2 else
    if i = idx3 true true true then -s2 else 0

def normSq8 (v : Fin 8 → ℝ) : ℝ := ∑ i, (v i) ^ 2
def inner8 (u v : Fin 8 → ℝ) : ℝ := ∑ i, u i * v i

/-- Source contract for `QecReproduction.Shor9EncodedStates.blockPlus_normSq` with the stated hypotheses. -/
lemma blockPlus_normSq : normSq8 blockPlus = 1 := by
  simp [normSq8, blockPlus, idx3, bitVal, Fin.sum_univ_eight, s2_sq] <;> norm_num

/-- Source contract for `QecReproduction.Shor9EncodedStates.blockMinus_normSq` with the stated hypotheses. -/
lemma blockMinus_normSq : normSq8 blockMinus = 1 := by
  simp [normSq8, blockMinus, idx3, bitVal, Fin.sum_univ_eight, s2_sq] <;> norm_num

/-- Source contract for `QecReproduction.Shor9EncodedStates.blockPlus_inner_blockMinus` with the stated hypotheses. -/
lemma blockPlus_inner_blockMinus : inner8 blockPlus blockMinus = 0 := by
  simp [inner8, blockPlus, blockMinus, idx3, bitVal, Fin.sum_univ_eight, s2_sq]

end Shor9EncodedStates
end QecReproduction

namespace QecReproduction
namespace Shor9EncodedStates

def triEquiv : ((Fin 8 × Fin 8) × Fin 8) ≃ Fin 512 :=
  ((finProdFinEquiv (m := 8) (n := 8)).prodCongr (Equiv.refl (Fin 8))).trans
    (finProdFinEquiv (m := 64) (n := 8))

def idx512 (b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool) : Fin 512 :=
  ⟨bitVal b0 + 2 * bitVal b1 + 4 * bitVal b2 + 8 * bitVal b3 +
    16 * bitVal b4 + 32 * bitVal b5 + 64 * bitVal b6 +
    128 * bitVal b7 + 256 * bitVal b8, by
    have h0 := bitVal_le_one b0
    have h1 := bitVal_le_one b1
    have h2 := bitVal_le_one b2
    have h3 := bitVal_le_one b3
    have h4 := bitVal_le_one b4
    have h5 := bitVal_le_one b5
    have h6 := bitVal_le_one b6
    have h7 := bitVal_le_one b7
    have h8 := bitVal_le_one b8
    omega⟩

/-- Source contract for `QecReproduction.Shor9EncodedStates.idx512_val` with the stated hypotheses. -/
lemma idx512_val (b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool) :
    (idx512 b0 b1 b2 b3 b4 b5 b6 b7 b8).val =
      bitVal b0 + 2 * bitVal b1 + 4 * bitVal b2 + 8 * bitVal b3 +
        16 * bitVal b4 + 32 * bitVal b5 + 64 * bitVal b6 +
        128 * bitVal b7 + 256 * bitVal b8 := rfl

def tensor3 (v1 v2 v3 : Fin 8 → ℝ) : Fin 512 → ℝ :=
  fun i =>
    let p := triEquiv.symm i
    v3 p.1.1 * v2 p.1.2 * v1 p.2

def normSq512 (v : Fin 512 → ℝ) : ℝ := ∑ i, (v i) ^ 2
def inner512 (u v : Fin 512 → ℝ) : ℝ := ∑ i, u i * v i

/-- Source contract for `QecReproduction.Shor9EncodedStates.sum3_mul_eq` with the stated hypotheses. -/
lemma sum3_mul_eq (A B C : Fin 8 → ℝ) :
    (∑ x, A x) * (∑ y, B y) * (∑ z, C z) =
      ∑ x, ∑ y, ∑ z, A x * B y * C z := by
  calc
    (∑ x, A x) * (∑ y, B y) * (∑ z, C z)
        = (∑ x, ∑ y, A x * B y) * (∑ z, C z) := by
          rw [Fintype.sum_mul_sum]
    _ = ∑ x, (∑ y, A x * B y) * (∑ z, C z) := by
          rw [Finset.sum_mul]
    _ = ∑ x, ∑ y, (A x * B y) * (∑ z, C z) := by
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.sum_mul]
    _ = ∑ x, ∑ y, ∑ z, (A x * B y) * C z := by
          apply Finset.sum_congr rfl
          intro x _
          apply Finset.sum_congr rfl
          intro y _
          rw [Finset.mul_sum]

/-- Source contract for `QecReproduction.Shor9EncodedStates.tensor3_inner` with the stated hypotheses. -/
lemma tensor3_inner (a b c d e f : Fin 8 → ℝ) :
    inner512 (tensor3 a b c) (tensor3 d e f) =
      inner8 a d * inner8 b e * inner8 c f := by
  unfold inner512 inner8 tensor3
  rw [← Equiv.sum_comp triEquiv
    (fun i : Fin 512 => (let p := triEquiv.symm i; c p.1.1 * b p.1.2 * a p.2) *
      (let p := triEquiv.symm i; f p.1.1 * e p.1.2 * d p.2))]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
  simp_rw [show ∀ (x y z : Fin 8),
      (c x * b y * a z) * (f x * e y * d z) =
        (c x * f x) * (b y * e y) * (a z * d z) by
    intro x y z
    ring]
  rw [← sum3_mul_eq (fun x => c x * f x) (fun y => b y * e y) (fun z => a z * d z)]
  ring

end Shor9EncodedStates
end QecReproduction
namespace QecReproduction
namespace Shor9EncodedStates
/-- Source contract for `QecReproduction.Shor9EncodedStates.triEquiv_val` with the stated hypotheses. -/
lemma triEquiv_val (a b c : Fin 8) :
    (triEquiv ((a, b), c)).val = c.val + 8 * b.val + 64 * a.val := by
  simp [triEquiv, finProdFinEquiv]
  ring_nf

/-- Source contract for `QecReproduction.Shor9EncodedStates.idx512_eq_triEquiv` with the stated hypotheses. -/
lemma idx512_eq_triEquiv (b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool) :
    idx512 b0 b1 b2 b3 b4 b5 b6 b7 b8 =
      triEquiv (((idx3 b6 b7 b8, idx3 b3 b4 b5), idx3 b0 b1 b2)) := by
  apply Fin.ext
  rw [idx512_val, triEquiv_val]
  simp [idx3]
  ring_nf
end Shor9EncodedStates
end QecReproduction

namespace QecReproduction
namespace Shor9EncodedStates

noncomputable def shor0 : Fin 512 → ℝ := tensor3 blockPlus blockPlus blockPlus
noncomputable def shor1 : Fin 512 → ℝ := tensor3 blockMinus blockMinus blockMinus

/-- Source contract for `QecReproduction.Shor9EncodedStates.normSq512_eq_inner` with the stated hypotheses. -/
lemma normSq512_eq_inner (v : Fin 512 → ℝ) : normSq512 v = inner512 v v := by
  unfold normSq512 inner512
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Source contract for `QecReproduction.Shor9EncodedStates.inner8_self` with the stated hypotheses. -/
lemma inner8_self (v : Fin 8 → ℝ) : inner8 v v = normSq8 v := by
  unfold inner8 normSq8
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Source contract for `QecReproduction.Shor9EncodedStates.shor0_normSq` with the stated hypotheses. -/
lemma shor0_normSq : normSq512 shor0 = 1 := by
  rw [normSq512_eq_inner]
  unfold shor0
  rw [tensor3_inner]
  simp [inner8_self, blockPlus_normSq]

/-- Source contract for `QecReproduction.Shor9EncodedStates.shor1_normSq` with the stated hypotheses. -/
lemma shor1_normSq : normSq512 shor1 = 1 := by
  rw [normSq512_eq_inner]
  unfold shor1
  rw [tensor3_inner]
  simp [inner8_self, blockMinus_normSq]

/-- Source contract for `QecReproduction.Shor9EncodedStates.shor0_orthogonal_shor1` with the stated hypotheses. -/
lemma shor0_orthogonal_shor1 : inner512 shor0 shor1 = 0 := by
  unfold shor0 shor1
  rw [tensor3_inner]
  rw [blockPlus_inner_blockMinus]
  norm_num

end Shor9EncodedStates
end QecReproduction
