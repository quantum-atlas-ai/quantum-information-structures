module

public import QuantumInformationStructures.TolerantHypergraphCertification.Disjoint.PhysicalMatrix

/-!

# Density matrices and their tensor traces
-/

@[expose] public section

set_option autoImplicit false

namespace HypergraphCert.Physical

open Matrix
open scoped Kronecker ComplexOrder BigOperators

/-- A tuple indexed by the number of disjoint blocks, with the leftmost block first. -/
def Blocks (α : Type) : ℕ → Type
  | 0 => Unit
  | m + 1 => α × Blocks α m

def Blocks.map {α β : Type} (f : α → β) : {m : ℕ} → Blocks α m → Blocks β m
  | 0, _ => ()
  | _ + 1, (a, as) => (f a, map f as)

def Blocks.fill {α : Type} (a : α) : (m : ℕ) → Blocks α m
  | 0 => ()
  | m + 1 => (a, fill a m)

abbrev Config := Blocks BlockBasis

instance configFintype (m : ℕ) : Fintype (Config m) := by
  induction m with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ m ih => exact inferInstanceAs (Fintype (BlockBasis × Config m))

instance configDecEq (m : ℕ) : DecidableEq (Config m) := by
  induction m with
  | zero => exact inferInstanceAs (DecidableEq Unit)
  | succ m ih => exact inferInstanceAs (DecidableEq (BlockBasis × Config m))

def tensor : {m : ℕ} → Blocks (QMat BlockBasis) m → QMat (Config m)
  | 0, _ => 1
  | _ + 1, (a, as) => a ⊗ₖ tensor as

def reference (m : ℕ) : QMat (Config m) := tensor (Blocks.fill (syndromeDensity 0) m)

def mixture (w : Fin 8 → ℚ) : QMat BlockBasis :=
  ∑ s, qc (w s) • syndromeDensity s

/-- Unnormalized sum over the location of the single replacement block. -/
def replacement (w : Fin 8 → ℚ) : (m : ℕ) → QMat (Config m)
  | 0 => 0
  | m + 1 => mixture w ⊗ₖ reference m + syndromeDensity 0 ⊗ₖ replacement w m

def hardMatrixQ (m : ℕ) (w : Fin 8 → ℚ) : QMat (Config m) :=
  qc (1 / m) • replacement w m

def weight (side : Bool) : Fin 8 → ℚ := if side then yesWeight else noWeight

theorem sum_words {α : Type} [AddCommMonoid α] (g : Fin 8 → α) :
    (words.map g).sum = ∑ s, g s := by
  simp [words, Fin.sum_univ_succ]

theorem weight_sum (side : Bool) : ∑ s, weight side s = 1 := by
  rw [← sum_words]
  cases side <;> decide +kernel

theorem weight_nonneg (side : Bool) (s : Fin 8) : 0 ≤ weight side s := by
  cases side
  · exact syndrome_weights.2.2.2 s
  · exact syndrome_weights.2.2.1 s

private theorem trace_tensor_mul {ι κ : Type} [Fintype ι] [Fintype κ]
    (a c : QMat ι) (b d : QMat κ) :
    ((a ⊗ₖ b) * (c ⊗ₖ d)).trace = (a * c).trace * (b * d).trace := by
  rw [← mul_kronecker_mul, trace_kronecker]

theorem reference_trace (m : ℕ) : (reference m).trace = 1 := by
  induction m with
  | zero =>
    change (1 : QMat Unit).trace = 1
    simp
  | succ m ih =>
    change (syndromeDensity 0 ⊗ₖ reference m).trace = 1
    rw [trace_kronecker, syndrome_unit_trace, ih, mul_one]

theorem mixture_trace (side : Bool) : (mixture (weight side)).trace = 1 := by
  simp [mixture, Matrix.trace_smul, syndrome_unit_trace, ← map_sum, weight_sum]

theorem replacement_trace (side : Bool) (m : ℕ) :
    (replacement (weight side) m).trace = qc (m : ℚ) := by
  induction m with
  | zero => simp [replacement]
  | succ m ih =>
    change (mixture (weight side) ⊗ₖ reference m +
      syndromeDensity 0 ⊗ₖ replacement (weight side) m).trace = _
    rw [trace_add, trace_kronecker, trace_kronecker, mixture_trace, reference_trace,
      syndrome_unit_trace, ih, one_mul, one_mul]
    simp [Nat.cast_succ, add_comm]

theorem hardMatrix_trace {m : ℕ} (hm : 0 < m) (side : Bool) :
    (hardMatrixQ m (weight side)).trace = 1 := by
  rw [hardMatrixQ, Matrix.trace_smul, replacement_trace, smul_eq_mul, ← map_mul]
  simp [Nat.cast_ne_zero.mpr hm.ne']

noncomputable def complexify {ι : Type} (a : QMat ι) : Matrix ι ι ℂ := a.map toComplex

theorem complexify_kronecker {ι κ : Type} (a : QMat ι) (b : QMat κ) :
    complexify (a ⊗ₖ b) = complexify a ⊗ₖ complexify b := by
  ext i j
  exact map_mul toComplex _ _

theorem complexify_scale {ι : Type} (r : ℚ) (a : QMat ι) :
    complexify (qc r • a) = (r : ℝ) • complexify a := by
  ext i j
  simp [complexify, smul_eq_mul, Complex.real_smul, toComplex_qc]

theorem syndromeDensity_psd (s : Fin 8) : (complexify (syndromeDensity s)).PosSemidef := by
  rw [syndromeDensity, complexify_scale]
  apply Matrix.PosSemidef.smul _ (by norm_num)
  convert Matrix.posSemidef_vecMulVec_self_star (fun i => toComplex (sign s i)) using 1
  ext i j
  simp [complexify, vecMulVec_apply, Function.comp_apply]

theorem reference_psd (m : ℕ) : (complexify (reference m)).PosSemidef := by
  classical
  induction m with
  | zero =>
    change (complexify (1 : QMat Unit)).PosSemidef
    convert (Matrix.PosSemidef.one : (1 : Matrix Unit Unit ℂ).PosSemidef) using 1
    ext i j
    cases i
    cases j
    simp [complexify]
  | succ m ih =>
    change (complexify (syndromeDensity 0 ⊗ₖ reference m)).PosSemidef
    rw [complexify_kronecker]
    exact (syndromeDensity_psd 0).kronecker ih

theorem complexify_sum {ι κ : Type} (s : Finset κ) (f : κ → QMat ι) :
    complexify (∑ i ∈ s, f i) = ∑ i ∈ s, complexify (f i) := by
  ext i j
  simp [complexify, Matrix.sum_apply]

theorem complexify_add {ι : Type} (a b : QMat ι) :
    complexify (a + b) = complexify a + complexify b := by
  ext i j
  exact map_add toComplex _ _

theorem mixture_psd (side : Bool) : (complexify (mixture (weight side))).PosSemidef := by
  rw [mixture, complexify_sum]
  apply Matrix.posSemidef_sum
  intro s _
  rw [complexify_scale]
  exact (syndromeDensity_psd s).smul (by exact_mod_cast weight_nonneg side s)

theorem replacement_psd (side : Bool) (m : ℕ) :
    (complexify (replacement (weight side) m)).PosSemidef := by
  induction m with
  | zero =>
    change (complexify (0 : QMat Unit)).PosSemidef
    simpa [complexify] using (Matrix.PosSemidef.zero : (0 : Matrix Unit Unit ℂ).PosSemidef)
  | succ m ih =>
    change (complexify (mixture (weight side) ⊗ₖ reference m +
      syndromeDensity 0 ⊗ₖ replacement (weight side) m)).PosSemidef
    rw [complexify_add, complexify_kronecker, complexify_kronecker]
    exact ((mixture_psd side).kronecker (reference_psd m)).add
      ((syndromeDensity_psd 0).kronecker ih)

abbrev Density (ι : Type) [Fintype ι] :=
  {a : Matrix ι ι ℂ // a.PosSemidef ∧ a.trace = 1}

/-- The actual hard mixed state as a positive semidefinite, trace-one complex matrix. -/
noncomputable def hardDensity {m : ℕ} (hm : 0 < m) (side : Bool) : Density (Config m) :=
  ⟨complexify (hardMatrixQ m (weight side)), by
    constructor
    · rw [hardMatrixQ, complexify_scale]
      exact (replacement_psd side m).smul (by positivity)
    · change ((hardMatrixQ m (weight side)).map toComplex).trace = 1
      rw [← AddMonoidHom.map_trace, hardMatrix_trace hm, map_one]⟩

/-- The rank-one effect of the tensor product of the CCZ reference kets. -/
noncomputable def targetProjector (m : ℕ) : Matrix (Config m) (Config m) ℂ :=
  complexify (reference m)

theorem trace_reference_square (m : ℕ) : (reference m * reference m).trace = 1 := by
  induction m with
  | zero =>
    change ((1 : QMat Unit) * 1).trace = 1
    simp
  | succ m ih =>
    change ((syndromeDensity 0 ⊗ₖ reference m) * (syndromeDensity 0 ⊗ₖ reference m)).trace = 1
    rw [trace_tensor_mul, ih, syndrome_trace]
    simp

theorem trace_reference_mixture (w : Fin 8 → ℚ) :
    (syndromeDensity 0 * mixture w).trace = qc (w 0) := by
  simp [mixture, Matrix.mul_sum, Matrix.trace_smul, syndrome_trace,
    smul_eq_mul, Finset.sum_ite_eq']

theorem trace_reference_replacement (w : Fin 8 → ℚ) (m : ℕ) :
    (reference m * replacement w m).trace = qc ((m : ℚ) * w 0) := by
  induction m with
  | zero => simp [replacement]
  | succ m ih =>
    change ((syndromeDensity 0 ⊗ₖ reference m) *
      (mixture w ⊗ₖ reference m + syndromeDensity 0 ⊗ₖ replacement w m)).trace = _
    rw [mul_add, trace_add, trace_tensor_mul, trace_tensor_mul, trace_reference_mixture,
      trace_reference_square, syndrome_trace]
    simp only [eq_self, ite_true, map_one, mul_one, one_mul, ih]
    rw [← map_add]
    congr 1
    push_cast
    ring

theorem trace_complexify_mul {ι : Type} [Fintype ι] (a b : QMat ι) :
    (complexify a * complexify b).trace = toComplex (a * b).trace := by
  exact (congrArg Matrix.trace (Matrix.map_mul (f := toComplex) (L := a) (M := b))).symm.trans
    (AddMonoidHom.map_trace toComplex (a * b)).symm

/-- Target expectation in the actual density matrix equals its zero-syndrome fidelity. -/
theorem trace_target_hardDensity {m : ℕ} (hm : 0 < m) (side : Bool) :
    (targetProjector m * (hardDensity hm side).val).trace.re = (fidelity m (weight side) : ℝ) := by
  rw [targetProjector, hardDensity, trace_complexify_mul, hardMatrixQ, Matrix.mul_smul,
    Matrix.trace_smul, trace_reference_replacement, smul_eq_mul, ← map_mul, toComplex_qc]
  rw [Complex.ratCast_re]
  congr 1
  simp only [fidelity, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end HypergraphCert.Physical
