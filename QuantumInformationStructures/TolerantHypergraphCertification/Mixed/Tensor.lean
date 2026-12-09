module

public import QuantumInformationStructures.TolerantHypergraphCertification.Mixed.Spectral
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.List.OfFn
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 4000
open scoped BigOperators

namespace HypergraphS147

noncomputable section

def liftQ (z : RationalComplex) : ℂ := ⟨(z.1 : ℝ), (z.2 : ℝ)⟩

/-- The interpretation of rational complex pairs preserves addition. -/
private theorem liftQ_add (z w : RationalComplex) : liftQ (qa z w) = liftQ z + liftQ w := by
  apply Complex.ext <;> simp [liftQ, qa]

/-- The interpretation of rational complex pairs preserves rational scaling. -/
private theorem liftQ_scale (q : ℚ) (z : RationalComplex) :
    liftQ (qs q z) = (q : ℂ) * liftQ z := by
  apply Complex.ext <;> simp [liftQ, qs, Complex.mul_re, Complex.mul_im]

/-- The zero rational complex pair maps to zero. -/
private theorem liftQ_zero : liftQ (0, 0) = 0 := by
  apply Complex.ext <;> simp [liftQ]

abbrev Sample := Fin readouts.length

def sample (i : Sample) : Readout := readouts.get i

def localKernel (i : Sample) (s t : Word) : ℂ :=
  ((sample i).weight : ℂ) * liftQ (effect (sample i).axes (sample i).raw s t)

/-- A weighted complex kernel sum evaluates to the exact rational block moment. -/
private theorem local_sum (f : Readout → ℚ) (s t : Word) :
    (∑ i : Sample, localKernel i s t * (f (sample i) : ℂ)) = liftQ (moment f s t) := by
  let g : Readout → ℂ := fun r => liftQ (qs (r.weight * f r) (effect r.axes r.raw s t))
  have h (rs : List Readout) (z : RationalComplex) :
      liftQ ((rs.map fun r => qs (r.weight * f r) (effect r.axes r.raw s t)).foldl qa z) =
        liftQ z + (rs.map g).sum := by
    induction rs generalizing z with
    | nil => simp
    | cons a as ih => simp only [List.map_cons, List.foldl_cons, ih, liftQ_add, List.sum_cons, g,
        add_assoc]
  calc
    _ = ∑ i : Sample, g (readouts.get i) := by
      apply Finset.sum_congr rfl
      intro i _
      simp [g, localKernel, sample, liftQ_scale]
      ring
    _ = (readouts.map g).sum := by
      rw [← List.sum_ofFn]
      change (List.ofFn (g ∘ readouts.get)).sum = _
      rw [← List.map_ofFn, List.ofFn_get]
    _ = _ := by simpa only [moment, liftQ_zero, zero_add] using (h readouts (0, 0)).symm

/-- Lifting the exact diagonal formula preserves its diagonal values and zero off-diagonal entries. -/
private theorem liftQ_diag (f : Word → ℚ) (s t : Word) :
    liftQ (diag f s t) = if s = t then (f s : ℂ) else 0 := by
  split_ifs <;> apply Complex.ext <;> simp [liftQ, diag, *]

/-- The five one-block moment sums agree with the exact diagonal certificate. -/
private theorem kernel_moments (s t : Word) :
    (∑ i : Sample, localKernel i s t) = (if s = t then 1 else 0) ∧
    (∑ i : Sample, localKernel i s t * ((sample i).A : ℂ)) =
      (if s = t then (firstEigen s : ℂ) else 0) ∧
    (∑ i : Sample, localKernel i s t * ((sample i).C : ℂ)) =
      (if s = t then (correctionEigen s : ℂ) else 0) ∧
    (∑ i : Sample, localKernel i s t * (((sample i).A : ℂ) * ((sample i).C : ℂ))) =
      (if s = t then (correctionEigen s : ℂ) else 0) ∧
    (∑ i : Sample, localKernel i s t * ((sample i).A : ℂ) ^ 2) =
      (if s = t then (squareEigen s : ℂ) else 0) ∧
    (∑ i : Sample, localKernel i s t * ((sample i).C : ℂ) ^ 2) =
      (if s = t then (729 / 224 : ℂ) else 0) := by
  obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅⟩ := readout_moments s t
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [h₀, liftQ_diag] using local_sum (fun _ => 1) s t
  · rw [local_sum, h₁, liftQ_diag]
  · rw [local_sum, h₂, liftQ_diag]
  · simpa [h₃, liftQ_diag, Rat.cast_mul] using local_sum (fun r => r.A * r.C) s t
  · have h := local_sum (fun r => r.A ^ 2) s t
    rw [h₄, liftQ_diag] at h
    simpa only [Rat.cast_pow] using h
  · have h := local_sum (fun r => r.C ^ 2) s t
    rw [h₅, liftQ_diag] at h
    simpa only [Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat] using h

/-- Cartesian power with a recursive decomposition into the next block and its tail. -/
@[reducible] def Tuple (α : Type) : ℕ → Type
  | 0 => Unit
  | n + 1 => α × Tuple α n

instance {α : Type} [Fintype α] (n : ℕ) : Fintype (Tuple α n) :=
  match n with
  | 0 => inferInstanceAs (Fintype Unit)
  | n + 1 =>
    letI : Fintype (Tuple α n) := instFintypeTuple (α := α) n
    inferInstanceAs (Fintype (α × Tuple α n))

instance {α : Type} [DecidableEq α] (n : ℕ) : DecidableEq (Tuple α n) :=
  match n with
  | 0 => inferInstanceAs (DecidableEq Unit)
  | n + 1 =>
    letI : DecidableEq (Tuple α n) := instDecidableEqTuple (α := α) n
    inferInstanceAs (DecidableEq (α × Tuple α n))

def toList {α : Type} : {n : ℕ} → Tuple α n → List α
  | 0, _ => []
  | _ + 1, (a, as) => a :: toList as

def target : (n : ℕ) → Tuple Word n
  | 0 => ()
  | n + 1 => (0, target n)

/-- Target syndrome means every block has its three clean signs. -/
theorem errorCount_eq_zero {n : ℕ} (s : Tuple Word n) :
    errorCount (toList s) = 0 ↔ s = target n := by
  induction n with
  | zero => cases s; simp [errorCount, toList, target]
  | succ n ih =>
    obtain ⟨x, xs⟩ := s
    by_cases hx : x = 0
    · subst x
      simpa [errorCount, toList, target, Prod.mk.injEq] using ih xs
    · simp [errorCount, toList, target, hx, Prod.mk.injEq]

/-- The list realization keeps the exact number of data blocks. -/
theorem toList_length {α : Type} {n : ℕ} (s : Tuple α n) : (toList s).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a, as⟩ := s
    simp [toList, ih as]

def scores : {n : ℕ} → Tuple Sample n → ℝ × ℝ
  | 0, _ => (1, 0)
  | _ + 1, (i, is) =>
    let (p,l) := scores is
    let a : ℝ := (sample i).A
    let c : ℝ := (sample i).C
    (a * p, a * l + c * p)

def kernel : {n : ℕ} → Tuple Sample n → Tuple Word n → Tuple Word n → ℂ
  | 0, _, _, _ => 1
  | _ + 1, (i, is), (s, ss), (t, ts) => localKernel i s t * kernel is ss ts

def moments {n : ℕ} (s t : Tuple Word n) : Moments ℂ :=
  ⟨∑ i : Tuple Sample n, kernel i s t,
    ∑ i : Tuple Sample n, kernel i s t * ((scores i).1 : ℂ),
    ∑ i : Tuple Sample n, kernel i s t * ((scores i).2 : ℂ),
    ∑ i : Tuple Sample n, kernel i s t * ((scores i).1 : ℂ) ^ 2,
    ∑ i : Tuple Sample n, kernel i s t * (((scores i).1 : ℂ) * (scores i).2),
    ∑ i : Tuple Sample n, kernel i s t * ((scores i).2 : ℂ) ^ 2⟩

/-- Prepending a block updates all sequence moments using the one-block moment sums. -/
private theorem moments_succ {n : ℕ} (s t : Word) (ss ts : Tuple Word n) :
    moments (n := n + 1) (s, ss) (t, ts) = Moments.prepend
      (∑ i : Sample, localKernel i s t)
      (∑ i : Sample, localKernel i s t * ((sample i).A : ℂ))
      (∑ i : Sample, localKernel i s t * ((sample i).C : ℂ))
      (∑ i : Sample, localKernel i s t * (((sample i).A : ℂ) * (sample i).C))
      (∑ i : Sample, localKernel i s t * ((sample i).A : ℂ) ^ 2)
      (∑ i : Sample, localKernel i s t * ((sample i).C : ℂ) ^ 2) (moments ss ts) := by
  unfold moments Moments.prepend
  congr 1 <;> simp only [Fintype.sum_prod_type, kernel, scores, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_ratCast] <;>
    simp only [mul_assoc, Finset.sum_mul_sum] <;>
    (try simp only [Finset.mul_sum, ← Finset.sum_add_distrib]) <;>
    apply Finset.sum_congr rfl <;> intro i _ <;>
    apply Finset.sum_congr rfl <;> intro j _ <;> ring

def Moments.ofReal (m : Moments ℝ) : Moments ℂ := ⟨m.mass, m.p, m.l, m.pp, m.pl, m.ll⟩

def Moments.zero (K : Type) [Zero K] : Moments K := ⟨0, 0, 0, 0, 0, 0⟩

/-- The full tensor moments are diagonal for arbitrary numbers of blocks. -/
theorem tensor_moments {n : ℕ} (s t : Tuple Word n) :
    moments s t = if s = t then (spectrum (toList s)).ofReal else Moments.zero ℂ := by
  induction n with
  | zero => cases s; cases t; simp [moments, spectrum, toList, scores, kernel, Moments.one,
      Moments.ofReal]
  | succ n ih =>
    obtain ⟨s, ss⟩ := s
    obtain ⟨t, ts⟩ := t
    obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅⟩ := kernel_moments s t
    rw [moments_succ, h₀, h₁, h₂, h₃, h₄, h₅, ih ss ts]
    by_cases h : s = t <;> by_cases hs : ss = ts <;>
      simp [h, hs, spectrum, toList, Moments.prepend, Moments.ofReal, Moments.zero,
        Prod.mk.injEq]

end
end HypergraphS147
