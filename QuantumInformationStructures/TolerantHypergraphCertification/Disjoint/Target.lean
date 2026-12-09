module

public import QuantumInformationStructures.TolerantHypergraphCertification.Disjoint.Stopping
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!

# Disjoint CCZ targets and the single-qubit Pauli copy lower bound
-/

@[expose] public section

set_option autoImplicit false

namespace HypergraphCert

open Finset Topology

noncomputable section

def pauliOutcome (a : Axis) (plus : Bool) : Outcome :=
  if plus then a.plus else a.minus

/-- Squared overlap of two rank-one Pauli eigenstates. -/
def pauliOverlap (a b : Axis) (s t : Bool) : ℚ :=
  let term := fun x =>
    let u := bra (pauliOutcome a s) false x
    gmul (bra (pauliOutcome b t) false x) (u.1, -u.2)
  let z := term false
  let w := term true
  let n : ℤ := (z.1 + w.1) ^ 2 + (z.2 + w.2) ^ 2
  (n : ℚ) / (if a = .z then 1 else 2) / (if b = .z then 1 else 2)

/-- Pauli overlap is deterministic in the same basis and one half in different bases. -/
theorem pauli_repeat_probability (a b : Axis) (s t : Bool) :
    pauliOverlap a b s t = if a = b then (if s = t then 1 else 0) else 1 / 2 := by
  have h : ∀ (a b : Axis) (s t : Bool),
      pauliOverlap a b s t = if a = b then (if s = t then 1 else 0) else 1 / 2 := by
    decide +kernel
  exact h a b s t

/-- After the first projection on a wire, repeating a Pauli measurement is
an input-independent coin with no new effect on the other wires. -/
def Action.repeat {m : ℕ} {xs : List (Copy m)} (a b : Axis) (previous : Bool) : Action m xs :=
  let p : ℝ := (pauliOverlap a b previous true : ℝ)
  .coin p (by
    dsimp [p]
    rw [pauli_repeat_probability]
    cases previous <;> split <;> norm_num)
    (by
      dsimp [p]
      rw [pauli_repeat_probability]
      cases previous <;> split <;> norm_num)

abbrev Vertex (m : ℕ) := Fin m × Fin 3

def edge {m : ℕ} (b : Fin m) : Finset (Vertex m) :=
  Finset.univ.image (fun i : Fin 3 => (b, i))

def degree {m : ℕ} (v : Vertex m) : ℕ :=
  (Finset.univ.filter fun b : Fin m => v ∈ edge b).card

/-- Each edge in the disjoint CCZ construction has three vertices. -/
theorem edge_card {m : ℕ} (b : Fin m) : (edge b).card = 3 := by
  rw [edge, Finset.card_image_of_injective _ (fun i j h => congrArg Prod.snd h)]
  simp

/-- Every vertex is incident to exactly one of the disjoint edges. -/
theorem degree_one {m : ℕ} (v : Vertex m) : degree v = 1 := by
  have h : (Finset.univ.filter fun b : Fin m => v ∈ edge b) = {v.1} := by
    ext b
    simp [edge, Prod.ext_iff, eq_comm]
  simp [degree, h]

/-- The target has exactly three vertices per block. -/
theorem vertex_card (m : ℕ) : Fintype.card (Vertex m) = 3 * m := by
  simp [Fintype.card_prod, Nat.mul_comm]

set_option maxRecDepth 10000 in
/-- The integer CCZ syndrome amplitudes have the unnormalized orthogonality sum. -/
theorem syndrome_orthogonal (s t : Fin 8) :
    (List.ofFn fun x : Fin 8 => syndromeSign s x * syndromeSign t x).sum =
      if s = t then (8 : ℤ) else 0 := by
  have h : ∀ a b : Fin 8, (List.ofFn fun x : Fin 8 => syndromeSign a x * syndromeSign b x).sum =
      if a = b then (8 : ℤ) else 0 := by decide +kernel
  exact h s t

def targetSign {m : ℕ} (x : Fin m → Fin 8) : ℤ :=
  ∏ b, syndromeSign 0 (x b)

/-- The product reference amplitude changes sign once for each all-one block. -/
theorem targetSign_eq_phase {m : ℕ} (x : Fin m → Fin 8) :
    targetSign x = ∏ b, if (x b).val = 7 then (-1 : ℤ) else 1 := by
  unfold targetSign
  congr 1
  funext b
  have h : ∀ w : Fin 8, syndromeSign 0 w = if w.val = 7 then (-1 : ℤ) else 1 :=
    by decide +kernel
  exact h (x b)

/-- Both hard-mixture weight lists are nonnegative and normalized. -/
theorem syndrome_weights :
    (List.ofFn yesWeight).sum = 1 ∧ (List.ofFn noWeight).sum = 1 ∧
    (∀ s, 0 ≤ yesWeight s) ∧ (∀ s, 0 ≤ noWeight s) := by decide +kernel

/-- Fidelity with the pure target, i.e. the zero-syndrome weight, for a
uniformly located single replacement in the orthogonal product-syndrome basis. -/
def fidelity (m : ℕ) (weight : Fin 8 → ℚ) : ℚ :=
  (∑ _ : Fin m, weight 0) / m

/-- The hard mixtures have zero-syndrome weights at the two promise thresholds. -/
theorem hard_fidelities {m : ℕ} (hm : 0 < m) :
    fidelity m yesWeight = 19 / 20 ∧ fidelity m noWeight = 47 / 50 := by
  have hn : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hy : yesWeight 0 = 19 / 20 := by decide +kernel
  have hq : noWeight 0 = 47 / 50 := by decide +kernel
  simp [fidelity, nsmul_eq_mul, hy, hq, mul_div_cancel_left₀ _ hn]

/-- Product Born mass of the reference blocks. -/
def referenceBorn : {m : ℕ} → Copy m → ℝ
  | 0, _ => 1
  | _ + 1, (e, xs) => (bornAmplitude e 0 : ℝ) * referenceBorn xs

/-- Sum of product Born masses with exactly one block replaced by the
specified syndrome mixture. Dividing by m makes the location uniform. -/
def singleReplacementBorn (w : Fin 8 → ℚ) : {m : ℕ} → Copy m → ℝ
  | 0, _ => 0
  | _ + 1, (e, xs) =>
    ((words.map fun i => w i * bornAmplitude e i).sum : ℝ) * referenceBorn xs +
      (bornAmplitude e 0 : ℝ) * singleReplacementBorn w xs

/-- The copy-statistic masses agree with the product Born amplitude sums. -/
theorem physical_path_masses {m : ℕ} (s : Copy m) :
    s.yes = singleReplacementBorn yesWeight s / m ∧
    s.no = singleReplacementBorn noWeight s / m := by
  have ha : bornRat = bornAmplitude := funext fun e => funext fun i => bornRat_eq_amplitude e i
  have hz {k : ℕ} (t : Copy k) : t.stat.p = referenceBorn t ∧
      t.stat.y = singleReplacementBorn yesWeight t ∧
      t.stat.n = singleReplacementBorn noWeight t := by
    induction k with
    | zero => exact ⟨rfl, rfl, rfl⟩
    | succ k ih =>
      obtain ⟨e, xs⟩ := t
      obtain ⟨hp, hy, hn⟩ := ih xs
      constructor
      · simp [Copy.stat, Stats.join, Stats.block, referenceBorn, hp, baseRat, ha]
      constructor
      · simp [Copy.stat, Stats.join, Stats.block, singleReplacementBorn,
          hp, hy, yesRat, baseRat, ha]
      · simp [Copy.stat, Stats.join, Stats.block, singleReplacementBorn,
          hp, hn, noRat, baseRat, ha]
  exact ⟨congrArg (· / (m : ℝ)) (hz s).2.1, congrArg (· / (m : ℝ)) (hz s).2.2⟩

/-- The explicit degree-one target and its two mixtures force linear expected copy use in the stopping model. -/
theorem tolerant_hypergraph_phase_certification {m : ℕ} (hm : 0 < m) (π : Policy m)
    (halt : π.StopsAlmostSurely) {yes no : ℝ}
    (hy : Filter.Tendsto (fun k => (π.cap false k).run.y) Filter.atTop (𝓝 yes))
    (hn : Filter.Tendsto (fun k => (π.cap true k).run.rn) Filter.atTop (𝓝 no))
    (hy₂ : 2 / 3 ≤ yes) (hn₂ : 2 / 3 ≤ no) :
    (∀ v : Vertex m, degree v = 1) ∧
    (∀ b : Fin m, (edge b).card = 3) ∧
    fidelity m yesWeight = 19 / 20 ∧ fidelity m noWeight = 47 / 50 ∧
    ENNReal.ofReal (1175 * (Fintype.card (Vertex m) : ℝ) / 48) ≤ π.expectedCopies := by
  obtain ⟨hyes, hno⟩ := hard_fidelities hm
  refine ⟨degree_one, edge_card, hyes, hno, ?_⟩
  have h := stopping_copy_lower_bound hm π halt hy hn hy₂ hn₂
  rw [vertex_card, Nat.cast_mul, Nat.cast_ofNat]
  convert h using 2
  ring

end
end HypergraphCert
