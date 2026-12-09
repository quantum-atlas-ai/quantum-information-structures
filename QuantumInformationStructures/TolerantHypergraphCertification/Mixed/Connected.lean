module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section

set_option autoImplicit false
open scoped BigOperators

namespace HypergraphS147

/-- At degree at most one, distinct indexed edges share no wire. -/
theorem disjoint_of_degree_one {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]
    (edge : E → Finset V) (degreeOne : ∀ v, (Finset.univ.filter fun e => v ∈ edge e).card ≤ 1)
    {i j : E} (hij : i ≠ j) : Disjoint (edge i) (edge j) := by
  apply Finset.disjoint_left.mpr
  intro v hi hj
  have hsub : ({i, j} : Finset E) ⊆ Finset.univ.filter (fun e => v ∈ edge e) := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · simp [hi]
    · simp [hj]
  have hcard := Finset.card_le_card hsub
  have h := degreeOne v
  have hpair : ({i, j} : Finset E).card = 2 := by simp [hij]
  omega

end HypergraphS147

namespace HypergraphS147.Connected

abbrev Vertex (m : ℕ) := Fin 2 ⊕ (Fin m × Fin 3)

def hub {m : ℕ} (i : Fin 2) : Vertex m := .inl i
def dataWire {m : ℕ} (b : Fin m) (i : Fin 3) : Vertex m := .inr (b, i)

def dataEdge {m : ℕ} (b : Fin m) : Finset (Vertex m) :=
  {dataWire b 0, dataWire b 1, dataWire b 2}

def bridge {m : ℕ} (b : Fin m) : Finset (Vertex m) :=
  {hub 0, hub 1, dataWire b 0}

def edge {m : ℕ} (b : Fin m × Bool) : Finset (Vertex m) :=
  if b.2 then bridge b.1 else dataEdge b.1

def degree {m : ℕ} (v : Vertex m) : ℕ :=
  (Finset.univ.filter fun b : Fin m × Bool => v ∈ edge b).card

def Adj {m : ℕ} (u v : Vertex m) : Prop :=
  ∃ b : Fin m × Bool, u ∈ edge b ∧ v ∈ edge b

/-- The model contains exactly the two hubs and three data wires per block. -/
theorem vertex_count (m : ℕ) : Fintype.card (Vertex m) = 3 * m + 2 := by
  simp [Vertex, Fintype.card_sum, Fintype.card_prod, Nat.mul_comm, Nat.add_comm]

/-- Both kinds of hyperedge contain exactly three distinct vertices. -/
theorem edge_uniform {m : ℕ} (b : Fin m × Bool) : (edge b).card = 3 := by
  rcases b with ⟨b, c⟩
  cases c <;> simp [edge, dataEdge, bridge, hub, dataWire, Finset.card_insert_of_notMem]

/-- Every vertex connects to the first hub in at most two steps. -/
theorem hub_reachable {m : ℕ} (hm : 0 < m) (v : Vertex m) :
    Relation.ReflTransGen Adj v (hub 0) := by
  cases v with
  | inl i =>
    exact Relation.ReflTransGen.single
      ⟨(⟨0, hm⟩, true), by fin_cases i <;> simp [edge, bridge, hub]⟩
  | inr bi =>
    obtain ⟨b, i⟩ := bi
    have h₁ : Adj (dataWire b i) (dataWire b 0) := by
      refine ⟨(b, false), ?_, by simp [edge, dataEdge]⟩
      fin_cases i <;> simp [edge, dataEdge]
    have h₂ : Adj (dataWire b 0) (hub 0) := ⟨(b, true), by simp [edge, bridge]⟩
    exact (Relation.ReflTransGen.single h₁).tail h₂

/-- Co-occurrence on a hyperedge defines a symmetric adjacency relation. -/
private theorem adj_symm {m : ℕ} {u v : Vertex m} (h : Adj u v) : Adj v u := by
  obtain ⟨b, hu, hv⟩ := h
  exact ⟨b, hv, hu⟩

/-- The 3-uniform two-hub hypergraph is connected for every nonempty block list. -/
theorem connected {m : ℕ} (hm : 0 < m) (u v : Vertex m) :
    Relation.ReflTransGen Adj u v := by
  have huv := hub_reachable hm u
  have hvu := hub_reachable hm v
  have hrev {a b : Vertex m} (h : Relation.ReflTransGen Adj a b) :
      Relation.ReflTransGen Adj b a := by
    induction h with
    | refl => exact .refl
    | tail _ h ih => exact (Relation.ReflTransGen.single (adj_symm h)).trans ih
  exact huv.trans (hrev hvu)

/-- A hub belongs precisely to the bridge edges. -/
private theorem hub_mem {m : ℕ} (i : Fin 2) (b : Fin m × Bool) :
    hub i ∈ edge b ↔ b.2 = true := by
  obtain ⟨b, c⟩ := b
  cases c <;> fin_cases i <;> simp [edge, bridge, dataEdge, hub, dataWire]

/-- Each hub has exactly m incident bridges. -/
theorem hub_degree {m : ℕ} (i : Fin 2) : degree (hub (m := m) i) = m := by
  have h : (Finset.univ.filter fun b : Fin m × Bool => hub i ∈ edge b) =
      Finset.univ.image (fun b : Fin m => (b, true)) := by
    ext b
    obtain ⟨b, c⟩ := b
    simp [hub_mem, Prod.ext_iff]
  rw [degree, h, Finset.card_image_of_injective _ (fun _ _ hh => congrArg Prod.fst hh)]
  simp

/-- A wire belongs to its block edge and to its bridge exactly when it is the port. -/
private theorem data_mem {m : ℕ} (b b' : Fin m) (i : Fin 3) (c : Bool) :
    dataWire b i ∈ edge (b', c) ↔ b = b' ∧ (c = false ∨ i = 0) := by
  cases c <;> fin_cases i <;> simp [edge, bridge, dataEdge, hub, dataWire, Prod.ext_iff]

/-- A data port has two edges, while each private wire has exactly one. -/
theorem data_degree {m : ℕ} (b : Fin m) (i : Fin 3) :
    degree (dataWire b i) = if i = 0 then 2 else 1 := by
  by_cases hi : i = 0
  · have h : (Finset.univ.filter fun b' : Fin m × Bool => dataWire b i ∈ edge b') =
        {(b, false), (b, true)} := by
      ext p
      obtain ⟨b', c⟩ := p
      cases c <;> simp [data_mem, hi, Prod.ext_iff, eq_comm]
    rw [degree, h]
    simp [hi]
  · have h : (Finset.univ.filter fun b' : Fin m × Bool => dataWire b i ∈ edge b') =
        {(b, false)} := by
      ext p
      obtain ⟨b', c⟩ := p
      cases c <;> simp [data_mem, hi, Prod.ext_iff, eq_comm]
    rw [degree, h]
    simp [hi]

/-- All degrees are bounded by max(2,m), and some vertex attains that value. -/
theorem maximum_degree {m : ℕ} (hm : 0 < m) :
    (∀ v : Vertex m, degree v ≤ max 2 m) ∧
    (∃ v : Vertex m, degree v = max 2 m) := by
  constructor
  · intro v
    cases v with
    | inl i => exact (hub_degree i).le.trans (le_max_right 2 m)
    | inr z =>
      obtain ⟨b, i⟩ := z
      change degree (dataWire b i) ≤ _
      rw [data_degree]
      split_ifs <;> omega
  · by_cases h : 2 ≤ m
    · exact ⟨hub 0, (hub_degree 0).trans (max_eq_right h).symm⟩
    · refine ⟨dataWire ⟨0, hm⟩ 0, ?_⟩
      rw [data_degree, max_eq_left (by omega : m ≤ 2)]
      simp

def bitSign (x : Bool) : ℤ := if x then -1 else 1

def phase {m : ℕ} (g h : Bool) (x : Fin m → Fin 3 → Bool) : ℤ :=
  (∏ i, bitSign (x i 0 && x i 1 && x i 2)) *
    (∏ i, bitSign (g && h && x i 0))

/-- The hub string 11 activates all bridges and contributes one port sign
per block. The other three hub strings retain the unmodified data phase. -/
theorem phase_sector {m : ℕ} (g h : Bool) (x : Fin m → Fin 3 → Bool) :
    phase g h x = (∏ i, bitSign (x i 0 && x i 1 && x i 2)) *
      (if g && h then ∏ i, bitSign (x i 0) else 1) := by
  cases g <;> cases h <;> simp [phase, bitSign]

noncomputable section

def mixtureFidelity (replacementFidelity : ℝ) : ℝ :=
  23 / 25 + (2 / 75) * (3 / 4) + (4 / 75) * (3 / 4) * replacementFidelity

/-- The replacement mixture weights are positive and total one. -/
theorem mixture_weights :
    (0 : ℝ) < 23 / 25 ∧ (0 : ℝ) < 2 / 75 ∧ (0 : ℝ) < 4 / 75 ∧
    (23 / 25 : ℝ) + 2 / 75 + 4 / 75 = 1 := by norm_num

/-- The active coherent target branch has weight 1, while the complementary
three hub strings have total target weight 3/4. Their even and odd
replacements have fidelity 1/4 and zero, respectively. -/
theorem hard_fidelities :
    mixtureFidelity (1 / 4) = 19 / 20 ∧ mixtureFidelity 0 = 47 / 50 := by
  norm_num [mixtureFidelity]

end
end HypergraphS147.Connected
