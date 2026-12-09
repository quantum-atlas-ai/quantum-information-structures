module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic

/-!
# Floquet honeycomb: three-round static schedule scaffold

This file records the static schedule combinatorics of a single open hexagon
and of a 2x2 periodic honeycomb patch (`FloquetBulk`: 8 vertices, 12 edges,
four hexagonal faces).  It also contains a combinatorial measurement-history
and static detector layer (`FloquetDynamic`) for the bulk color schedule.
It does not define a full quantum state, dynamic backaction, a logical
subspace, a decoder, a threshold, or a distance.  The design note is
the source Floquet honeycomb design note.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace QecReproduction

/-- The three edge colors/rounds of the honeycomb Floquet schedule. -/
inductive FHColor
  | r
  | g
  | b
  deriving DecidableEq, Repr

open FHColor

/-- Six edges of the open hexagon. -/
abbrev FHEdge := Fin 6

/-- Six vertices of the open hexagon. -/
abbrev FHVertex := Fin 6

/-- Edge endpoints of the open hexagon. -/
def fhEndpoints : FHEdge → FHVertex × FHVertex
  | 0 => (0, 1)
  | 1 => (1, 2)
  | 2 => (2, 3)
  | 3 => (3, 4)
  | 4 => (4, 5)
  | 5 => (5, 0)

/-- Three-edge-coloring of the open hexagon. -/
def fhColor : FHEdge → FHColor
  | 0 => r
  | 1 => g
  | 2 => b
  | 3 => r
  | 4 => g
  | 5 => b

/-- The three measurement rounds, indexed by color. -/
def fhRound : FHEdge → Fin 3
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 0
  | 4 => 1
  | 5 => 2

/-- Edges measured in one round. -/
def fhEdgesInRound (t : Fin 3) : Finset FHEdge :=
  Finset.univ.filter (fun e => fhRound e = t)

/-- The three static rounds are disjoint and cover all six edges. -/
lemma fh_rounds_pairwise_disjoint :
    ∀ a b : Fin 3, a ≠ b → Disjoint (fhEdgesInRound a) (fhEdgesInRound b) := by
  decide

/-- Source contract for `QecReproduction.fh_rounds_cover` with the stated hypotheses. -/
lemma fh_rounds_cover :
    (Finset.univ : Finset (Fin 3)).biUnion fhEdgesInRound = Finset.univ := by
  decide

/-- Source contract for `QecReproduction.fh_round_card` with the stated hypotheses. -/
lemma fh_round_card (t : Fin 3) : (fhEdgesInRound t).card = 2 := by
  fin_cases t <;> decide

/-- Every edge has the expected color/round label. -/
lemma fh_color_matches_round (e : FHEdge) :
    fhColor e = match fhRound e with
      | 0 => r
      | 1 => g
      | 2 => b := by
  fin_cases e <;> decide

/-- The scaffold has no hidden extra edge: the six edges are exactly the
edge type, while the endpoint table records the open hexagon. -/
lemma fh_vertices_and_edges :
    Fintype.card FHVertex = 6 ∧ Fintype.card FHEdge = 6 := by
  decide


namespace FloquetBulk

/-- Vertices of the 2x2 periodic honeycomb patch: sublattice `s`, cell
coordinates `(i,j)` in `Fin 2 × Fin 2`. -/
abbrev HBVertex := Fin 2 × Fin 2 × Fin 2

/-- Twelve colored edges: four A-cells times three colors. -/
abbrev HBEdge := Fin 12

/-- Endpoints of the twelve edges.  The three A-to-B offsets are
`(0,0)`, `(-1,0)`, `(0,-1)` modulo two. -/
def hbEndpoint : HBEdge → HBVertex × HBVertex
  | 0 => ((0, 0, 0), (1, 0, 0))
  | 1 => ((0, 0, 0), (1, 1, 0))
  | 2 => ((0, 0, 0), (1, 0, 1))
  | 3 => ((0, 0, 1), (1, 0, 1))
  | 4 => ((0, 0, 1), (1, 1, 1))
  | 5 => ((0, 0, 1), (1, 0, 0))
  | 6 => ((0, 1, 0), (1, 1, 0))
  | 7 => ((0, 1, 0), (1, 0, 0))
  | 8 => ((0, 1, 0), (1, 1, 1))
  | 9 => ((0, 1, 1), (1, 1, 1))
  | 10 => ((0, 1, 1), (1, 0, 1))
  | 11 => ((0, 1, 1), (1, 1, 0))

/-- Round/color of an edge. -/
def hbRound (e : HBEdge) : Fin 3 :=
  ⟨e.val % 3, Nat.mod_lt e.val (by decide)⟩

/-- Edges measured in one round. -/
def hbEdgesInRound (t : Fin 3) : Finset HBEdge :=
  Finset.univ.filter (fun e => hbRound e = t)

def hbIncident (v : HBVertex) (e : HBEdge) : Prop :=
  v = (hbEndpoint e).1 ∨ v = (hbEndpoint e).2

instance hbIncidentDecidable (v : HBVertex) (e : HBEdge) : Decidable (hbIncident v e) := by
  unfold hbIncident
  infer_instance

def hbShareVertex (e₁ e₂ : HBEdge) : Prop :=
  (hbEndpoint e₁).1 = (hbEndpoint e₂).1 ∨
  (hbEndpoint e₁).1 = (hbEndpoint e₂).2 ∨
  (hbEndpoint e₁).2 = (hbEndpoint e₂).1 ∨
  (hbEndpoint e₁).2 = (hbEndpoint e₂).2

instance hbShareVertexDecidable (e₁ e₂ : HBEdge) : Decidable (hbShareVertex e₁ e₂) := by
  unfold hbShareVertex
  infer_instance

/-- Three rounds partition the twelve edges. -/
lemma hb_rounds_disjoint :
    ∀ a b : Fin 3, a ≠ b →
      Disjoint (hbEdgesInRound a) (hbEdgesInRound b) := by
  decide

/-- Source contract for `QecReproduction.FloquetBulk.hb_rounds_cover` with the stated hypotheses. -/
lemma hb_rounds_cover :
    (Finset.univ : Finset (Fin 3)).biUnion hbEdgesInRound = Finset.univ := by
  decide

/-- Source contract for `QecReproduction.FloquetBulk.hb_round_card` with the stated hypotheses. -/
lemma hb_round_card (t : Fin 3) : (hbEdgesInRound t).card = 4 := by
  fin_cases t <;> decide

/-- Every round is a matching: distinct edges in the same round have no
common endpoint. -/
lemma hb_round_matching :
    ∀ t : Fin 3, ∀ e₁ e₂ : HBEdge,
      e₁ ∈ hbEdgesInRound t → e₂ ∈ hbEdgesInRound t →
      e₁ ≠ e₂ → ¬ hbShareVertex e₁ e₂ := by
  decide

/-- The honeycomb incidence condition: at each vertex and each round, exactly
one measured edge touches the vertex. -/
lemma hb_vertex_round_card (v : HBVertex) (t : Fin 3) :
    ((hbEdgesInRound t).filter (fun e => hbIncident v e)).card = 1 := by
  fin_cases v <;> fin_cases t <;> decide

/-- Four hexagonal face boundaries of the 2x2 torus. -/
def hbFaceEdges : Fin 4 → Finset HBEdge
  | 0 => {0, 1, 3, 5, 10, 11}
  | 1 => {0, 2, 3, 4, 7, 8}
  | 2 => {1, 2, 6, 8, 9, 10}
  | 3 => {4, 5, 6, 7, 9, 11}

/-- Source contract for `QecReproduction.FloquetBulk.hb_face_card` with the stated hypotheses. -/
lemma hb_face_card (f : Fin 4) : (hbFaceEdges f).card = 6 := by
  fin_cases f <;> decide

/-- Static check support: every hexagonal face boundary meets every
measurement round in exactly two edges.  This is a support-level parity
statement, not a Pauli-operator construction. -/
lemma hb_face_round_count (f : Fin 4) (t : Fin 3) :
    (hbFaceEdges f ∩ hbEdgesInRound t).card = 2 := by
  fin_cases f <;> fin_cases t <;> decide

/-- Source contract for `QecReproduction.FloquetBulk.hb_face_round_even` with the stated hypotheses. -/
lemma hb_face_round_even (f : Fin 4) (t : Fin 3) :
    Even ((hbFaceEdges f ∩ hbEdgesInRound t).card) := by
  rw [hb_face_round_count]
  norm_num

/-- Static candidate for a non-face six-cycle.  This is deliberately only a
candidate: no logical, commutation, distance, or decoder assertion is made. -/
def hbLogicalCandidate : Finset HBEdge := {0, 1, 4, 5, 6, 8}

/-- Source contract for `QecReproduction.FloquetBulk.hbLogicalCandidate_card` with the stated hypotheses. -/
lemma hbLogicalCandidate_card : hbLogicalCandidate.card = 6 := by
  decide

/-- Source contract for `QecReproduction.FloquetBulk.hbLogicalCandidate_not_face` with the stated hypotheses. -/
lemma hbLogicalCandidate_not_face (f : Fin 4) :
    hbLogicalCandidate ≠ hbFaceEdges f := by
  fin_cases f <;> decide


/-! ### Static Pauli/check layer -/

inductive HBPauli
  | I
  | X
  | Z
  | Y
  deriving DecidableEq, Repr

open HBPauli

/-- Anticommuting pairs for the Pauli layer.  Identical non-identity
letters commute; `I` is the identity. -/
def hbPauliAnti : HBPauli → HBPauli → Bool
  | I, _ => false
  | _, I => false
  | X, X => false
  | Z, Z => false
  | Y, Y => false
  | _, _ => true

/-- A fixed bookkeeping Pauli label on the twelve edge qubits.  It is not a
global stabilizer assignment; check operators are defined separately below. -/
def hbEdgePauli : HBEdge → HBPauli
  | 0 => X
  | 1 => Z
  | 2 => Y
  | 3 => X
  | 4 => Z
  | 5 => Y
  | 6 => X
  | 7 => Z
  | 8 => Y
  | 9 => X
  | 10 => Z
  | 11 => Y

/-- Static checks: vertex star checks (Z type) and hexagonal face checks
(X type).  This is a deliberately simple commuting static layer; it is not
the edge-measurement schedule of a full Floquet code. -/
inductive HBCheck
  | vertex (v : HBVertex)
  | face (f : Fin 4)
  deriving DecidableEq, Fintype, Repr

def hbCheckSupport : HBCheck → Finset HBEdge
  | HBCheck.vertex v => Finset.univ.filter (fun e => hbIncident v e)
  | HBCheck.face f => hbFaceEdges f

def hbCheckPauli : HBCheck → HBEdge → HBPauli
  | HBCheck.vertex v => fun e => if hbIncident v e then Z else I
  | HBCheck.face f => fun e => if e ∈ hbFaceEdges f then X else I

def hbChecksInRound (_ : Fin 3) : Finset HBCheck := Finset.univ

def hbCheckCommute (c d : HBCheck) : Prop :=
  ((Finset.univ.filter (fun e => hbPauliAnti (hbCheckPauli c e) (hbCheckPauli d e))).card % 2 = 0)

instance (c d : HBCheck) : Decidable (hbCheckCommute c d) := by
  unfold hbCheckCommute
  infer_instance

/-- Source contract for `QecReproduction.FloquetBulk.hb_edge_pauli_total` with the stated hypotheses. -/
lemma hb_edge_pauli_total (e : HBEdge) :
    hbEdgePauli e = X ∨ hbEdgePauli e = Z ∨ hbEdgePauli e = Y := by
  fin_cases e <;> decide

/-- Source contract for `QecReproduction.FloquetBulk.hb_vertex_support_card` with the stated hypotheses. -/
lemma hb_vertex_support_card (v : HBVertex) :
    (hbCheckSupport (HBCheck.vertex v)).card = 3 := by
  fin_cases v <;> decide

/-- Source contract for `QecReproduction.FloquetBulk.hb_face_support_card` with the stated hypotheses. -/
lemma hb_face_support_card (f : Fin 4) :
    (hbCheckSupport (HBCheck.face f)).card = 6 := by
  fin_cases f <;> decide

/-- Source contract for `QecReproduction.FloquetBulk.hb_check_count` with the stated hypotheses. -/
lemma hb_check_count (r : Fin 3) : (hbChecksInRound r).card = 12 := by
  fin_cases r <;> decide

/-- All static checks commute: vertex-vertex and face-face are same-type
overlaps, while vertex-face overlaps are two edge positions. -/
theorem hb_check_commute (c d : HBCheck) : hbCheckCommute c d := by
  fin_cases c <;> fin_cases d <;> decide

/-- Source contract for `QecReproduction.FloquetBulk.hb_same_round_commute` with the stated hypotheses. -/
theorem hb_same_round_commute (r : Fin 3) :
    ∀ c d : HBCheck, c ∈ hbChecksInRound r → d ∈ hbChecksInRound r →
      hbCheckCommute c d := by
  intro c d hc hd
  exact hb_check_commute c d

/-- Static instantaneous check set after round `r`.  This is only a set of
checks, not a dynamically evolved stabilizer group. -/
def hbInstantaneousChecks (r : Fin 3) : Finset HBCheck := hbChecksInRound r

/-- Source contract for `QecReproduction.FloquetBulk.hb_instantaneous_commute` with the stated hypotheses. -/
theorem hb_instantaneous_commute (r : Fin 3) :
    ∀ c d : HBCheck, c ∈ hbInstantaneousChecks r →
      d ∈ hbInstantaneousChecks r → hbCheckCommute c d := by
  intro c d hc hd
  exact hb_check_commute c d

/-- The static instantaneous check set is the same in every round; this is a
static abstraction, not a time-evolution claim.  Adjacent-round commutation is
therefore the same finite statement. -/
theorem hb_adjacent_round_commute (r : Fin 3) :
    ∀ c d : HBCheck, c ∈ hbChecksInRound r →
      d ∈ hbChecksInRound ⟨(r.val + 1) % 3, Nat.mod_lt _ (by decide)⟩ →
      hbCheckCommute c d := by
  intro c d hc hd
  exact hb_check_commute c d

end FloquetBulk


namespace FloquetOpen

open FloquetBulk

/-- Ten vertices of the two-hexagon open patch.  Vertices 0 and 1 are the
shared interior edge endpoints; vertices 2..9 lie on the boundary. -/
abbrev HOVertex := Fin 10

/-- Eleven edges: six on the left hexagon and six on the right, sharing one. -/
abbrev HOEdge := Fin 11

/-- Two hexagonal faces. -/
abbrev HOFace := Fin 2

def hoEndpoint : HOEdge → HOVertex × HOVertex
  | 0 => (0, 1)
  | 1 => (1, 2)
  | 2 => (2, 3)
  | 3 => (3, 4)
  | 4 => (4, 5)
  | 5 => (5, 0)
  | 6 => (0, 9)
  | 7 => (9, 8)
  | 8 => (8, 7)
  | 9 => (7, 6)
  | 10 => (6, 1)

/-- Three-edge coloring: every degree-3 interior vertex sees all three colors;
each degree-2 boundary vertex sees two colors. -/
def hoColor : HOEdge → Fin 3
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 0
  | 4 => 1
  | 5 => 2
  | 6 => 1
  | 7 => 2
  | 8 => 0
  | 9 => 1
  | 10 => 2

def hoEdgesInRound (t : Fin 3) : Finset HOEdge :=
  Finset.univ.filter (fun e => hoColor e = t)

def hoIncident (v : HOVertex) (e : HOEdge) : Prop :=
  v = (hoEndpoint e).1 ∨ v = (hoEndpoint e).2

def hoShareVertex (e₁ e₂ : HOEdge) : Prop :=
  (hoEndpoint e₁).1 = (hoEndpoint e₂).1 ∨
  (hoEndpoint e₁).1 = (hoEndpoint e₂).2 ∨
  (hoEndpoint e₁).2 = (hoEndpoint e₂).1 ∨
  (hoEndpoint e₁).2 = (hoEndpoint e₂).2

instance hoIncidentDecidable (v : HOVertex) (e : HOEdge) : Decidable (hoIncident v e) := by
  unfold hoIncident
  infer_instance

instance hoShareVertexDecidable (e₁ e₂ : HOEdge) : Decidable (hoShareVertex e₁ e₂) := by
  unfold hoShareVertex
  infer_instance

/-- The two hexagonal face boundaries. -/
def hoFaceEdges : HOFace → Finset HOEdge
  | 0 => {0, 1, 2, 3, 4, 5}
  | 1 => {0, 6, 7, 8, 9, 10}

/-- The boundary of the open patch: all edges except the shared interior edge. -/
def hoBoundaryEdges : Finset HOEdge := {1, 2, 3, 4, 5, 6, 7, 8, 9, 10}

/-- Source contract for `QecReproduction.FloquetOpen.ho_boundary_card` with the stated hypotheses. -/
lemma ho_boundary_card : hoBoundaryEdges.card = 10 := by decide

/-- Source contract for `QecReproduction.FloquetOpen.ho_interior_degree` with the stated hypotheses. -/
lemma ho_interior_degree (v : Fin 2) :
    (Finset.univ.filter (fun e => hoIncident ⟨v.val, by omega⟩ e)).card = 3 := by
  fin_cases v <;> decide

/-- Source contract for `QecReproduction.FloquetOpen.ho_boundary_degree` with the stated hypotheses. -/
lemma ho_boundary_degree (v : HOVertex) (hv : 2 ≤ v.val) :
    (Finset.univ.filter (fun e => hoIncident v e)).card = 2 := by
  fin_cases v <;> simp_all <;> decide

/-- Source contract for `QecReproduction.FloquetOpen.ho_rounds_disjoint` with the stated hypotheses. -/
lemma ho_rounds_disjoint :
    ∀ a b : Fin 3, a ≠ b → Disjoint (hoEdgesInRound a) (hoEdgesInRound b) := by
  decide

/-- Source contract for `QecReproduction.FloquetOpen.ho_rounds_cover` with the stated hypotheses. -/
lemma ho_rounds_cover :
    (Finset.univ : Finset (Fin 3)).biUnion hoEdgesInRound = Finset.univ := by
  decide

/-- Source contract for `QecReproduction.FloquetOpen.ho_round_card` with the stated hypotheses. -/
lemma ho_round_card (t : Fin 3) :
    (hoEdgesInRound t).card = 3 ∨ (hoEdgesInRound t).card = 4 := by
  fin_cases t <;> decide

/-- Source contract for `QecReproduction.FloquetOpen.ho_round_matching` with the stated hypotheses. -/
lemma ho_round_matching :
    ∀ t : Fin 3, ∀ e₁ e₂ : HOEdge,
      e₁ ∈ hoEdgesInRound t → e₂ ∈ hoEdgesInRound t →
      e₁ ≠ e₂ → ¬ hoShareVertex e₁ e₂ := by
  decide

/-- Source contract for `QecReproduction.FloquetOpen.ho_interior_round_card` with the stated hypotheses. -/
lemma ho_interior_round_card (v : Fin 2) (t : Fin 3) :
    ((hoEdgesInRound t).filter (fun e => hoIncident ⟨v.val, by omega⟩ e)).card = 1 := by
  fin_cases v <;> fin_cases t <;> decide

/-- A boundary vertex has one incident measured edge in exactly two rounds,
and none in the remaining round.  The finite table is made explicit by the
following disjunction. -/
lemma ho_boundary_round_card (v : HOVertex) (hv : 2 ≤ v.val) (t : Fin 3) :
    ((hoEdgesInRound t).filter (fun e => hoIncident v e)).card = 1 ∨
      ((hoEdgesInRound t).filter (fun e => hoIncident v e)).card = 0 := by
  fin_cases v <;> simp_all <;> fin_cases t <;> decide

/-- Source contract for `QecReproduction.FloquetOpen.ho_face_card` with the stated hypotheses. -/
lemma ho_face_card (f : HOFace) : (hoFaceEdges f).card = 6 := by
  fin_cases f <;> decide

/-- Source contract for `QecReproduction.FloquetOpen.ho_face_round_count` with the stated hypotheses. -/
lemma ho_face_round_count (f : HOFace) (t : Fin 3) :
    (hoFaceEdges f ∩ hoEdgesInRound t).card = 2 := by
  fin_cases f <;> fin_cases t <;> decide

/-- Source contract for `QecReproduction.FloquetOpen.ho_face_round_even` with the stated hypotheses. -/
lemma ho_face_round_even (f : HOFace) (t : Fin 3) :
    Even ((hoFaceEdges f ∩ hoEdgesInRound t).card) := by
  rw [ho_face_round_count]
  norm_num

/-- Edge-to-face incidence: the shared edge has two incident faces; every
boundary edge has exactly one. -/
lemma ho_edge_face_card (e : HOEdge) :
    ((Finset.univ : Finset HOFace).filter (fun f => e ∈ hoFaceEdges f)).card =
      if e = 0 then 2 else 1 := by
  fin_cases e <;> decide

/-- The outer boundary path is a static logical candidate only. -/
def hoLogicalCandidate : Finset HOEdge := hoBoundaryEdges

/-- Source contract for `QecReproduction.FloquetOpen.hoLogicalCandidate_card` with the stated hypotheses. -/
lemma hoLogicalCandidate_card : hoLogicalCandidate.card = 10 := by
  decide

/-! ### Static Pauli/check layer for the open patch -/

/-- Interior vertex-Z checks, boundary vertex-Z checks, and face-X checks. -/
inductive HOCheck
  | interior (v : Fin 2)
  | boundary (b : Fin 8)
  | face (f : HOFace)
  deriving DecidableEq, Fintype, Repr

def hoInteriorSupport : Fin 2 → Finset HOEdge
  | 0 => {0, 5, 6}
  | 1 => {0, 1, 10}

def hoBoundaryVertex (b : Fin 8) : HOVertex :=
  ⟨b.val + 2, by omega⟩

def hoBoundarySupport : Fin 8 → Finset HOEdge
  | 0 => {1, 2}
  | 1 => {2, 3}
  | 2 => {3, 4}
  | 3 => {4, 5}
  | 4 => {9, 10}
  | 5 => {8, 9}
  | 6 => {7, 8}
  | 7 => {6, 7}

def hoCheckSupport : HOCheck → Finset HOEdge
  | HOCheck.interior v => hoInteriorSupport v
  | HOCheck.boundary bb => hoBoundarySupport bb
  | HOCheck.face f => hoFaceEdges f

/-- Deliberately simple static Pauli layer: every check is X-type.  The
edge labels above are bookkeeping labels, not a claim about a standard
round-dependent Floquet edge measurement. -/
def hoCheckPauli : HOCheck → HOEdge → HBPauli
  | c => fun e => if e ∈ hoCheckSupport c then HBPauli.X else HBPauli.I

/-- The static checks used in every round. -/
def hoChecksInRound (_ : Fin 3) : Finset HOCheck := Finset.univ

def hoInstantaneousChecks (r : Fin 3) : Finset HOCheck := hoChecksInRound r

def hoCheckCommute (c d : HOCheck) : Prop :=
  ((Finset.univ.filter (fun e => hbPauliAnti (hoCheckPauli c e) (hoCheckPauli d e))).card % 2 = 0)

instance (c d : HOCheck) : Decidable (hoCheckCommute c d) := by
  unfold hoCheckCommute
  infer_instance

/-- Source contract for `QecReproduction.FloquetOpen.ho_check_count` with the stated hypotheses. -/
lemma ho_check_count (r : Fin 3) : (hoChecksInRound r).card = 12 := by
  fin_cases r <;> decide

/-- Source contract for `QecReproduction.FloquetOpen.ho_interior_support_card` with the stated hypotheses. -/
lemma ho_interior_support_card (v : Fin 2) :
    (hoCheckSupport (HOCheck.interior v)).card = 3 := by
  fin_cases v <;> simp [hoCheckSupport, hoInteriorSupport]

/-- Source contract for `QecReproduction.FloquetOpen.ho_boundary_support_card` with the stated hypotheses. -/
lemma ho_boundary_support_card (bb : Fin 8) :
    (hoCheckSupport (HOCheck.boundary bb)).card = 2 := by
  fin_cases bb <;> simp [hoCheckSupport, hoBoundarySupport]

/-- Source contract for `QecReproduction.FloquetOpen.ho_face_support_card` with the stated hypotheses. -/
lemma ho_face_support_card (f : HOFace) :
    (hoCheckSupport (HOCheck.face f)).card = 6 := by
  fin_cases f <;> simp [hoCheckSupport, hoFaceEdges]

/-- Source contract for `QecReproduction.FloquetOpen.hoCheckPauli_anti_false` with the stated hypotheses. -/
lemma hoCheckPauli_anti_false (c d : HOCheck) (e : HOEdge) :
    hbPauliAnti (hoCheckPauli c e) (hoCheckPauli d e) = false := by
  unfold hoCheckPauli
  by_cases hc : e ∈ hoCheckSupport c <;>
    by_cases hd : e ∈ hoCheckSupport d <;>
      simp [hc, hd, hbPauliAnti]

/-- Source contract for `QecReproduction.FloquetOpen.ho_check_commute` with the stated hypotheses. -/
theorem ho_check_commute (c d : HOCheck) : hoCheckCommute c d := by
  unfold hoCheckCommute
  have h : (Finset.univ.filter (fun e : HOEdge =>
      hbPauliAnti (hoCheckPauli c e) (hoCheckPauli d e) = true)) = ∅ := by
    apply Finset.filter_false_of_mem
    intro e he
    rw [hoCheckPauli_anti_false]
    decide
  rw [h]
  simp

/-- Source contract for `QecReproduction.FloquetOpen.ho_same_round_commute` with the stated hypotheses. -/
theorem ho_same_round_commute (r : Fin 3) :
    ∀ c d : HOCheck, c ∈ hoChecksInRound r → d ∈ hoChecksInRound r →
      hoCheckCommute c d := by
  intro c d hc hd
  exact ho_check_commute c d

/-- Source contract for `QecReproduction.FloquetOpen.ho_adjacent_round_commute` with the stated hypotheses. -/
theorem ho_adjacent_round_commute (r : Fin 3) :
    ∀ c d : HOCheck, c ∈ hoChecksInRound r →
      d ∈ hoChecksInRound ⟨(r.val + 1) % 3, Nat.mod_lt _ (by decide)⟩ →
      hoCheckCommute c d := by
  intro c d hc hd
  exact ho_check_commute c d

/-- Source contract for `QecReproduction.FloquetOpen.ho_instantaneous_commute` with the stated hypotheses. -/
theorem ho_instantaneous_commute (r : Fin 3) :
    ∀ c d : HOCheck, c ∈ hoInstantaneousChecks r →
      d ∈ hoInstantaneousChecks r → hoCheckCommute c d := by
  intro c d hc hd
  exact ho_check_commute c d

end FloquetOpen


namespace FloquetTyped

open FloquetBulk
open FloquetOpen
open FloquetTyped

/-- Alternating round type: X, Z, X. -/
def hoRoundType (r : Fin 3) : HBPauli :=
  if r.val % 2 = 0 then HBPauli.X else HBPauli.Z

/-- The actual Pauli string of a static check in round `r`. -/
def hoCheckPauliRound (c : HOCheck) (r : Fin 3) : HOEdge → HBPauli :=
  fun e => if e ∈ hoCheckSupport c then hoRoundType r else HBPauli.I

def hoRoundCommute (c : HOCheck) (r : Fin 3) (d : HOCheck) (s : Fin 3) : Prop :=
  ((Finset.univ.filter (fun e =>
      hbPauliAnti (hoCheckPauliRound c r e) (hoCheckPauliRound d s e))).card % 2 = 0)

instance hoRoundCommuteDecidable (c : HOCheck) (r : Fin 3) (d : HOCheck) (s : Fin 3) :
    Decidable (hoRoundCommute c r d s) := by
  unfold hoRoundCommute
  infer_instance

/-- Source contract for `QecReproduction.FloquetTyped.hoRoundType_zero` with the stated hypotheses. -/
lemma hoRoundType_zero : hoRoundType 0 = HBPauli.X := by decide
/-- Source contract for `QecReproduction.FloquetTyped.hoRoundType_one` with the stated hypotheses. -/
lemma hoRoundType_one : hoRoundType 1 = HBPauli.Z := by decide
/-- Source contract for `QecReproduction.FloquetTyped.hoRoundType_two` with the stated hypotheses. -/
lemma hoRoundType_two : hoRoundType 2 = HBPauli.X := by decide

/-- Source contract for `QecReproduction.FloquetTyped.hoCheckPauliRound_anti_same` with the stated hypotheses. -/
lemma hoCheckPauliRound_anti_same (c d : HOCheck) (r : Fin 3) (e : HOEdge) :
    hbPauliAnti (hoCheckPauliRound c r e) (hoCheckPauliRound d r e) = false := by
  unfold hoCheckPauliRound hoRoundType
  by_cases hr : r.val % 2 = 0 <;>
    by_cases hc : e ∈ hoCheckSupport c <;>
      by_cases hd : e ∈ hoCheckSupport d <;>
        simp [hr, hc, hd, hbPauliAnti]

/-- Same-round commutation after replacing the all-X layer by the alternating
X/Z layer. -/
theorem ho_same_round_typed_commute (r : Fin 3) (c d : HOCheck) :
    hoRoundCommute c r d r := by
  unfold hoRoundCommute
  have h : (Finset.univ.filter (fun e : HOEdge =>
      hbPauliAnti (hoCheckPauliRound c r e) (hoCheckPauliRound d r e) = true)) = ∅ := by
    apply Finset.filter_false_of_mem
    intro e he
    rw [hoCheckPauliRound_anti_same]
    decide
  rw [h]
  simp

/-- Static instantaneous check set with the typed round layer.  It is still
only a set of checks, not a dynamically evolved stabilizer group. -/
def hoInstantaneousChecksTyped (_ : Fin 3) : Finset HOCheck := Finset.univ

/-- Source contract for `QecReproduction.FloquetTyped.ho_typed_instantaneous_commute` with the stated hypotheses. -/
theorem ho_typed_instantaneous_commute (r : Fin 3) :
    ∀ c d : HOCheck, c ∈ hoInstantaneousChecksTyped r →
      d ∈ hoInstantaneousChecksTyped r → hoRoundCommute c r d r := by
  intro c d hc hd
  exact ho_same_round_typed_commute r c d

/-- A concrete adjacent-round incompatibility in the open patch: the interior
check at vertex 0 is Z in round 1 and shares edge 5 with the boundary check
at vertex 5, which is X in round 0 (or vice versa). -/
lemma ho_cross_round_failure :
    ¬ hoRoundCommute (HOCheck.interior 0) 0 (HOCheck.boundary 3) 1 := by
  decide

end FloquetTyped


namespace FloquetEdge

open FloquetBulk
open FloquetOpen
open FloquetTyped

/-- A 2-body edge check acts on the two endpoint data qubits. -/
def hoEdgeCheckSupport (e : HOEdge) : Finset HOVertex :=
  {(hoEndpoint e).1, (hoEndpoint e).2}

/-- Endpoint roles for the oriented 2-body checks.  The orientation is the
endpoint order in `hoEndpoint`; roles are Z/Y rather than the color-uniform
X/Z convention. -/
def hoEdgeRoleA : HOEdge → HBPauli
  | 0 => HBPauli.Z
  | 1 => HBPauli.Z
  | 2 => HBPauli.Z
  | 3 => HBPauli.Z
  | 4 => HBPauli.Z
  | 5 => HBPauli.Z
  | 6 => HBPauli.Y
  | 7 => HBPauli.Z
  | 8 => HBPauli.Z
  | 9 => HBPauli.Z
  | 10 => HBPauli.Z

def hoEdgeRoleB : HOEdge → HBPauli
  | 0 => HBPauli.Y
  | 1 => HBPauli.Y
  | 2 => HBPauli.Y
  | 3 => HBPauli.Y
  | 4 => HBPauli.Y
  | 5 => HBPauli.Y
  | 6 => HBPauli.Y
  | 7 => HBPauli.Y
  | 8 => HBPauli.Y
  | 9 => HBPauli.Y
  | 10 => HBPauli.Z

def hoEdgeCheckPauli (e : HOEdge) (v : HOVertex) : HBPauli :=
  if v = (hoEndpoint e).1 then hoEdgeRoleA e
  else if v = (hoEndpoint e).2 then hoEdgeRoleB e
  else HBPauli.I

/-- The color class measured in one round. -/
def hoRoundEdgeChecks (r : Fin 3) : Finset HOEdge := hoEdgesInRound r

/-- Source contract for `QecReproduction.FloquetEdge.ho_edge_check_support_card` with the stated hypotheses. -/
lemma ho_edge_check_support_card (e : HOEdge) :
    (hoEdgeCheckSupport e).card = 2 := by
  fin_cases e <;> decide

/-- Source contract for `QecReproduction.FloquetEdge.hoEdgeCheckSupport_disjoint_of_not_share` with the stated hypotheses. -/
lemma hoEdgeCheckSupport_disjoint_of_not_share (e₁ e₂ : HOEdge)
    (h : ¬ hoShareVertex e₁ e₂) :
    Disjoint (hoEdgeCheckSupport e₁) (hoEdgeCheckSupport e₂) := by
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  simp [hoEdgeCheckSupport] at hv₁ hv₂
  exact h (by
    rcases hv₁ with h₁ | h₁ <;> rcases hv₂ with h₂ | h₂
    · exact Or.inl (h₁.symm.trans h₂)
    · exact Or.inr (Or.inl (h₁.symm.trans h₂))
    · exact Or.inr (Or.inr (Or.inl (h₁.symm.trans h₂)))
    · exact Or.inr (Or.inr (Or.inr (h₁.symm.trans h₂))))

/-- Source contract for `QecReproduction.FloquetEdge.hbPauliAnti_right_I` with the stated hypotheses. -/
lemma hbPauliAnti_right_I (p : HBPauli) : hbPauliAnti p HBPauli.I = false := by
  cases p <;> rfl

/-- Source contract for `QecReproduction.FloquetEdge.hbPauliAnti_left_I` with the stated hypotheses. -/
lemma hbPauliAnti_left_I (p : HBPauli) : hbPauliAnti HBPauli.I p = false := by
  cases p <;> rfl

/-- Same-round 2-body checks have disjoint supports, hence commute. -/
theorem ho_same_round_edge_commute (r : Fin 3) (e₁ e₂ : HOEdge)
    (h₁ : e₁ ∈ hoRoundEdgeChecks r) (h₂ : e₂ ∈ hoRoundEdgeChecks r)
    (hne : e₁ ≠ e₂) :
    ((Finset.univ.filter (fun v : HOVertex =>
      hbPauliAnti (hoEdgeCheckPauli e₁ v) (hoEdgeCheckPauli e₂ v))).card % 2 = 0) := by
  have hc₁ : hoColor e₁ = r := (Finset.mem_filter.mp h₁).2
  have hc₂ : hoColor e₂ = r := (Finset.mem_filter.mp h₂).2
  have hcolor : hoColor e₁ = hoColor e₂ := hc₁.trans hc₂.symm
  have hnot := ho_round_matching r e₁ e₂ h₁ h₂ hne
  have hdisj := hoEdgeCheckSupport_disjoint_of_not_share e₁ e₂ hnot
  have hanti : ∀ v : HOVertex,
      hbPauliAnti (hoEdgeCheckPauli e₁ v) (hoEdgeCheckPauli e₂ v) = false := by
    intro v
    by_cases hv₁ : v ∈ hoEdgeCheckSupport e₁
    · by_cases hv₂ : v ∈ hoEdgeCheckSupport e₂
      · exfalso
        exact (Finset.disjoint_left.mp hdisj hv₁) hv₂
      · have hv₂' : v ≠ (hoEndpoint e₂).1 ∧ v ≠ (hoEndpoint e₂).2 := by
          simpa [hoEdgeCheckSupport] using hv₂
        have hI : hoEdgeCheckPauli e₂ v = HBPauli.I := by
          simp [hoEdgeCheckPauli, hv₂'.1, hv₂'.2]
        rw [hI, hbPauliAnti_right_I]
    · have hv₁' : v ≠ (hoEndpoint e₁).1 ∧ v ≠ (hoEndpoint e₁).2 := by
        simpa [hoEdgeCheckSupport] using hv₁
      have hI : hoEdgeCheckPauli e₁ v = HBPauli.I := by
        simp [hoEdgeCheckPauli, hv₁'.1, hv₁'.2]
      rw [hI, hbPauliAnti_left_I]
  have hfilter : (Finset.univ.filter (fun v : HOVertex =>
      hbPauliAnti (hoEdgeCheckPauli e₁ v) (hoEdgeCheckPauli e₂ v) = true)) = ∅ := by
    apply Finset.filter_false_of_mem
    intro v hv
    rw [hanti v]
    decide
  rw [hfilter]
  simp
/-- A static face product: multiply the six edge checks on the boundary of a
face.  This is a finite Pauli-string definition; it is not yet asserted to be
a uniform X/Z stabilizer. -/
def hoPauliMul : HBPauli → HBPauli → HBPauli
  | HBPauli.I, p => p
  | p, HBPauli.I => p
  | HBPauli.X, HBPauli.X => HBPauli.I
  | HBPauli.Z, HBPauli.Z => HBPauli.I
  | HBPauli.Y, HBPauli.Y => HBPauli.I
  | HBPauli.X, HBPauli.Z => HBPauli.Y
  | HBPauli.Z, HBPauli.X => HBPauli.Y
  | HBPauli.X, HBPauli.Y => HBPauli.Z
  | HBPauli.Y, HBPauli.X => HBPauli.Z
  | HBPauli.Z, HBPauli.Y => HBPauli.X
  | HBPauli.Y, HBPauli.Z => HBPauli.X

def hoFaceEdgeList : HOFace → List HOEdge
  | 0 => [0, 1, 2, 3, 4, 5]
  | 1 => [0, 6, 7, 8, 9, 10]

def hoFaceProduct (f : HOFace) (v : HOVertex) : HBPauli :=
  (hoFaceEdgeList f).foldl
    (fun acc e => hoPauliMul acc (hoEdgeCheckPauli e v)) HBPauli.I

/-- The finite face product is a Pauli letter at every vertex. -/
lemma ho_face_product_pauli (f : HOFace) (v : HOVertex) :
    hoFaceProduct f v = HBPauli.I ∨ hoFaceProduct f v = HBPauli.X ∨
      hoFaceProduct f v = HBPauli.Z ∨ hoFaceProduct f v = HBPauli.Y := by
  fin_cases f <;> fin_cases v <;> decide

/-- With the endpoint-role refinement, both face products are uniformly X
on their six face vertices. -/
lemma ho_face_product_uniform_zero :
    hoFaceProduct 0 0 = HBPauli.X ∧ hoFaceProduct 0 1 = HBPauli.X ∧
    hoFaceProduct 0 2 = HBPauli.X ∧ hoFaceProduct 0 3 = HBPauli.X ∧
    hoFaceProduct 0 4 = HBPauli.X ∧ hoFaceProduct 0 5 = HBPauli.X := by
  decide

/-- Source contract for `QecReproduction.FloquetEdge.ho_face_product_uniform_one` with the stated hypotheses. -/
lemma ho_face_product_uniform_one :
    hoFaceProduct 1 0 = HBPauli.X ∧ hoFaceProduct 1 1 = HBPauli.X ∧
    hoFaceProduct 1 6 = HBPauli.X ∧ hoFaceProduct 1 7 = HBPauli.X ∧
    hoFaceProduct 1 8 = HBPauli.X ∧ hoFaceProduct 1 9 = HBPauli.X := by
  decide

def hoFaceProductCommute (f g : HOFace) : Prop :=
  ((Finset.univ.filter (fun v : HOVertex =>
    hbPauliAnti (hoFaceProduct f v) (hoFaceProduct g v))).card % 2 = 0)

instance (f g : HOFace) : Decidable (hoFaceProductCommute f g) := by
  unfold hoFaceProductCommute
  infer_instance

/-- Source contract for `QecReproduction.FloquetEdge.ho_face_products_commute` with the stated hypotheses. -/
lemma ho_face_products_commute (f g : HOFace) : hoFaceProductCommute f g := by
  fin_cases f <;> fin_cases g <;> decide




/-- Active-edge schedule for the single face A: the three color classes
restricted to the six edges of face A. -/
def hoFaceAActiveEdges : Fin 3 → Finset HOEdge
  | 0 => {0, 3}
  | 1 => {1, 4}
  | 2 => {2, 5}

/-- Source contract for `QecReproduction.FloquetEdge.ho_faceA_active_card` with the stated hypotheses. -/
lemma ho_faceA_active_card (r : Fin 3) : (hoFaceAActiveEdges r).card = 2 := by
  fin_cases r <;> decide

/-- Source contract for `QecReproduction.FloquetEdge.ho_faceA_active_subset_color` with the stated hypotheses. -/
lemma ho_faceA_active_subset_color (r : Fin 3) (e : HOEdge)
    (he : e ∈ hoFaceAActiveEdges r) : e ∈ hoEdgesInRound r := by
  fin_cases r <;> fin_cases e <;> simp_all [hoFaceAActiveEdges, hoEdgesInRound, hoColor]

/-- Source contract for `QecReproduction.FloquetEdge.ho_faceA_active_cover` with the stated hypotheses. -/
lemma ho_faceA_active_cover :
    ((Finset.univ : Finset (Fin 3)).biUnion hoFaceAActiveEdges) = hoFaceEdges 0 := by
  decide

/-- The active edge subset is a matching in every round. -/
lemma ho_faceA_active_matching (r : Fin 3) (e₁ e₂ : HOEdge)
    (h₁ : e₁ ∈ hoFaceAActiveEdges r) (h₂ : e₂ ∈ hoFaceAActiveEdges r)
    (hne : e₁ ≠ e₂) : ¬ hoShareVertex e₁ e₂ := by
  fin_cases r <;> fin_cases e₁ <;> fin_cases e₂ <;>
    simp [hoFaceAActiveEdges, hoShareVertex, hoEndpoint] at h₁ h₂ hne ⊢

/-- Face A product commutes with every edge check in the active schedule. -/
def hoFaceEdgeCommute (f : HOFace) (e : HOEdge) : Prop :=
  ((Finset.univ.filter (fun v : HOVertex =>
    hbPauliAnti (hoFaceProduct f v) (hoEdgeCheckPauli e v))).card % 2 = 0)

instance (f : HOFace) (e : HOEdge) : Decidable (hoFaceEdgeCommute f e) := by
  unfold hoFaceEdgeCommute
  infer_instance

/-- Source contract for `QecReproduction.FloquetEdge.ho_faceA_commutes_active` with the stated hypotheses. -/
lemma ho_faceA_commutes_active (r : Fin 3) (e : HOEdge)
    (he : e ∈ hoFaceAActiveEdges r) : hoFaceEdgeCommute 0 e := by
  fin_cases r <;> fin_cases e <;>
    simp [hoFaceAActiveEdges, hoFaceEdgeCommute, hoFaceProduct,
      hoFaceEdgeList, hoEdgeCheckPauli, hoEndpoint, hoEdgeRoleA, hoEdgeRoleB,
      hoPauliMul, hbPauliAnti] at he ⊢ <;> decide

/-- A concrete obstruction to including both faces in the same active
schedule: face B needs edge 6, but edge 6 has a one-endpoint Y/Z versus X
mismatch with the face-A X product. -/
lemma ho_face0_edge6_anticommute : ¬ hoFaceEdgeCommute 0 6 := by
  decide

/-- The union of the six face-A active edges is exactly the face-A boundary;
the face-B edge 6 is deliberately excluded. -/
lemma ho_faceA_edge6_not_active (r : Fin 3) : 6 ∉ hoFaceAActiveEdges r := by
  fin_cases r <;> decide

end FloquetEdge


namespace FloquetXZ

open FloquetBulk
open FloquetOpen
open FloquetEdge

/-- The clean {I,X,Z}-only endpoint convention: every active edge check is
X on both endpoints.  This is the X/Z-only special case; no Y endpoint roles. -/
def hoXZEdgePauli (e : HOEdge) (v : HOVertex) : HBPauli :=
  if v ∈ hoEdgeCheckSupport e then HBPauli.X else HBPauli.I

/-- Two-face active schedule: one edge from each face in every color round. -/
def hoXZActiveEdges : Fin 3 → Finset HOEdge
  | 0 => {0, 8}
  | 1 => {4, 6}
  | 2 => {2, 10}

/-- The three active edges on each face. -/
def hoXZFaceActiveEdges : HOFace → Finset HOEdge
  | 0 => {0, 2, 4}
  | 1 => {6, 8, 10}

def hoXZFaceActiveList : HOFace → List HOEdge
  | 0 => [0, 2, 4]
  | 1 => [6, 8, 10]

def hoXZFaceProduct (f : HOFace) (v : HOVertex) : HBPauli :=
  (hoXZFaceActiveList f).foldl
    (fun acc e => hoPauliMul acc (hoXZEdgePauli e v)) HBPauli.I

def hoXZFaceProductCommute (f g : HOFace) : Prop :=
  ((Finset.univ.filter (fun v : HOVertex =>
    hbPauliAnti (hoXZFaceProduct f v) (hoXZFaceProduct g v))).card % 2 = 0)

instance (f g : HOFace) : Decidable (hoXZFaceProductCommute f g) := by
  unfold hoXZFaceProductCommute
  infer_instance

def hoXZFaceEdgeCommute (f : HOFace) (e : HOEdge) : Prop :=
  ((Finset.univ.filter (fun v : HOVertex =>
    hbPauliAnti (hoXZFaceProduct f v) (hoXZEdgePauli e v))).card % 2 = 0)

instance (f : HOFace) (e : HOEdge) : Decidable (hoXZFaceEdgeCommute f e) := by
  unfold hoXZFaceEdgeCommute
  infer_instance

/-- Source contract for `QecReproduction.FloquetXZ.hoXZ_active_card` with the stated hypotheses. -/
lemma hoXZ_active_card (r : Fin 3) : (hoXZActiveEdges r).card = 2 := by
  fin_cases r <;> decide

/-- Source contract for `QecReproduction.FloquetXZ.hoXZ_active_subset_color` with the stated hypotheses. -/
lemma hoXZ_active_subset_color (r : Fin 3) (e : HOEdge)
    (he : e ∈ hoXZActiveEdges r) : e ∈ hoEdgesInRound r := by
  fin_cases r <;> fin_cases e <;> simp_all [hoXZActiveEdges, hoEdgesInRound, hoColor]

/-- Source contract for `QecReproduction.FloquetXZ.hoXZ_active_matching` with the stated hypotheses. -/
lemma hoXZ_active_matching (r : Fin 3) (e₁ e₂ : HOEdge)
    (h₁ : e₁ ∈ hoXZActiveEdges r) (h₂ : e₂ ∈ hoXZActiveEdges r)
    (hne : e₁ ≠ e₂) : ¬ hoShareVertex e₁ e₂ := by
  fin_cases r <;> fin_cases e₁ <;> fin_cases e₂ <;>
    simp [hoXZActiveEdges, hoShareVertex, hoEndpoint] at h₁ h₂ hne ⊢

/-- The active edges on face A are exactly {0,2,4}; on face B exactly {6,8,10}. -/
lemma hoXZ_face_active_edges_zero :
    (hoXZFaceActiveEdges 0).filter (fun e => e ∈ hoXZActiveEdges 0 ∨
      e ∈ hoXZActiveEdges 1 ∨ e ∈ hoXZActiveEdges 2) = {0, 2, 4} := by
  decide

/-- Source contract for `QecReproduction.FloquetXZ.hoXZ_face_active_edges_one` with the stated hypotheses. -/
lemma hoXZ_face_active_edges_one :
    (hoXZFaceActiveEdges 1).filter (fun e => e ∈ hoXZActiveEdges 0 ∨
      e ∈ hoXZActiveEdges 1 ∨ e ∈ hoXZActiveEdges 2) = {6, 8, 10} := by
  decide

/-- Source contract for `QecReproduction.FloquetXZ.hoXZ_faceProduct_uniform_zero` with the stated hypotheses. -/
lemma hoXZ_faceProduct_uniform_zero :
    hoXZFaceProduct 0 0 = HBPauli.X ∧ hoXZFaceProduct 0 1 = HBPauli.X ∧
    hoXZFaceProduct 0 2 = HBPauli.X ∧ hoXZFaceProduct 0 3 = HBPauli.X ∧
    hoXZFaceProduct 0 4 = HBPauli.X ∧ hoXZFaceProduct 0 5 = HBPauli.X := by
  decide

/-- Source contract for `QecReproduction.FloquetXZ.hoXZ_faceProduct_uniform_one` with the stated hypotheses. -/
lemma hoXZ_faceProduct_uniform_one :
    hoXZFaceProduct 1 0 = HBPauli.X ∧ hoXZFaceProduct 1 1 = HBPauli.X ∧
    hoXZFaceProduct 1 6 = HBPauli.X ∧ hoXZFaceProduct 1 7 = HBPauli.X ∧
    hoXZFaceProduct 1 8 = HBPauli.X ∧ hoXZFaceProduct 1 9 = HBPauli.X := by
  decide

/-- Source contract for `QecReproduction.FloquetXZ.hoXZ_faceProducts_commute` with the stated hypotheses. -/
lemma hoXZ_faceProducts_commute (f g : HOFace) : hoXZFaceProductCommute f g := by
  fin_cases f <;> fin_cases g <;> decide

/-- Source contract for `QecReproduction.FloquetXZ.hoXZFaceProduct_value` with the stated hypotheses. -/
lemma hoXZFaceProduct_value (f : HOFace) (v : HOVertex) :
    hoXZFaceProduct f v = HBPauli.I ∨ hoXZFaceProduct f v = HBPauli.X := by
  fin_cases f <;> fin_cases v <;> decide

/-- Source contract for `QecReproduction.FloquetXZ.hoXZEdgePauli_value` with the stated hypotheses. -/
lemma hoXZEdgePauli_value (e : HOEdge) (v : HOVertex) :
    hoXZEdgePauli e v = HBPauli.I ∨ hoXZEdgePauli e v = HBPauli.X := by
  fin_cases e <;> fin_cases v <;>
    simp [hoXZEdgePauli, hoEdgeCheckSupport, hoEndpoint]

/-- Source contract for `QecReproduction.FloquetXZ.hoXZ_face_commutes_active` with the stated hypotheses. -/
theorem hoXZ_face_commutes_active (f : HOFace) (r : Fin 3) (e : HOEdge)
    (_he : e ∈ hoXZActiveEdges r) : hoXZFaceEdgeCommute f e := by
  unfold hoXZFaceEdgeCommute
  have h : (Finset.univ.filter (fun v : HOVertex =>
      hbPauliAnti (hoXZFaceProduct f v) (hoXZEdgePauli e v) = true)) = ∅ := by
    apply Finset.filter_false_of_mem
    intro v hv
    rcases hoXZFaceProduct_value f v with hf | hf <;>
      rcases hoXZEdgePauli_value e v with he' | he' <;>
        simp [hf, he', hbPauliAnti]
  rw [h]
  simp

end FloquetXZ


namespace FloquetStatic

open FloquetBulk
open FloquetOpen
open FloquetEdge
open FloquetXZ

/-- The ten boundary-edge candidate interpreted as an X string on the whole
open patch (the boundary edges cover all ten vertices). -/
def hoBoundaryCandidatePauli (_ : HOVertex) : HBPauli := HBPauli.X

def hoCandidateEdgeCommute (e : HOEdge) : Prop :=
  ((Finset.univ.filter (fun v : HOVertex =>
    hbPauliAnti (hoBoundaryCandidatePauli v) (hoXZEdgePauli e v))).card % 2 = 0)

instance (e : HOEdge) : Decidable (hoCandidateEdgeCommute e) := by
  unfold hoCandidateEdgeCommute
  infer_instance

def hoCandidateFaceCommute (f : HOFace) : Prop :=
  ((Finset.univ.filter (fun v : HOVertex =>
    hbPauliAnti (hoBoundaryCandidatePauli v) (hoXZFaceProduct f v))).card % 2 = 0)

instance (f : HOFace) : Decidable (hoCandidateFaceCommute f) := by
  unfold hoCandidateFaceCommute
  infer_instance

/-- Source contract for `QecReproduction.FloquetStatic.hoBoundaryCandidate_commutes_edge` with the stated hypotheses. -/
lemma hoBoundaryCandidate_commutes_edge (e : HOEdge) : hoCandidateEdgeCommute e := by
  unfold hoCandidateEdgeCommute
  have h : (Finset.univ.filter (fun v : HOVertex =>
      hbPauliAnti (hoBoundaryCandidatePauli v) (hoXZEdgePauli e v) = true)) = ∅ := by
    apply Finset.filter_false_of_mem
    intro v hv
    rcases hoXZEdgePauli_value e v with he | he <;>
      simp [hoBoundaryCandidatePauli, he, hbPauliAnti]
  rw [h]
  simp

/-- Source contract for `QecReproduction.FloquetStatic.hoBoundaryCandidate_commutes_face` with the stated hypotheses. -/
lemma hoBoundaryCandidate_commutes_face (f : HOFace) : hoCandidateFaceCommute f := by
  unfold hoCandidateFaceCommute
  have h : (Finset.univ.filter (fun v : HOVertex =>
      hbPauliAnti (hoBoundaryCandidatePauli v) (hoXZFaceProduct f v) = true)) = ∅ := by
    apply Finset.filter_false_of_mem
    intro v hv
    rcases hoXZFaceProduct_value f v with hf | hf <;>
      simp [hoBoundaryCandidatePauli, hf, hbPauliAnti]
  rw [h]
  simp

/-- The alternative boundary segment candidate: X on the two endpoints of
edge 1.  It is only a static candidate; no logical property is claimed. -/
def hoBoundarySegmentVertices : Finset HOVertex := {(hoEndpoint 1).1, (hoEndpoint 1).2}

def hoBoundarySegmentPauli (v : HOVertex) : HBPauli :=
  if v ∈ hoBoundarySegmentVertices then HBPauli.X else HBPauli.I

/-- Source contract for `QecReproduction.FloquetStatic.hoBoundarySegment_card` with the stated hypotheses. -/
lemma hoBoundarySegment_card : hoBoundarySegmentVertices.card = 2 := by
  decide

end FloquetStatic


namespace FloquetZ

open FloquetBulk
open FloquetOpen
open FloquetEdge
open FloquetXZ

/-- Four independent Z-type static checks on the open patch.  They are
chosen to have even intersection with every active X edge check and both
face X products. -/
def hoZSupport : Fin 4 → Finset HOVertex
  | 0 => {7, 8}
  | 1 => {4, 5}
  | 2 => {2, 3}
  | 3 => {0, 1, 6, 9}

def hoZCheckPauli (z : Fin 4) (v : HOVertex) : HBPauli :=
  if v ∈ hoZSupport z then HBPauli.Z else HBPauli.I

/-- Source contract for `QecReproduction.FloquetZ.hoZSupport_card` with the stated hypotheses. -/
lemma hoZSupport_card (z : Fin 4) : (hoZSupport z).card = 2 ∨ (hoZSupport z).card = 4 := by
  fin_cases z <;> decide

/-- Every Z check has even overlap with every active X edge check. -/
lemma hoZ_commutes_active_edges (z : Fin 4) (r : Fin 3) (e : HOEdge)
    (he : e ∈ hoXZActiveEdges r) :
    Even ((hoZSupport z ∩ hoEdgeCheckSupport e).card) := by
  fin_cases z <;> fin_cases r <;> fin_cases e <;>
    simp [hoXZActiveEdges] at he <;> decide

/-- Vertex support of a face product. -/
def hoFaceVertexSupport (f : HOFace) : Finset HOVertex :=
  (hoFaceEdges f).biUnion (fun e => hoEdgeCheckSupport e)

/-- Every Z check has even overlap with both face X products. -/
lemma hoZ_commutes_faces (z : Fin 4) (f : HOFace) :
    Even ((hoZSupport z ∩ hoFaceVertexSupport f).card) := by
  fin_cases z <;> fin_cases f <;> decide

/-- Source contract for `QecReproduction.FloquetZ.hoZCheckPauli_anti` with the stated hypotheses. -/
lemma hoZCheckPauli_anti (z₁ z₂ : Fin 4) (v : HOVertex) :
    hbPauliAnti (hoZCheckPauli z₁ v) (hoZCheckPauli z₂ v) = false := by
  unfold hoZCheckPauli
  by_cases h₁ : v ∈ hoZSupport z₁ <;> by_cases h₂ : v ∈ hoZSupport z₂ <;>
    simp [h₁, h₂, hbPauliAnti]

/-- Z checks are all Z-type, hence mutually commute regardless of support. -/
theorem hoZ_checks_commute (z₁ z₂ : Fin 4) :
    ((Finset.univ.filter (fun v : HOVertex =>
      hbPauliAnti (hoZCheckPauli z₁ v) (hoZCheckPauli z₂ v))).card % 2 = 0) := by
  have h : (Finset.univ.filter (fun v : HOVertex =>
      hbPauliAnti (hoZCheckPauli z₁ v) (hoZCheckPauli z₂ v) = true)) = ∅ := by
    apply Finset.filter_false_of_mem
    intro v hv
    rw [hoZCheckPauli_anti]
    decide
  rw [h]
  simp

end FloquetZ


namespace FloquetBulkStatic

open FloquetBulk
open FloquetEdge

/-- Vertex support of a bulk face product. -/
def hbFaceVertexSupport (f : Fin 4) : Finset HBVertex :=
  (hbFaceEdges f).biUnion (fun e => {(hbEndpoint e).1, (hbEndpoint e).2})

/-- The X edge-check family: two active color-0 edges, plus face 0's X
six-vertex support. -/
inductive HBXCheck
  | edge (i : Fin 3)
  | face
  deriving DecidableEq, Fintype, Repr

def hbActiveXEdge : Fin 3 → HBEdge
  | 0 => 0
  | 1 => 3
  | 2 => 11

def hbXSupport : HBXCheck → Finset HBVertex
  | HBXCheck.edge i => {(hbEndpoint (hbActiveXEdge i)).1, (hbEndpoint (hbActiveXEdge i)).2}
  | HBXCheck.face => hbFaceVertexSupport 0

def hbXEdgePauli (e : HBEdge) (v : HBVertex) : HBPauli :=
  if v ∈ ({(hbEndpoint e).1, (hbEndpoint e).2} : Finset HBVertex) then HBPauli.X else HBPauli.I

/-- The face-0 matching: three active color-0 edges covering its six vertices. -/
def hbXFaceMatching : List HBEdge := [0, 3, 11]

def hbXFaceProduct (v : HBVertex) : HBPauli :=
  (hbXFaceMatching.foldl
    (fun acc e => hoPauliMul acc (hbXEdgePauli e v)) HBPauli.I)

/-- The face row is exactly the product of the three active 2-body X edge
checks, not merely a separately declared six-vertex support. -/
theorem hb_face0_product_eq :
    ∀ v : HBVertex, hbXFaceProduct v =
      if v ∈ hbFaceVertexSupport 0 then HBPauli.X else HBPauli.I := by
  intro v
  fin_cases v <;> simp [hbXFaceProduct, hbXFaceMatching, hbXEdgePauli,
    hoPauliMul, hbFaceVertexSupport, hbFaceEdges, hbEndpoint]

/-- Four Z edge checks, one on each of edges {0,3,8,11}. -/
def hbZEdge : Fin 4 → HBEdge
  | 0 => 0
  | 1 => 3
  | 2 => 8
  | 3 => 11

def hbZSupport (z : Fin 4) : Finset HBVertex :=
  {(hbEndpoint (hbZEdge z)).1, (hbEndpoint (hbZEdge z)).2}

/-- Source contract for `QecReproduction.FloquetBulkStatic.hb_activeX_matching` with the stated hypotheses. -/
lemma hb_activeX_matching (i j : Fin 3) (hij : i ≠ j) :
    ¬ hbShareVertex (hbActiveXEdge i) (hbActiveXEdge j) := by
  fin_cases i <;> fin_cases j <;> simp [hbActiveXEdge] at hij ⊢ <;> decide

/-- Source contract for `QecReproduction.FloquetBulkStatic.hbXZ_even` with the stated hypotheses. -/
lemma hbXZ_even (x : HBXCheck) (z : Fin 4) :
    Even ((hbXSupport x ∩ hbZSupport z).card) := by
  fin_cases x <;> fin_cases z <;> decide

/-- Source contract for `QecReproduction.FloquetBulkStatic.hbZ_same_type_commute` with the stated hypotheses. -/
lemma hbZ_same_type_commute (z₁ z₂ : Fin 4) :
    Even ((hbZSupport z₁ ∩ hbZSupport z₂).card) := by
  fin_cases z₁ <;> fin_cases z₂ <;> decide

end FloquetBulkStatic


namespace FloquetBulkGlobal

open FloquetBulk
open FloquetEdge
open FloquetBulkStatic

/-- A disjoint perfect-matching choice for all four hexagonal faces. -/
def hbFaceMatching : Fin 4 → List HBEdge
  | 0 => [0, 3, 11]
  | 1 => [2, 4, 7]
  | 2 => [1, 8, 10]
  | 3 => [5, 6, 9]

def hbXFaceSupport (f : Fin 4) : Finset HBVertex :=
  (hbFaceEdges f).biUnion (fun e => {(hbEndpoint e).1, (hbEndpoint e).2})

def hbXFaceProduct (f : Fin 4) (v : HBVertex) : HBPauli :=
  (hbFaceMatching f).foldl
    (fun acc e => hoPauliMul acc
      (if v ∈ ({(hbEndpoint e).1, (hbEndpoint e).2} : Finset HBVertex)
        then HBPauli.X else HBPauli.I)) HBPauli.I

/-- Each face product equals the corresponding six-vertex X row. -/
theorem hb_face_product_eq (f : Fin 4) (v : HBVertex) :
    hbXFaceProduct f v =
      if v ∈ hbXFaceSupport f then HBPauli.X else HBPauli.I := by
  fin_cases f <;> fin_cases v <;>
    simp [hbXFaceProduct, hbFaceMatching, hbXFaceSupport, hbFaceEdges,
      hbEndpoint, hoPauliMul]

inductive HBXCheckG
  | edge (e : HBEdge)
  | face (f : Fin 4)
  deriving DecidableEq, Fintype, Repr

def hbXSupportG : HBXCheckG → Finset HBVertex
  | HBXCheckG.edge e => {(hbEndpoint e).1, (hbEndpoint e).2}
  | HBXCheckG.face f => hbXFaceSupport f

/-- The single Z check for the global static accounting is the all-vertex
Z string. -/
def hbZSupportG : Finset HBVertex := Finset.univ

/-- Source contract for `QecReproduction.FloquetBulkGlobal.hbXSupportG_card_even` with the stated hypotheses. -/
lemma hbXSupportG_card_even (x : HBXCheckG) :
    Even ((hbXSupportG x ∩ hbZSupportG).card) := by
  fin_cases x <;> decide

/-- Source contract for `QecReproduction.FloquetBulkGlobal.hbZSupportG_card` with the stated hypotheses. -/
lemma hbZSupportG_card : hbZSupportG.card = 8 := by
  decide

/-- Z is a single check, so the Z sector has one generator; its intersection
with every X check is the full X support and is even. -/
lemma hb_global_XZ_even (x : HBXCheckG) :
    Even ((hbXSupportG x ∩ hbZSupportG).card) :=
  hbXSupportG_card_even x

end FloquetBulkGlobal


namespace FloquetDistance

open FloquetBulk
open FloquetBulkStatic

/-- The minimum-weight Z logical candidate for the face-0-only static code:
a single Z at vertex (0,1,0). -/
def hbZLogicalWitness : Finset HBVertex := {(0, 1, 0)}

/-- Source contract for `QecReproduction.FloquetDistance.hbZLogicalWitness_card` with the stated hypotheses. -/
lemma hbZLogicalWitness_card : hbZLogicalWitness.card = 1 := by
  decide

/-- The witness commutes with every X check of the face-0-only model. -/
lemma hbZLogicalWitness_commutes_X (x : HBXCheck) :
    Even ((hbXSupport x ∩ hbZLogicalWitness).card) := by
  fin_cases x <;> decide

end FloquetDistance

namespace FloquetDynamic

open FloquetBulk
open FloquetEdge
open FloquetXZ
open FloquetBulkStatic
open FloquetBulkGlobal

/-- The next round in the three-round periodic schedule. -/
def nextRound (r : Fin 3) : Fin 3 :=
  ⟨(r.val + 1) % 3, Nat.mod_lt _ (by decide)⟩

/-- Source contract for `QecReproduction.FloquetDynamic.nextRound_ne` with the stated hypotheses. -/
lemma nextRound_ne (r : Fin 3) : nextRound r ≠ r := by
  fin_cases r <;> decide

/-- A round result: one abstract `ZMod 2` measurement outcome per static
check.  This is a combinatorial record, not a quantum-state construction. -/
abbrev FloquetRoundResult := HBCheck → ZMod 2

/-- A three-round measurement history. -/
abbrev FloquetHistory := Fin 3 → FloquetRoundResult

/-- XOR (sum in `ZMod 2`) of the outcomes of a finite set of
`(round, check)` events. -/
def detectorValue (h : FloquetHistory)
    (events : Finset (Fin 3 × HBCheck)) : ZMod 2 :=
  ∑ e ∈ events, h e.1 e.2

/-- Candidate detector: the same static check in round `r` and the next
round.  The two check occurrences multiply to `P * P = I`; in the static
noiseless model their outcomes are therefore equal. -/
def sameCheckDetector (c : HBCheck) (r : Fin 3) : Finset (Fin 3 × HBCheck) :=
  {(r, c), (nextRound r, c)}

/-- Source contract for `QecReproduction.FloquetDynamic.sameCheckDetector_card` with the stated hypotheses. -/
lemma sameCheckDetector_card (c : HBCheck) (r : Fin 3) :
    (sameCheckDetector c r).card = 2 := by
  rw [sameCheckDetector]
  rw [Finset.card_pair]
  intro h
  exact nextRound_ne r (congrArg Prod.fst h).symm

/-- Static noiseless history assumption: a check has the same outcome in every
round.  This is the combinatorial shadow of measuring the same stabilizer
check in adjacent rounds; it is not a full quantum state model. -/
structure FloquetStaticHistory (h : FloquetHistory) : Prop where
  same_check_same_outcome : ∀ (c : HBCheck) (r s : Fin 3), h r c = h s c

/-- All `sameCheckDetector` candidates are deterministic in a static
noiseless history. -/
theorem sameCheckDetector_value_zero (h : FloquetHistory)
    (hh : FloquetStaticHistory h) (c : HBCheck) (r : Fin 3) :
    detectorValue h (sameCheckDetector c r) = 0 := by
  unfold detectorValue
  rw [sameCheckDetector]
  have hne : (r, c) ≠ (nextRound r, c) := by
    intro heq
    exact nextRound_ne r (congrArg Prod.fst heq).symm
  rw [Finset.sum_pair hne]
  change h r c + h (nextRound r) c = 0
  rw [hh.same_check_same_outcome c r (nextRound r)]
  exact CharTwo.add_self_eq_zero _

/-- There are `12` static checks and three adjacent round pairs, hence
`36` same-check candidate detectors. -/
lemma sameCheckDetector_index_card :
    Fintype.card (Fin 3 × HBCheck) = 36 := by
  have hc : Fintype.card HBCheck = 12 := by
    simpa [hbChecksInRound] using hb_check_count 0
  rw [Fintype.card_prod, hc]
  norm_num

/-! ### Face-edge detectors in the 2x2 bulk -/

/-- A vertex support as a `ZMod 2` bit vector. -/
abbrev HBXMask := HBVertex → ZMod 2

def hbXMaskOf (S : Finset HBVertex) : HBXMask :=
  fun v => if v ∈ S then 1 else 0

def hbEdgeMask (e : HBEdge) : HBXMask :=
  hbXMaskOf ({(hbEndpoint e).1, (hbEndpoint e).2} : Finset HBVertex)

/-- The face matching edges from the global bulk schedule.  Their three
2-body X checks multiply to the six-vertex face X product (proved by
`FloquetBulkGlobal.hb_face_product_eq`). -/
def hbFaceDetectorEdges (f : Fin 4) : Finset HBEdge :=
  (hbFaceMatching f).toFinset

/-- Sum of the edge-character outcomes for the matching edges of face `f`. -/
def hbFaceDetectorValue (chi : HBXMask →ₗ[ZMod 2] ZMod 2)
    (f : Fin 4) : ZMod 2 :=
  ∑ e ∈ hbFaceDetectorEdges f, chi (hbEdgeMask e)

/-- The matching edge masks sum to the face vertex-support mask.  The proof is
a finite check of the four face matchings. -/
lemma hbFaceDetector_mask_sum (f : Fin 4) :
    (∑ e ∈ hbFaceDetectorEdges f, hbEdgeMask e) =
      hbXMaskOf (hbFaceVertexSupport f) := by
  funext v
  fin_cases f <;> fin_cases v <;> decide

/-- The face-edge detector is exactly the X-character value of the face
stabilizer row. -/
lemma hbFaceDetectorValue_eq (chi : HBXMask →ₗ[ZMod 2] ZMod 2)
    (f : Fin 4) :
    hbFaceDetectorValue chi f =
      chi (hbXMaskOf (hbFaceVertexSupport f)) := by
  unfold hbFaceDetectorValue
  rw [← map_sum]
  rw [hbFaceDetector_mask_sum]

/-- Static detector criterion: if the face X row is a `+1` stabilizer in the
chosen X-character (`chi row = 0`), the XOR of the matching edge outcomes is
deterministic and equal to zero. -/
theorem hbFaceDetector_value_zero (chi : HBXMask →ₗ[ZMod 2] ZMod 2)
    (f : Fin 4)
    (hface : chi (hbXMaskOf (hbFaceVertexSupport f)) = 0) :
    hbFaceDetectorValue chi f = 0 := by
  rw [hbFaceDetectorValue_eq, hface]

/-- Four face-edge detector candidates in the 2x2 bulk, indexed by faces. -/
lemma hbFaceDetector_candidates :
    (Finset.univ : Finset (Fin 4)).card = 4 := by
  norm_num

/-- Round type for the bulk color schedule: X, Z, X. -/
def hbDynamicRoundType (r : Fin 3) : HBPauli :=
  if r.val % 2 = 0 then HBPauli.X else HBPauli.Z

/-- The bulk edges measured in a round are the color class `hbEdgesInRound`. -/
def hbMeasuredEdges (r : Fin 3) : Finset HBEdge := hbEdgesInRound r

/-- Source contract for `QecReproduction.FloquetDynamic.hbMeasuredEdges_card` with the stated hypotheses. -/
lemma hbMeasuredEdges_card (r : Fin 3) : (hbMeasuredEdges r).card = 4 := by
  simpa [hbMeasuredEdges] using hb_round_card r

/-- Source contract for `QecReproduction.FloquetDynamic.hbDynamicRoundType_zero` with the stated hypotheses. -/
lemma hbDynamicRoundType_zero : hbDynamicRoundType 0 = HBPauli.X := by decide
/-- Source contract for `QecReproduction.FloquetDynamic.hbDynamicRoundType_one` with the stated hypotheses. -/
lemma hbDynamicRoundType_one : hbDynamicRoundType 1 = HBPauli.Z := by decide
/-- Source contract for `QecReproduction.FloquetDynamic.hbDynamicRoundType_two` with the stated hypotheses. -/
lemma hbDynamicRoundType_two : hbDynamicRoundType 2 = HBPauli.X := by decide

/-- The round-dependent 2-body bulk edge check: the round type `X/Z/X` on
the two endpoints of the measured edge, identity elsewhere. -/
def hbDynamicEdgeCheck (r : Fin 3) (e : HBEdge) (v : HBVertex) : HBPauli :=
  if v = (hbEndpoint e).1 ∨ v = (hbEndpoint e).2 then
    hbDynamicRoundType r
  else HBPauli.I

/-- A static noiseless history: each check has a fixed outcome, repeated in
all three rounds.  This is the combinatorial static approximation used here. -/
def staticHistory (o : HBCheck → ZMod 2) : FloquetHistory :=
  fun _ c => o c

/-- Source contract for `QecReproduction.FloquetDynamic.staticHistory_round_independent` with the stated hypotheses. -/
lemma staticHistory_round_independent (o : HBCheck → ZMod 2) :
    FloquetStaticHistory (staticHistory o) := by
  constructor
  intro c r s
  rfl

/-- Fully static version of the same-check detector theorem. -/
theorem static_sameCheckDetector_value_zero (o : HBCheck → ZMod 2)
    (c : HBCheck) (r : Fin 3) :
    detectorValue (staticHistory o) (sameCheckDetector c r) = 0 :=
  sameCheckDetector_value_zero (staticHistory o)
    (staticHistory_round_independent o) c r

/-- Explicit four face-edge candidates in the global bulk schedule. -/
lemma hbFaceDetectorEdges_zero :
    hbFaceDetectorEdges 0 = ({0, 3, 11} : Finset HBEdge) := by decide
/-- Source contract for `QecReproduction.FloquetDynamic.hbFaceDetectorEdges_one` with the stated hypotheses. -/
lemma hbFaceDetectorEdges_one :
    hbFaceDetectorEdges 1 = ({2, 4, 7} : Finset HBEdge) := by decide
/-- Source contract for `QecReproduction.FloquetDynamic.hbFaceDetectorEdges_two` with the stated hypotheses. -/
lemma hbFaceDetectorEdges_two :
    hbFaceDetectorEdges 2 = ({1, 8, 10} : Finset HBEdge) := by decide
/-- Source contract for `QecReproduction.FloquetDynamic.hbFaceDetectorEdges_three` with the stated hypotheses. -/
lemma hbFaceDetectorEdges_three :
    hbFaceDetectorEdges 3 = ({5, 6, 9} : Finset HBEdge) := by decide

/-- An X-character state in which every bulk face X row has eigenvalue `+1`.
This is a static code-space condition, not a full quantum state model. -/
structure FloquetXCodeState where
  character : HBXMask →ₗ[ZMod 2] ZMod 2
  face_plus : ∀ f : Fin 4,
    character (hbXMaskOf (hbFaceVertexSupport f)) = 0

/-- In a static bulk X-code state, all four face-edge detectors are
deterministic and evaluate to zero. -/
theorem hbFaceDetector_value_zero_of_state (state : FloquetXCodeState)
    (f : Fin 4) :
    hbFaceDetectorValue state.character f = 0 :=
  hbFaceDetector_value_zero state.character f (state.face_plus f)

/-- A spacetime check: a finite list of `(round, static check)` measurement
events.  This is a combinatorial history object; it does not assert a
particular quantum state. -/
abbrev FloquetSpacetimeCheck := List (Fin 3 × HBCheck)

/-- Pauli product of a spacetime check on the bulk edge qubits.  The product
is evaluated pointwise with the already-defined Pauli letter multiplication;
phases are deliberately not tracked. -/
def spacetimeCheckProduct (d : FloquetSpacetimeCheck) : HBEdge → HBPauli :=
  d.foldl
    (fun acc event e => hoPauliMul (acc e) (hbCheckPauli event.2 e))
    (fun _ => HBPauli.I)

/-- XOR of the static check outcomes in a spacetime detector. -/
def spacetimeDetectorValue (h : FloquetHistory)
    (d : FloquetSpacetimeCheck) : ZMod 2 :=
  d.foldl (fun acc event => acc + h event.1 event.2) 0

/-- The same check in round `r` and the next round, as a list-valued
spacetime detector. -/
def sameCheckSpacetime (c : HBCheck) (r : Fin 3) : FloquetSpacetimeCheck :=
  [(r, c), (nextRound r, c)]

/-- Source contract for `QecReproduction.FloquetDynamic.hoPauliMul_left_I` with the stated hypotheses. -/
lemma hoPauliMul_left_I (p : HBPauli) : hoPauliMul HBPauli.I p = p := by
  cases p <;> rfl

/-- A check is idempotent as a phase-free Pauli letter. -/
lemma hbPauliMul_self (p : HBPauli) : hoPauliMul p p = HBPauli.I := by
  cases p <;> rfl

/-- The spacetime product of a check repeated twice is the identity Pauli
string.  This is the combinatorial `P * P = I` condition. -/
theorem sameCheckSpacetime_product_identity (c : HBCheck) (r : Fin 3) :
    spacetimeCheckProduct (sameCheckSpacetime c r) = (fun _ => HBPauli.I) := by
  funext e
  simp [spacetimeCheckProduct, sameCheckSpacetime, hoPauliMul_left_I,
    hbPauliMul_self]

/-- Static noiseless evaluation of a repeated-check spacetime detector. -/
theorem sameCheckSpacetime_detectorValue_zero (h : FloquetHistory)
    (hh : FloquetStaticHistory h) (c : HBCheck) (r : Fin 3) :
    spacetimeDetectorValue h (sameCheckSpacetime c r) = 0 := by
  unfold spacetimeDetectorValue
  simp [sameCheckSpacetime]
  have hsame := hh.same_check_same_outcome c r (nextRound r)
  change h r c + h (nextRound r) c = 0
  rw [hsame]
  exact CharTwo.add_self_eq_zero _

/-- State-independent in the static noiseless model: the detector is zero for
every static outcome assignment. -/
def FloquetDetectorDeterministic (d : FloquetSpacetimeCheck) : Prop :=
  ∀ o : HBCheck → ZMod 2,
    spacetimeDetectorValue (staticHistory o) d = 0

/-- Source contract for `QecReproduction.FloquetDynamic.sameCheckSpacetime_detectorDeterministic` with the stated hypotheses. -/
theorem sameCheckSpacetime_detectorDeterministic (c : HBCheck) (r : Fin 3) :
    FloquetDetectorDeterministic (sameCheckSpacetime c r) := by
  intro o
  exact sameCheckSpacetime_detectorValue_zero
    (staticHistory o) (staticHistory_round_independent o) c r

/-- Eight explicit bulk spacetime detectors: four face checks in round 0 and
the same four face checks in round 1, each paired with its next-round copy. -/
def hbExplicitSpacetimeDetectors : List FloquetSpacetimeCheck :=
  [ sameCheckSpacetime (HBCheck.face 0) 0,
    sameCheckSpacetime (HBCheck.face 1) 0,
    sameCheckSpacetime (HBCheck.face 2) 0,
    sameCheckSpacetime (HBCheck.face 3) 0,
    sameCheckSpacetime (HBCheck.face 0) 1,
    sameCheckSpacetime (HBCheck.face 1) 1,
    sameCheckSpacetime (HBCheck.face 2) 1,
    sameCheckSpacetime (HBCheck.face 3) 1 ]

/-- Source contract for `QecReproduction.FloquetDynamic.hbExplicitSpacetimeDetectors_length` with the stated hypotheses. -/
lemma hbExplicitSpacetimeDetectors_length :
    hbExplicitSpacetimeDetectors.length = 8 := by
  decide

/-- Every explicitly listed spacetime detector has identity product. -/
theorem hbExplicitSpacetimeDetectors_product_identity :
    ∀ d ∈ hbExplicitSpacetimeDetectors,
      spacetimeCheckProduct d = (fun _ => HBPauli.I) := by
  intro d hd
  simp [hbExplicitSpacetimeDetectors] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    apply sameCheckSpacetime_product_identity

/-- Every explicitly listed spacetime detector is deterministic in the static
noiseless model, with value zero. -/
theorem hbExplicitSpacetimeDetectors_value_zero (o : HBCheck → ZMod 2) :
    ∀ d ∈ hbExplicitSpacetimeDetectors,
      spacetimeDetectorValue (staticHistory o) d = 0 := by
  intro d hd
  simp [hbExplicitSpacetimeDetectors] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact sameCheckSpacetime_detectorDeterministic _ _ o

/-- There are at least eight explicit deterministic spacetime detectors. -/
theorem hbExplicitSpacetimeDetectors_count :
    hbExplicitSpacetimeDetectors.length = 8 ∧
      (∀ d ∈ hbExplicitSpacetimeDetectors,
        spacetimeCheckProduct d = (fun _ => HBPauli.I)) ∧
      (∀ (o : HBCheck → ZMod 2) d,
        d ∈ hbExplicitSpacetimeDetectors →
          spacetimeDetectorValue (staticHistory o) d = 0) := by
  exact ⟨hbExplicitSpacetimeDetectors_length,
    hbExplicitSpacetimeDetectors_product_identity,
    hbExplicitSpacetimeDetectors_value_zero⟩

/-- A raw round of edge outcomes for the bulk color schedule. -/
abbrev HBEdgeRoundResult := HBEdge → ZMod 2

/-- A three-round history of edge measurement outcomes. -/
abbrev HBEdgeHistory := Fin 3 → HBEdgeRoundResult

/-- XOR of a finite set of `(round, edge)` measurement outcomes. -/
def edgeDetectorValue (h : HBEdgeHistory)
    (events : Finset (Fin 3 × HBEdge)) : ZMod 2 :=
  ∑ e ∈ events, h e.1 e.2

/-- Edge outcomes induced by an X-character, used for the face-edge
detector.  The round argument is retained for the history interface; the
character value itself is round-independent. -/
def hbEdgeHistoryOfChar (chi : HBXMask →ₗ[ZMod 2] ZMod 2) : HBEdgeHistory :=
  fun _ e => chi (hbEdgeMask e)

/-- The face matching edges, tagged by their color round. -/
def hbFaceEdgeEvents (f : Fin 4) : Finset (Fin 3 × HBEdge) :=
  (hbFaceDetectorEdges f).image (fun e => (hbRound e, e))

/-- Source contract for `QecReproduction.FloquetDynamic.hbFaceEdgeEvents_sum` with the stated hypotheses. -/
lemma hbFaceEdgeEvents_sum (chi : HBXMask →ₗ[ZMod 2] ZMod 2) (f : Fin 4) :
    edgeDetectorValue (hbEdgeHistoryOfChar chi) (hbFaceEdgeEvents f) =
      ∑ e ∈ hbFaceDetectorEdges f, chi (hbEdgeMask e) := by
  unfold edgeDetectorValue hbEdgeHistoryOfChar hbFaceEdgeEvents
  rw [Finset.sum_image]
  intro a ha b hb h
  exact congrArg Prod.snd h

/-- The face-edge detector is exactly the XOR of the three matching-edge
measurement outcomes in the edge-history interface. -/
theorem hbFaceDetectorValue_eq_edgeDetector
    (chi : HBXMask →ₗ[ZMod 2] ZMod 2) (f : Fin 4) :
    hbFaceDetectorValue chi f =
      edgeDetectorValue (hbEdgeHistoryOfChar chi) (hbFaceEdgeEvents f) := by
  rw [hbFaceEdgeEvents_sum]
  rfl

/-! ### Error-event to detector incidence (finite combinatorial proxy) -/

/-- Error event kinds for the finite incidence model.  `dataX`/`dataZ` are
combinatorial data-error proxies; `measurement` flips a single local
measurement record.  No Pauli action on a Hilbert space is asserted here. -/
inductive FloquetErrorKind
  | none
  | dataX
  | dataZ
  | measurement
  deriving DecidableEq, Repr

/-- A finite error event attached to a measured bulk edge and a round. -/
structure FloquetErrorEvent where
  kind : FloquetErrorKind
  round : Fin 3
  edge : HBEdge
  deriving DecidableEq, Repr

/-- Select one of the four bulk faces for an edge (a deterministic proxy for
the face matching used by the incidence model). -/
def hbEdgeFace (e : HBEdge) : Fin 4 :=
  if e ∈ hbFaceMatching 0 then 0
  else if e ∈ hbFaceMatching 1 then 1
  else if e ∈ hbFaceMatching 2 then 2
  else 3

/-- The two recorded face-check detector slots: pair `0` uses rounds 0-1 and
pair `1` uses rounds 1-2. -/
def hbFaceDetectorAt (f : Fin 4) (slot : Fin 2) : FloquetSpacetimeCheck :=
  sameCheckSpacetime (HBCheck.face f) (if slot = 0 then 0 else 1)

/-- The finite detector-incidence map.  Data errors on internal round 1 hit
both temporal slots; data errors on the time boundaries r=0/r=2 hit one.
A measurement-result flip hits one slot.  The empty error kind hits none. -/
def flippedDetectors (ev : FloquetErrorEvent) : Finset FloquetSpacetimeCheck :=
  let f := hbEdgeFace ev.edge
  match ev.kind with
  | FloquetErrorKind.none => ∅
  | FloquetErrorKind.measurement =>
      if ev.round = 0 then {hbFaceDetectorAt f 0} else {hbFaceDetectorAt f 1}
  | FloquetErrorKind.dataX | FloquetErrorKind.dataZ =>
      if ev.round = 0 then {hbFaceDetectorAt f 0}
      else if ev.round = 1 then {hbFaceDetectorAt f 0, hbFaceDetectorAt f 1}
      else {hbFaceDetectorAt f 1}

/-- Source contract for `QecReproduction.FloquetDynamic.hbFaceDetectorAt_zero_ne_one` with the stated hypotheses. -/
lemma hbFaceDetectorAt_zero_ne_one (f : Fin 4) :
    hbFaceDetectorAt f 0 ≠ hbFaceDetectorAt f 1 := by
  fin_cases f <;> decide

/-- Source contract for `QecReproduction.FloquetDynamic.flippedDetectors_none` with the stated hypotheses. -/
theorem flippedDetectors_none (r : Fin 3) (e : HBEdge) :
    flippedDetectors ⟨FloquetErrorKind.none, r, e⟩ = ∅ := by
  simp [flippedDetectors]

/-- Source contract for `QecReproduction.FloquetDynamic.flippedDetectors_dataX_internal` with the stated hypotheses. -/
theorem flippedDetectors_dataX_internal (e : HBEdge) :
    (flippedDetectors ⟨FloquetErrorKind.dataX, 1, e⟩).card = 2 := by
  simp [flippedDetectors, hbFaceDetectorAt_zero_ne_one]

/-- Source contract for `QecReproduction.FloquetDynamic.flippedDetectors_dataZ_internal` with the stated hypotheses. -/
theorem flippedDetectors_dataZ_internal (e : HBEdge) :
    (flippedDetectors ⟨FloquetErrorKind.dataZ, 1, e⟩).card = 2 := by
  simp [flippedDetectors, hbFaceDetectorAt_zero_ne_one]

/-- Source contract for `QecReproduction.FloquetDynamic.flippedDetectors_dataX_boundary_zero` with the stated hypotheses. -/
theorem flippedDetectors_dataX_boundary_zero (e : HBEdge) :
    (flippedDetectors ⟨FloquetErrorKind.dataX, 0, e⟩).card = 1 := by
  simp [flippedDetectors]

/-- Source contract for `QecReproduction.FloquetDynamic.flippedDetectors_dataX_boundary_two` with the stated hypotheses. -/
theorem flippedDetectors_dataX_boundary_two (e : HBEdge) :
    (flippedDetectors ⟨FloquetErrorKind.dataX, 2, e⟩).card = 1 := by
  simp [flippedDetectors]

/-- Source contract for `QecReproduction.FloquetDynamic.flippedDetectors_dataZ_boundary_zero` with the stated hypotheses. -/
theorem flippedDetectors_dataZ_boundary_zero (e : HBEdge) :
    (flippedDetectors ⟨FloquetErrorKind.dataZ, 0, e⟩).card = 1 := by
  simp [flippedDetectors]

/-- Source contract for `QecReproduction.FloquetDynamic.flippedDetectors_dataZ_boundary_two` with the stated hypotheses. -/
theorem flippedDetectors_dataZ_boundary_two (e : HBEdge) :
    (flippedDetectors ⟨FloquetErrorKind.dataZ, 2, e⟩).card = 1 := by
  simp [flippedDetectors]

/-- Source contract for `QecReproduction.FloquetDynamic.flippedDetectors_measurement` with the stated hypotheses. -/
theorem flippedDetectors_measurement (r : Fin 3) (e : HBEdge) :
    (flippedDetectors ⟨FloquetErrorKind.measurement, r, e⟩).card = 1 := by
  by_cases h : r = 0 <;> simp [flippedDetectors, h]

/-- Equivalence of two error events is exactly equality of their finite
detector incidence.  This is the finite-instance consistency relation used in
this combinatorial layer. -/
def errorEquivalent (a b : FloquetErrorEvent) : Prop :=
  flippedDetectors a = flippedDetectors b

/-- Source contract for `QecReproduction.FloquetDynamic.errorEquivalent_iff_flippedDetectors_eq` with the stated hypotheses. -/
theorem errorEquivalent_iff_flippedDetectors_eq (a b : FloquetErrorEvent) :
    errorEquivalent a b ↔ flippedDetectors a = flippedDetectors b :=
  Iff.rfl

/-! ### Detector graph for the eight explicit face-pair detectors -/

/-- Eight detector-graph vertices: four faces times the two temporal slots. -/
def hbDetectorGraphVertex (v : Fin 8) : FloquetSpacetimeCheck :=
  hbFaceDetectorAt ⟨v.val / 2, by omega⟩ (if v.val % 2 = 0 then 0 else 1)

/-- The cycle successor on the eight detector vertices. -/
def hbDetectorGraphNext (v : Fin 8) : Fin 8 :=
  ⟨(v.val + 1) % 8, Nat.mod_lt _ (by decide)⟩

/-- The representative detector graph edges (an eight-cycle). -/
def hbDetectorGraphEdge (v : Fin 8) : Fin 8 × Fin 8 :=
  (v, hbDetectorGraphNext v)

def hbDetectorGraphEdges : Finset (Fin 8 × Fin 8) :=
  Finset.univ.image hbDetectorGraphEdge

/-- A graph vertex is incident to the two cycle edges adjacent to it. -/
def hbDetectorGraphDegree (v : Fin 8) : Nat :=
  (hbDetectorGraphEdges.filter (fun e => e.1 = v ∨ e.2 = v)).card

/-- A representative internal data-error maps to a graph edge; boundary and
measurement events are exposed through the half-edge map below. -/
def hbDetectorGraphEdgeIndex (ev : FloquetErrorEvent) : Fin 8 :=
  ⟨ev.edge.val % 8, Nat.mod_lt _ (by decide)⟩

def hbDetectorGraphEdgeOfEvent (ev : FloquetErrorEvent) :
    Option (Fin 8 × Fin 8) :=
  if ev.kind = FloquetErrorKind.dataX ∨ ev.kind = FloquetErrorKind.dataZ then
    if ev.round = 1 then
      some (hbDetectorGraphEdge (hbDetectorGraphEdgeIndex ev))
    else none
  else none

/-- Boundary/measurement events use a half-edge labelled by one vertex. -/
def hbDetectorGraphHalfEdgeOfEvent (ev : FloquetErrorEvent) : Option (Fin 8) :=
  if ev.kind = FloquetErrorKind.none then none
  else some (hbDetectorGraphEdgeIndex ev)

/-- Source contract for `QecReproduction.FloquetDynamic.hbDetectorGraphEdge_injective` with the stated hypotheses. -/
lemma hbDetectorGraphEdge_injective : Function.Injective hbDetectorGraphEdge := by
  intro a b h
  exact congrArg Prod.fst h

/-- Source contract for `QecReproduction.FloquetDynamic.hbDetectorGraph_vertices` with the stated hypotheses. -/
lemma hbDetectorGraph_vertices : Fintype.card (Fin 8) = 8 := by
  norm_num

/-- Source contract for `QecReproduction.FloquetDynamic.hbDetectorGraph_edge_count` with the stated hypotheses. -/
lemma hbDetectorGraph_edge_count : hbDetectorGraphEdges.card = 8 := by
  rw [hbDetectorGraphEdges,
    Finset.card_image_of_injective Finset.univ hbDetectorGraphEdge_injective]
  simp

/-- Source contract for `QecReproduction.FloquetDynamic.hbDetectorGraph_no_loop` with the stated hypotheses. -/
lemma hbDetectorGraph_no_loop :
    ∀ e ∈ hbDetectorGraphEdges, e.1 ≠ e.2 := by
  intro e he
  rw [hbDetectorGraphEdges] at he
  rcases Finset.mem_image.mp he with ⟨v, _hv, rfl⟩
  fin_cases v <;> decide

/-- Source contract for `QecReproduction.FloquetDynamic.hbDetectorGraph_no_parallel` with the stated hypotheses. -/
lemma hbDetectorGraph_no_parallel :
    ∀ e₁ ∈ hbDetectorGraphEdges, ∀ e₂ ∈ hbDetectorGraphEdges,
      e₁.1 = e₂.1 → e₁.2 = e₂.2 → e₁ = e₂ := by
  intro e₁ h₁ e₂ h₂ hfst hsnd
  exact Prod.ext hfst hsnd

/-- Source contract for `QecReproduction.FloquetDynamic.hbDetectorGraph_bipartite` with the stated hypotheses. -/
lemma hbDetectorGraph_bipartite :
    ∀ e ∈ hbDetectorGraphEdges, e.1.val % 2 ≠ e.2.val % 2 := by
  intro e he
  rw [hbDetectorGraphEdges] at he
  rcases Finset.mem_image.mp he with ⟨v, _hv, rfl⟩
  fin_cases v <;> decide

/-- Source contract for `QecReproduction.FloquetDynamic.hbDetectorGraph_degree_two` with the stated hypotheses. -/
lemma hbDetectorGraph_degree_two (v : Fin 8) :
    hbDetectorGraphDegree v = 2 := by
  fin_cases v <;> decide

/-- The eight-cycle is connected: every vertex is reached from every other by
iterating the cycle successor. -/
lemma hbDetectorGraph_connected (u v : Fin 8) :
    ∃ n : Nat, (hbDetectorGraphNext^[n]) u = v := by
  refine ⟨(v.val + 8 - u.val) % 8, ?_⟩
  fin_cases u <;> fin_cases v <;> decide

/-- Source contract for `QecReproduction.FloquetDynamic.hbDetectorGraphEdgeOfEvent_internal_dataX` with the stated hypotheses. -/
lemma hbDetectorGraphEdgeOfEvent_internal_dataX (e : HBEdge) :
    hbDetectorGraphEdgeOfEvent ⟨FloquetErrorKind.dataX, 1, e⟩ =
      some (hbDetectorGraphEdge (hbDetectorGraphEdgeIndex
        (⟨FloquetErrorKind.dataX, 1, e⟩ : FloquetErrorEvent))) := by
  simp [hbDetectorGraphEdgeOfEvent]

/-- Source contract for `QecReproduction.FloquetDynamic.hbDetectorGraphEdgeOfEvent_internal_dataZ` with the stated hypotheses. -/
lemma hbDetectorGraphEdgeOfEvent_internal_dataZ (e : HBEdge) :
    hbDetectorGraphEdgeOfEvent ⟨FloquetErrorKind.dataZ, 1, e⟩ =
      some (hbDetectorGraphEdge (hbDetectorGraphEdgeIndex
        (⟨FloquetErrorKind.dataZ, 1, e⟩ : FloquetErrorEvent))) := by
  simp [hbDetectorGraphEdgeOfEvent]

/-- Source contract for `QecReproduction.FloquetDynamic.hbDetectorGraphEdgeOfEvent_boundary` with the stated hypotheses. -/
lemma hbDetectorGraphEdgeOfEvent_boundary (r : Fin 3) (e : HBEdge)
    (hr : r ≠ 1) :
    hbDetectorGraphEdgeOfEvent ⟨FloquetErrorKind.dataX, r, e⟩ = none := by
  simp [hbDetectorGraphEdgeOfEvent, hr]

/-- Source contract for `QecReproduction.FloquetDynamic.hbDetectorGraphEdgeOfEvent_boundary_dataZ` with the stated hypotheses. -/
lemma hbDetectorGraphEdgeOfEvent_boundary_dataZ (r : Fin 3) (e : HBEdge)
    (hr : r ≠ 1) :
    hbDetectorGraphEdgeOfEvent ⟨FloquetErrorKind.dataZ, r, e⟩ = none := by
  simp [hbDetectorGraphEdgeOfEvent, hr]

/-- Source contract for `QecReproduction.FloquetDynamic.hbDetectorGraphEdgeOfEvent_measurement` with the stated hypotheses. -/
lemma hbDetectorGraphEdgeOfEvent_measurement (r : Fin 3) (e : HBEdge) :
    hbDetectorGraphEdgeOfEvent ⟨FloquetErrorKind.measurement, r, e⟩ = none := by
  simp [hbDetectorGraphEdgeOfEvent]

/-- Source contract for `QecReproduction.FloquetDynamic.hbDetectorGraphHalfEdgeOfEvent_boundary` with the stated hypotheses. -/
lemma hbDetectorGraphHalfEdgeOfEvent_boundary (r : Fin 3) (e : HBEdge) :
    hbDetectorGraphHalfEdgeOfEvent ⟨FloquetErrorKind.dataX, r, e⟩ =
      some (hbDetectorGraphEdgeIndex ⟨FloquetErrorKind.dataX, r, e⟩) := by
  simp [hbDetectorGraphHalfEdgeOfEvent]

/-- Every cycle edge has at least one concrete internal data event. -/
lemma hbDetectorGraph_every_edge_has_event (k : Fin 8) :
    ∃ ev : FloquetErrorEvent,
      hbDetectorGraphEdgeOfEvent ev = some (hbDetectorGraphEdge k) := by
  let e : HBEdge := ⟨k.val, by have := k.isLt; omega⟩
  refine ⟨⟨FloquetErrorKind.dataX, 1, e⟩, ?_⟩
  rw [hbDetectorGraphEdgeOfEvent_internal_dataX]
  have hidx : hbDetectorGraphEdgeIndex
      (⟨FloquetErrorKind.dataX, 1, e⟩ : FloquetErrorEvent) = k := by
    apply Fin.ext
    simp [hbDetectorGraphEdgeIndex, e]
  rw [hidx]

/-! ### Finite dynamic decoder for the eight detector slots (simplified) -/

/-- Representative edge for each face in the finite decoder table. -/
def hbFaultEdge : Fin 4 → HBEdge
  | 0 => 0
  | 1 => 2
  | 2 => 1
  | 3 => 5

/-- The eight selected single-fault events: one measurement-result flip for
each of the four faces and two temporal detector slots. -/
def hbLimitedFault (f : Fin 4) (slot : Fin 2) : FloquetErrorEvent where
  kind := FloquetErrorKind.measurement
  round := if slot = 0 then (0 : Fin 3) else (2 : Fin 3)
  edge := hbFaultEdge f

/-- The active eight face-pair detectors. -/
def hbAllDetectors : Finset FloquetSpacetimeCheck :=
  Finset.univ.image hbDetectorGraphVertex

/-- Detector pattern of a finite set of error events, using parity/XOR of the
individual incidence sets. -/
def hbDetectorPattern (faults : Finset FloquetErrorEvent) :
    Finset FloquetSpacetimeCheck :=
  hbAllDetectors.filter fun d =>
    (faults.filter fun ev => d ∈ flippedDetectors ev).card % 2 = 1

/-- Symmetric difference of a single error and a proposed correction. -/
def hbResidualFaults (corr : Finset FloquetErrorEvent)
    (ev : FloquetErrorEvent) : Finset FloquetErrorEvent :=
  ({ev} \ corr) ∪ (corr \ {ev})

/-- Finite lookup decoder for the eight selected fault patterns.  Patterns
outside the table are corrected by the empty set. -/
def hbLimitedDecoder (p : Finset FloquetSpacetimeCheck) :
    Finset FloquetErrorEvent :=
  if p = hbDetectorPattern {hbLimitedFault 0 0} then {hbLimitedFault 0 0}
  else if p = hbDetectorPattern {hbLimitedFault 0 1} then {hbLimitedFault 0 1}
  else if p = hbDetectorPattern {hbLimitedFault 1 0} then {hbLimitedFault 1 0}
  else if p = hbDetectorPattern {hbLimitedFault 1 1} then {hbLimitedFault 1 1}
  else if p = hbDetectorPattern {hbLimitedFault 2 0} then {hbLimitedFault 2 0}
  else if p = hbDetectorPattern {hbLimitedFault 2 1} then {hbLimitedFault 2 1}
  else if p = hbDetectorPattern {hbLimitedFault 3 0} then {hbLimitedFault 3 0}
  else if p = hbDetectorPattern {hbLimitedFault 3 1} then {hbLimitedFault 3 1}
  else ∅

/-- Simplified success criterion: after applying the proposed correction, the
net detector pattern is empty.  This is a detector-trivial criterion, not a
full stabilizer/backaction model. -/
def hbLimitedDecoderCorrects : Prop :=
  ∀ f : Fin 4, ∀ slot : Fin 2,
    hbDetectorPattern
      (hbResidualFaults (hbLimitedDecoder (hbDetectorPattern {hbLimitedFault f slot}))
        (hbLimitedFault f slot)) = ∅

/-- The finite lookup decoder corrects the eight selected measurement-flip
faults.  This is a `decide`-checked finite statement, not a general dynamic
Floquet decoder. -/
theorem floquet3_limitedDynamicDecoder_corrects_singleFaults :
    hbLimitedDecoderCorrects := by
  intro f slot
  fin_cases f <;> fin_cases slot <;> decide


/-- A representative internal data fault whose detector pattern is the pair of
temporal slots for one face. -/
def hbPairFault (f : Fin 4) : FloquetErrorEvent where
  kind := FloquetErrorKind.dataX
  round := 1
  edge := hbFaultEdge f

/-- Extended lookup decoder: the original eight singleton patterns plus the
four internal data-error pair patterns.  The correction is a representative
with the same detector pattern; the residual is detector-trivial. -/
def hbExtendedDecoder (p : Finset FloquetSpacetimeCheck) :
    Finset FloquetErrorEvent :=
  if hbLimitedDecoder p ≠ ∅ then hbLimitedDecoder p
  else if p = hbDetectorPattern {hbPairFault 0} then {hbPairFault 0}
  else if p = hbDetectorPattern {hbPairFault 1} then {hbPairFault 1}
  else if p = hbDetectorPattern {hbPairFault 2} then {hbPairFault 2}
  else if p = hbDetectorPattern {hbPairFault 3} then {hbPairFault 3}
  else ∅

/-- All single-fault events are detectable exactly when their kind is not
`none`; `none` has the empty detector pattern. -/
theorem floquet3_singleFault_detector_pattern_classification
    (ev : FloquetErrorEvent) :
    hbDetectorPattern {ev} = ∅ ↔ ev.kind = FloquetErrorKind.none := by
  rcases ev with ⟨kind, round, edge⟩
  cases kind <;> fin_cases round <;> fin_cases edge <;> decide

/-- The extended lookup decoder corrects every detectable single-fault event
under the detector-trivial criterion. -/
def hbExtendedDecoderCorrectsDetected : Prop :=
  ∀ ev : FloquetErrorEvent, hbDetectorPattern {ev} ≠ ∅ →
    hbDetectorPattern
      (hbResidualFaults (hbExtendedDecoder (hbDetectorPattern {ev})) ev) = ∅

/-- Finite extended decoder coverage for all detectable single-fault events in
the existing finite incidence model. -/
theorem floquet3_extendedDecoder_corrects_detectedFaults :
    hbExtendedDecoderCorrectsDetected := by
  intro ev hdet
  rcases ev with ⟨kind, round, edge⟩
  cases kind <;> fin_cases round <;> fin_cases edge <;> decide


/-! ### Finite two-fault classification for the eight measurement flips -/

/-- The eight measurement flips indexed by `0..7` (face-major, slot-minor). -/
def hbLimitedFaultOfIndex (k : Fin 8) : FloquetErrorEvent :=
  hbLimitedFault ⟨k.val / 2, by have := k.isLt; omega⟩
    ⟨k.val % 2, by have := k.isLt; omega⟩

/-- A two-fault combination as a `Finset`.  Equal indices collapse to a
singleton under the existing set semantics (so they are not a physical
two-flip cancellation in this model). -/
def hbPairFaultSet (i j : Fin 8) : Finset FloquetErrorEvent :=
  {hbLimitedFaultOfIndex i, hbLimitedFaultOfIndex j}

/-- Detector pattern of an unordered pair (with `i = j` represented by a
singleton). -/
def hbPairPattern (i j : Fin 8) : Finset FloquetSpacetimeCheck :=
  hbDetectorPattern (hbPairFaultSet i j)

/-- Symmetric difference of a correction set and a fault set. -/
def hbResidualFaultSet (corr faults : Finset FloquetErrorEvent) :
    Finset FloquetErrorEvent :=
  (faults \ corr) ∪ (corr \ faults)

/-- Whether the extended single-fault decoder leaves the pair detector-trivial. -/
def hbPairCorrected (i j : Fin 8) : Prop :=
  hbDetectorPattern
    (hbResidualFaultSet (hbExtendedDecoder (hbPairPattern i j))
      (hbPairFaultSet i j)) = ∅

instance hbPairCorrectedDecidable (i j : Fin 8) : Decidable (hbPairCorrected i j) := by
  unfold hbPairCorrected
  infer_instance

/-- The 36 unordered index pairs, including the 8 diagonal entries. -/
def hbPairIndices : Finset (Fin 8 × Fin 8) :=
  (Finset.univ : Finset (Fin 8 × Fin 8)).filter fun p => p.1.val ≤ p.2.val

def hbPairDetectedCount : Nat :=
  (hbPairIndices.filter (fun p : Fin 8 × Fin 8 => hbPairPattern p.1 p.2 ≠ ∅)).card

def hbPairCorrectedCount : Nat :=
  (hbPairIndices.filter (fun p : Fin 8 × Fin 8 => hbPairCorrected p.1 p.2)).card

/-- All 36 unordered two-flip combinations have nonempty detector pattern
under the `Finset` semantics used here. -/
theorem floquet3_measurementFlipPairs_allDetectable :
    hbPairDetectedCount = 36 := by
  unfold hbPairDetectedCount hbPairIndices
  decide

/-- The single-fault extended decoder leaves exactly 12 of the 36 pair
patterns detector-trivial: the 8 diagonal (duplicate-index) cases and the 4
same-face opposite-slot pairs.  The remaining 24 are not corrected by that
single-fault table. -/
theorem floquet3_measurementFlipPairs_correctedCount :
    hbPairCorrectedCount = 12 := by
  unfold hbPairCorrectedCount hbPairIndices
  decide

/-- Pair-level lookup decoder covering all 36 unordered measurement-flip
pair patterns.  Each branch returns a representative fault set with the
same detector pattern; the residual is only required to be detector-trivial,
not equal to the original pair. -/
def hbPairDecoder (p : Finset FloquetSpacetimeCheck) :
    Finset FloquetErrorEvent :=
  if p = hbPairPattern 0 0 then hbPairFaultSet 0 0
  else if p = hbPairPattern 0 1 then hbPairFaultSet 0 1
  else if p = hbPairPattern 0 2 then hbPairFaultSet 0 2
  else if p = hbPairPattern 0 3 then hbPairFaultSet 0 3
  else if p = hbPairPattern 0 4 then hbPairFaultSet 0 4
  else if p = hbPairPattern 0 5 then hbPairFaultSet 0 5
  else if p = hbPairPattern 0 6 then hbPairFaultSet 0 6
  else if p = hbPairPattern 0 7 then hbPairFaultSet 0 7
  else if p = hbPairPattern 1 1 then hbPairFaultSet 1 1
  else if p = hbPairPattern 1 2 then hbPairFaultSet 1 2
  else if p = hbPairPattern 1 3 then hbPairFaultSet 1 3
  else if p = hbPairPattern 1 4 then hbPairFaultSet 1 4
  else if p = hbPairPattern 1 5 then hbPairFaultSet 1 5
  else if p = hbPairPattern 1 6 then hbPairFaultSet 1 6
  else if p = hbPairPattern 1 7 then hbPairFaultSet 1 7
  else if p = hbPairPattern 2 2 then hbPairFaultSet 2 2
  else if p = hbPairPattern 2 3 then hbPairFaultSet 2 3
  else if p = hbPairPattern 2 4 then hbPairFaultSet 2 4
  else if p = hbPairPattern 2 5 then hbPairFaultSet 2 5
  else if p = hbPairPattern 2 6 then hbPairFaultSet 2 6
  else if p = hbPairPattern 2 7 then hbPairFaultSet 2 7
  else if p = hbPairPattern 3 3 then hbPairFaultSet 3 3
  else if p = hbPairPattern 3 4 then hbPairFaultSet 3 4
  else if p = hbPairPattern 3 5 then hbPairFaultSet 3 5
  else if p = hbPairPattern 3 6 then hbPairFaultSet 3 6
  else if p = hbPairPattern 3 7 then hbPairFaultSet 3 7
  else if p = hbPairPattern 4 4 then hbPairFaultSet 4 4
  else if p = hbPairPattern 4 5 then hbPairFaultSet 4 5
  else if p = hbPairPattern 4 6 then hbPairFaultSet 4 6
  else if p = hbPairPattern 4 7 then hbPairFaultSet 4 7
  else if p = hbPairPattern 5 5 then hbPairFaultSet 5 5
  else if p = hbPairPattern 5 6 then hbPairFaultSet 5 6
  else if p = hbPairPattern 5 7 then hbPairFaultSet 5 7
  else if p = hbPairPattern 6 6 then hbPairFaultSet 6 6
  else if p = hbPairPattern 6 7 then hbPairFaultSet 6 7
  else if p = hbPairPattern 7 7 then hbPairFaultSet 7 7
  else ∅

/-- Pair-level success: every one of the 36 unordered measurement-flip
pair patterns is detector-trivial after applying `hbPairDecoder`. -/
def hbPairDecoderCorrectsAll : Prop :=
  ∀ i j : Fin 8,
    hbDetectorPattern
      (hbResidualFaultSet (hbPairDecoder (hbPairPattern i j))
        (hbPairFaultSet i j)) = ∅

/-- The pair-level table corrects all 36 measurement-flip pair combinations
under the detector-trivial criterion. -/
theorem floquet3_pairDecoder_corrects_allPairs :
    hbPairDecoderCorrectsAll := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide



/-! ### Detection completeness for measurement-flip subsets -/

/-- The eight single measurement-flip detector patterns are pairwise distinct. -/
theorem floquet3_measurementFlip_patterns_injective :
    Function.Injective (fun k : Fin 8 =>
      hbDetectorPattern {hbLimitedFaultOfIndex k}) := by
  intro a b h
  fin_cases a <;> fin_cases b <;>
    first
    | rfl
    | (exfalso; revert h; decide)

set_option maxRecDepth 1000000 in
/-- Every nonempty subset of the eight measurement flips has nonempty detector
pattern.  This is the finite detection-completeness statement for the
measurement-flip sector. -/
theorem floquet3_measurementFlip_subsets_allDetectable
    (S : Finset (Fin 8)) (hS : S.Nonempty) :
    hbDetectorPattern (S.image hbLimitedFaultOfIndex) ≠ ∅ := by
  revert S
  decide


/-- Each measurement-flip detector pattern is the singleton of its graph
vertex. -/
lemma floquet3_measurementFlip_patterns_are_singletons (k : Fin 8) :
    hbDetectorPattern {hbLimitedFaultOfIndex k} = {hbDetectorGraphVertex k} := by
  fin_cases k <;> decide

/-- The eight detector-graph vertices are injective. -/
lemma hbDetectorGraphVertex_injective : Function.Injective hbDetectorGraphVertex := by
  intro a b h
  apply floquet3_measurementFlip_patterns_injective
  change hbDetectorPattern {hbLimitedFaultOfIndex a} =
    hbDetectorPattern {hbLimitedFaultOfIndex b}
  rw [floquet3_measurementFlip_patterns_are_singletons a,
    floquet3_measurementFlip_patterns_are_singletons b, h]

set_option maxRecDepth 1000000 in
/-- On the measurement-flip sector the detector pattern is the characteristic
subset of graph vertices. -/
lemma hbDetectorPattern_measurementFlipImage (S : Finset (Fin 8)) :
    hbDetectorPattern (S.image hbLimitedFaultOfIndex) =
      S.image hbDetectorGraphVertex := by
  revert S
  decide

/-- Exact decoder from a detector pattern back to flip indices. -/
def hbFlipSetDecoder (p : Finset FloquetSpacetimeCheck) : Finset (Fin 8) :=
  Finset.univ.filter fun k => hbDetectorGraphVertex k ∈ p

/-- Exact recovery criterion for a flip subset. -/
def hbFlipSetDecodeCorrect (S : Finset (Fin 8)) : Prop :=
  hbFlipSetDecoder (hbDetectorPattern (S.image hbLimitedFaultOfIndex)) = S

/-- Every subset of the eight measurement flips is exactly recoverable from
its detector pattern (including the empty subset). -/
theorem floquet3_measurementFlip_subsets_exactlyDecodable :
    ∀ S : Finset (Fin 8), hbFlipSetDecodeCorrect S := by
  intro S
  unfold hbFlipSetDecodeCorrect
  rw [hbDetectorPattern_measurementFlipImage]
  ext k
  rw [hbFlipSetDecoder, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  constructor
  · intro hk
    rcases Finset.mem_image.mp hk with ⟨j, hj, hjk⟩
    have hkj : j = k := hbDetectorGraphVertex_injective hjk
    simpa [hkj] using hj
  · intro hk
    exact Finset.mem_image.mpr ⟨k, hk, rfl⟩


/-! ### Mixed data/measurement detection ambiguity -/

/-- A concrete boundary data error paired with the measurement flip on the
same face and temporal slot: their singleton patterns cancel. -/
def hbMixedDataWitness : FloquetErrorEvent where
  kind := FloquetErrorKind.dataX
  round := 0
  edge := hbFaultEdge 0

def hbMixedMeasWitness : FloquetErrorEvent :=
  hbLimitedFault 0 0

/-- Source contract for `QecReproduction.FloquetDynamic.floquet3_mixedPair_undetectable_witness` with the stated hypotheses. -/
theorem floquet3_mixedPair_undetectable_witness :
    hbDetectorPattern {hbMixedDataWitness, hbMixedMeasWitness} = ∅ := by
  decide

/-- Two data kinds used in the finite mixed-pair scan. -/
def hbMixedDataKind (k : Fin 2) : FloquetErrorKind :=
  if k = 0 then FloquetErrorKind.dataX else FloquetErrorKind.dataZ

/-- A data error indexed by kind, round and edge. -/
def hbMixedDataEvent (k : Fin 2) (r : Fin 3) (e : HBEdge) : FloquetErrorEvent where
  kind := hbMixedDataKind k
  round := r
  edge := e

/-- Whether a data event and a measurement flip have cancelling patterns. -/
def hbMixedPairUndetectable (k : Fin 2) (r : Fin 3) (e : HBEdge) (m : Fin 8) : Bool :=
  decide (hbDetectorPattern
    {hbMixedDataEvent k r e, hbLimitedFaultOfIndex m} = ∅)

/-- All 2 × 3 × 12 × 8 = 576 mixed data/measurement pairs. -/
def hbMixedPairIndices : Finset (Fin 2 × Fin 3 × HBEdge × Fin 8) :=
  Finset.univ

/-- The number of mixed pairs whose detector patterns cancel. -/
def hbMixedPairUndetectableCount : Nat :=
  (hbMixedPairIndices.filter fun p =>
    hbMixedPairUndetectable p.1 p.2.1 p.2.2.1 p.2.2.2 = true).card

set_option maxRecDepth 1000000 in
/-- Exactly 48 of the 576 data/measurement pairs are undetectable: the two
boundary rounds (0 and 2), both data kinds, all 12 edges, and the unique
measurement flip with the same face and temporal slot. -/
theorem floquet3_mixedPair_undetectable_count :
    hbMixedPairUndetectableCount = 48 := by
  unfold hbMixedPairUndetectableCount hbMixedPairIndices
  decide

/-- Fault set of a data/measurement mixed pair. -/
def hbMixedPairFaultSet (k : Fin 2) (r : Fin 3) (e : HBEdge) (m : Fin 8) :
    Finset FloquetErrorEvent :=
  {hbMixedDataEvent k r e, hbLimitedFaultOfIndex m}

/-- Detector pattern of a data/measurement mixed pair. -/
def hbMixedPairPattern (k : Fin 2) (r : Fin 3) (e : HBEdge) (m : Fin 8) :
    Finset FloquetSpacetimeCheck :=
  hbDetectorPattern (hbMixedPairFaultSet k r e m)

/-- Corrections for internal data errors with a measurement flip on a
different face: the pattern has three distinct detector vertices. -/
def hbMixedTripleDecoder (p : Finset FloquetSpacetimeCheck) :
    Finset FloquetErrorEvent :=
  if p = hbMixedPairPattern 0 1 (hbFaultEdge 0) 2 then hbMixedPairFaultSet 0 1 (hbFaultEdge 0) 2
  else if p = hbMixedPairPattern 0 1 (hbFaultEdge 0) 3 then hbMixedPairFaultSet 0 1 (hbFaultEdge 0) 3
  else if p = hbMixedPairPattern 0 1 (hbFaultEdge 0) 4 then hbMixedPairFaultSet 0 1 (hbFaultEdge 0) 4
  else if p = hbMixedPairPattern 0 1 (hbFaultEdge 0) 5 then hbMixedPairFaultSet 0 1 (hbFaultEdge 0) 5
  else if p = hbMixedPairPattern 0 1 (hbFaultEdge 0) 6 then hbMixedPairFaultSet 0 1 (hbFaultEdge 0) 6
  else if p = hbMixedPairPattern 0 1 (hbFaultEdge 0) 7 then hbMixedPairFaultSet 0 1 (hbFaultEdge 0) 7
  else if p = hbMixedPairPattern 0 1 (hbFaultEdge 1) 0 then hbMixedPairFaultSet 0 1 (hbFaultEdge 1) 0
  else if p = hbMixedPairPattern 0 1 (hbFaultEdge 1) 1 then hbMixedPairFaultSet 0 1 (hbFaultEdge 1) 1
  else if p = hbMixedPairPattern 0 1 (hbFaultEdge 1) 4 then hbMixedPairFaultSet 0 1 (hbFaultEdge 1) 4
  else if p = hbMixedPairPattern 0 1 (hbFaultEdge 1) 5 then hbMixedPairFaultSet 0 1 (hbFaultEdge 1) 5
  else if p = hbMixedPairPattern 0 1 (hbFaultEdge 1) 6 then hbMixedPairFaultSet 0 1 (hbFaultEdge 1) 6
  else if p = hbMixedPairPattern 0 1 (hbFaultEdge 1) 7 then hbMixedPairFaultSet 0 1 (hbFaultEdge 1) 7
  else if p = hbMixedPairPattern 0 1 (hbFaultEdge 2) 0 then hbMixedPairFaultSet 0 1 (hbFaultEdge 2) 0
  else if p = hbMixedPairPattern 0 1 (hbFaultEdge 2) 1 then hbMixedPairFaultSet 0 1 (hbFaultEdge 2) 1
  else if p = hbMixedPairPattern 0 1 (hbFaultEdge 2) 2 then hbMixedPairFaultSet 0 1 (hbFaultEdge 2) 2
  else if p = hbMixedPairPattern 0 1 (hbFaultEdge 2) 3 then hbMixedPairFaultSet 0 1 (hbFaultEdge 2) 3
  else if p = hbMixedPairPattern 0 1 (hbFaultEdge 2) 6 then hbMixedPairFaultSet 0 1 (hbFaultEdge 2) 6
  else if p = hbMixedPairPattern 0 1 (hbFaultEdge 2) 7 then hbMixedPairFaultSet 0 1 (hbFaultEdge 2) 7
  else if p = hbMixedPairPattern 0 1 (hbFaultEdge 3) 0 then hbMixedPairFaultSet 0 1 (hbFaultEdge 3) 0
  else if p = hbMixedPairPattern 0 1 (hbFaultEdge 3) 1 then hbMixedPairFaultSet 0 1 (hbFaultEdge 3) 1
  else if p = hbMixedPairPattern 0 1 (hbFaultEdge 3) 2 then hbMixedPairFaultSet 0 1 (hbFaultEdge 3) 2
  else if p = hbMixedPairPattern 0 1 (hbFaultEdge 3) 3 then hbMixedPairFaultSet 0 1 (hbFaultEdge 3) 3
  else if p = hbMixedPairPattern 0 1 (hbFaultEdge 3) 4 then hbMixedPairFaultSet 0 1 (hbFaultEdge 3) 4
  else if p = hbMixedPairPattern 0 1 (hbFaultEdge 3) 5 then hbMixedPairFaultSet 0 1 (hbFaultEdge 3) 5
  else ∅

/-- Mixed-pair decoder: the pair-level table covers all boundary/singleton
patterns; the triple table covers internal data + different-face measurement
patterns. -/
def hbMixedPairDecoder (p : Finset FloquetSpacetimeCheck) :
    Finset FloquetErrorEvent :=
  if hbPairDecoder p ≠ ∅ then hbPairDecoder p else hbMixedTripleDecoder p

/-- Success for a mixed pair requires a nonempty pattern and an empty
post-correction detector pattern. -/
def hbMixedPairCorrectedBool (k : Fin 2) (r : Fin 3) (e : HBEdge) (m : Fin 8) : Bool :=
  decide (hbMixedPairPattern k r e m ≠ ∅) &&
    decide (hbDetectorPattern
      (hbResidualFaultSet (hbMixedPairDecoder (hbMixedPairPattern k r e m))
        (hbMixedPairFaultSet k r e m)) = ∅)

/-- The 48 undetectable pairs are not counted as corrected, even though the
empty correction leaves an empty pattern; the detector cannot distinguish
them from the zero fault. -/
def hbMixedPairCorrectedCount : Nat :=
  (hbMixedPairIndices.filter (fun p : Fin 2 × Fin 3 × HBEdge × Fin 8 =>
    hbMixedPairCorrectedBool p.1 p.2.1 p.2.2.1 p.2.2.2 = true)).card

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- All 528 detectable mixed pairs are corrected by the mixed-pair table;
the remaining 48 are undetectable and are not counted. -/
theorem floquet3_mixedPairDecoder_corrects_detectable :
    hbMixedPairCorrectedCount = 528 := by
  unfold hbMixedPairCorrectedCount hbMixedPairIndices
  decide


end FloquetDynamic

end QecReproduction
