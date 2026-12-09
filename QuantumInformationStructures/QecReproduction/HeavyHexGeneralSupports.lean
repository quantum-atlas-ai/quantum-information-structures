module

public import Qatlib.Concepts.CodingDecoding.CssRecovery.CodingDecoding

/-!
# General-odd-`d` heavy-hexagon support maps (bounded slice)

This file extends `HeavyHexGeneral.lean` with the **support maps** of the
general odd-`d` heavy-hexagon structure, not just its carrier counts.  The
supports below follow the row-major convention of `heavy-hex-subsystem-d3.md`:
data positions are `Fin d × Fin d`, Z surface gauges / X surface stabilizers
are four-body plaquettes, Z boundary gauges are two-body boundary pairs, X
gauges are vertical two-body pairs, and the Z stabilizer strips are two columns
of length `d`.

The file proves the elementary support cardinalities, X-gauge full rank for
general odd `d` (`rank = d(d-1)`), and Z-stabilizer strip full rank
(`rank = d-1`).  The Z-gauge (surface/boundary) rank induction, the complete
indexed family, a decoder, and a distance theorem remain residual.
-/

@[expose] public section

namespace QecReproduction

/-- Row-major data positions for a `d × d` heavy-hexagon patch. -/
abbrev HeavyHexGeneralData (d : Nat) := Fin d × Fin d

/-- Successor of a bounded index, with its side proof supplied by the caller. -/
def hhNext {d : Nat} (i : Fin d) (hi : i.val + 1 < d) : Fin d :=
  ⟨i.val + 1, hi⟩

/-- The four-body surface plaquette with northwest corner `(i,j)`. -/
def hhSurfaceSupport (d : Nat) (i j : Fin d)
    (hi : i.val + 1 < d) (hj : j.val + 1 < d) :
    Finset (HeavyHexGeneralData d) :=
  { (i, j), (i, hhNext j hj), (hhNext i hi, j), (hhNext i hi, hhNext j hj) }

/-- A vertical two-body X gauge with top endpoint `(i,j)`. -/
def hhXGaugeSupport (d : Nat) (i j : Fin d) (hi : i.val + 1 < d) :
    Finset (HeavyHexGeneralData d) :=
  { (i, j), (hhNext i hi, j) }

/-- A Z stabilizer strip between columns `j` and `j+1`. -/
def hhZStripSupport (d : Nat) (j : Fin d) (hj : j.val + 1 < d) :
    Finset (HeavyHexGeneralData d) :=
  (Finset.univ.image fun i : Fin d => (i, j)) ∪
    (Finset.univ.image fun i : Fin d => (i, hhNext j hj))

/-- Top boundary Z gauge pair at columns `2m, 2m+1`. -/
def hhZBoundaryTopSupport (d : Nat) (m : Nat)
    (h0 : 2 * m < d) (h1 : 2 * m + 1 < d) :
    Finset (HeavyHexGeneralData d) :=
  { ((⟨0, by omega⟩ : Fin d), ⟨2 * m, h0⟩),
    ((⟨0, by omega⟩ : Fin d), ⟨2 * m + 1, h1⟩) }

/-- Bottom boundary Z gauge pair at columns `2m+1, 2m+2`. -/
def hhZBoundaryBottomSupport (d : Nat) (m : Nat)
    (h1 : 2 * m + 1 < d) (h2 : 2 * m + 2 < d) :
    Finset (HeavyHexGeneralData d) :=
  { ((⟨d - 1, by omega⟩ : Fin d), ⟨2 * m + 1, h1⟩),
    ((⟨d - 1, by omega⟩ : Fin d), ⟨2 * m + 2, h2⟩) }

/-- Right boundary X stabilizer pair at rows `2m, 2m+1`. -/
def hhXBoundaryRightSupport (d : Nat) (m : Nat)
    (h0 : 2 * m < d) (h1 : 2 * m + 1 < d) :
    Finset (HeavyHexGeneralData d) :=
  { (⟨2 * m, h0⟩, (⟨d - 1, by omega⟩ : Fin d)),
    (⟨2 * m + 1, h1⟩, (⟨d - 1, by omega⟩ : Fin d)) }

/-- Left boundary X stabilizer pair at rows `2m+1, 2m+2`. -/
def hhXBoundaryLeftSupport (d : Nat) (m : Nat)
    (h1 : 2 * m + 1 < d) (h2 : 2 * m + 2 < d) :
    Finset (HeavyHexGeneralData d) :=
  { ((⟨0, by omega⟩ : Fin d), ⟨2 * m + 1, h1⟩),
    ((⟨0, by omega⟩ : Fin d), ⟨2 * m + 2, h2⟩) }

/-- Source contract for `QecReproduction.hhSurfaceSupport_card` with the stated hypotheses. -/
lemma hhSurfaceSupport_card (d : Nat) (i j : Fin d)
    (hi : i.val + 1 < d) (hj : j.val + 1 < d) :
    (hhSurfaceSupport d i j hi hj).card = 4 := by
  have hab : (i, j) ≠ (i, hhNext j hj) := by
    intro h
    have h2 := congrArg Prod.snd h
    have := congrArg Fin.val h2
    simp [hhNext] at this
  have hac : (i, j) ≠ (hhNext i hi, j) := by
    intro h
    have h1 := congrArg Prod.fst h
    have := congrArg Fin.val h1
    simp [hhNext] at this
  have had : (i, j) ≠ (hhNext i hi, hhNext j hj) := by
    intro h
    have h1 := congrArg Prod.fst h
    have := congrArg Fin.val h1
    simp [hhNext] at this
  have hbc : (i, hhNext j hj) ≠ (hhNext i hi, j) := by
    intro h
    have h1 := congrArg Prod.fst h
    have := congrArg Fin.val h1
    simp [hhNext] at this
  have hbd : (i, hhNext j hj) ≠ (hhNext i hi, hhNext j hj) := by
    intro h
    have h1 := congrArg Prod.fst h
    have := congrArg Fin.val h1
    simp [hhNext] at this
  have hcd : (hhNext i hi, j) ≠ (hhNext i hi, hhNext j hj) := by
    intro h
    have h2 := congrArg Prod.snd h
    have := congrArg Fin.val h2
    simp [hhNext] at this
  simp [hhSurfaceSupport, hab, hac, had, hbc, hbd, hcd]

/-- Source contract for `QecReproduction.hhXGaugeSupport_card` with the stated hypotheses. -/
lemma hhXGaugeSupport_card (d : Nat) (i j : Fin d) (hi : i.val + 1 < d) :
    (hhXGaugeSupport d i j hi).card = 2 := by
  have hne : (i, j) ≠ (hhNext i hi, j) := by
    intro h
    have h1 := congrArg Prod.fst h
    have := congrArg Fin.val h1
    simp [hhNext] at this
  simp [hhXGaugeSupport, hne]

/-- Source contract for `QecReproduction.hhZStripSupport_card` with the stated hypotheses. -/
lemma hhZStripSupport_card (d : Nat) (j : Fin d) (hj : j.val + 1 < d) :
    (hhZStripSupport d j hj).card = 2 * d := by
  have hleft : (Finset.univ.image fun i : Fin d => (i, j)).card = d := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b h
      exact (Prod.mk.inj h).1
  have hright : (Finset.univ.image fun i : Fin d => (i, hhNext j hj)).card = d := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b h
      exact (Prod.mk.inj h).1
  have hdisj :
      Disjoint (Finset.univ.image fun i : Fin d => (i, j))
        (Finset.univ.image fun i : Fin d => (i, hhNext j hj)) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hp hq
    rcases hp with ⟨i, rfl⟩
    rcases hq with ⟨k, hk⟩
    have hsecond := congrArg Prod.snd hk
    have := congrArg Fin.val hsecond
    simp [hhNext] at this
  rw [hhZStripSupport, Finset.card_union_of_disjoint hdisj, hleft, hright]
  omega

/-- Source contract for `QecReproduction.hhZBoundaryTopSupport_card` with the stated hypotheses. -/
lemma hhZBoundaryTopSupport_card (d : Nat) (m : Nat)
    (h0 : 2 * m < d) (h1 : 2 * m + 1 < d) :
    (hhZBoundaryTopSupport d m h0 h1).card = 2 := by
  simp [hhZBoundaryTopSupport]

/-- Source contract for `QecReproduction.hhZBoundaryBottomSupport_card` with the stated hypotheses. -/
lemma hhZBoundaryBottomSupport_card (d : Nat) (m : Nat)
    (h1 : 2 * m + 1 < d) (h2 : 2 * m + 2 < d) :
    (hhZBoundaryBottomSupport d m h1 h2).card = 2 := by
  simp [hhZBoundaryBottomSupport]

/-- Source contract for `QecReproduction.hhXBoundaryRightSupport_card` with the stated hypotheses. -/
lemma hhXBoundaryRightSupport_card (d : Nat) (m : Nat)
    (h0 : 2 * m < d) (h1 : 2 * m + 1 < d) :
    (hhXBoundaryRightSupport d m h0 h1).card = 2 := by
  simp [hhXBoundaryRightSupport]

/-- Source contract for `QecReproduction.hhXBoundaryLeftSupport_card` with the stated hypotheses. -/
lemma hhXBoundaryLeftSupport_card (d : Nat) (m : Nat)
    (h1 : 2 * m + 1 < d) (h2 : 2 * m + 2 < d) :
    (hhXBoundaryLeftSupport d m h1 h2).card = 2 := by
  simp [hhXBoundaryLeftSupport]


/-- Source contract for `QecReproduction.hhXGaugeSupport_disjoint_of_separated` with the stated hypotheses. -/
lemma hhXGaugeSupport_disjoint_of_separated (d : Nat) (i j i' j' : Fin d)
    (hi : i.val + 1 < d) (hi' : i'.val + 1 < d)
    (hsep : i.val + 1 < i'.val ∨ i'.val + 1 < i.val) :
    Disjoint (hhXGaugeSupport d i j hi) (hhXGaugeSupport d i' j' hi') := by
  rw [Finset.disjoint_left]
  intro p hp hq
  simp only [hhXGaugeSupport, Finset.mem_insert, Finset.mem_singleton] at hp hq
  rcases hp with hp | hp
  · rw [hp] at hq
    rcases hq with hq | hq
    · have h1 := congrArg (fun e : HeavyHexGeneralData d => e.1.val) hq
      simp at h1
      omega
    · have h1 := congrArg (fun e : HeavyHexGeneralData d => e.1.val) hq
      simp [hhNext] at h1
      omega
  · rw [hp] at hq
    rcases hq with hq | hq
    · have h1 := congrArg (fun e : HeavyHexGeneralData d => e.1.val) hq
      simp [hhNext] at h1
      omega
    · have h1 := congrArg (fun e : HeavyHexGeneralData d => e.1.val) hq
      simp [hhNext] at h1
      omega


/-- A chosen top endpoint for a vertical X-gauge row. -/
def hhXGaugePivot (d : Nat) (i j : Fin d) : HeavyHexGeneralData d := (i, j)

/-- Source contract for `QecReproduction.hhXGaugePivot_mem` with the stated hypotheses. -/
lemma hhXGaugePivot_mem (d : Nat) (i j : Fin d) (hi : i.val + 1 < d) :
    hhXGaugePivot d i j ∈ hhXGaugeSupport d i j hi := by
  simp [hhXGaugePivot, hhXGaugeSupport]

/-- Source contract for `QecReproduction.hhXGaugePivot_injective` with the stated hypotheses. -/
lemma hhXGaugePivot_injective (d : Nat) (i j i' j' : Fin d)
    (h : hhXGaugePivot d i j = hhXGaugePivot d i' j') : i = i' ∧ j = j' := by
  constructor
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

/-! ## General odd-`d` X-gauge rank via column blocks -/

variable {R : Type*} [Field R]

def pathRow (d : Nat) (i : Fin (d - 1)) : Fin d → R :=
  fun v => if v.val = i.val ∨ v.val = i.val + 1 then 1 else 0

/-- Source contract for `QecReproduction.pathRow_linearIndependent` with the stated hypotheses. -/
lemma pathRow_linearIndependent (d : Nat) :
    LinearIndependent R (pathRow (R := R) d) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hC (v : Fin d) : ∑ i : Fin (d - 1), c i * pathRow d i v = 0 := by
    have h := congr_fun hc v
    simpa [pathRow, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h
  have hP : ∀ n (hn : n < d - 1), c ⟨n, hn⟩ = 0 := by
    intro n hn
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn0 : n = 0
      · subst n
        let i0 : Fin (d - 1) := ⟨0, hn⟩
        have hv := hC (⟨0, by omega⟩ : Fin d)
        rw [← Finset.sum_subset (s₁ := ({i0} : Finset (Fin (d - 1)))) (s₂ := Finset.univ) (by simp) ?_] at hv
        · simpa [pathRow, i0] using hv
        · intro k _ hk
          have hk0 : k ≠ i0 := by simpa using hk
          simp [pathRow]
          intro h
          exfalso
          apply hk0
          apply Fin.ext
          simpa [i0] using h.symm
      · let prev : Fin (d - 1) := ⟨n - 1, by omega⟩
        let cur : Fin (d - 1) := ⟨n, hn⟩
        have hprev : c prev = 0 := ih (n - 1) (by omega) (by omega)
        have hv := hC (⟨n, by omega⟩ : Fin d)
        rw [← Finset.sum_subset (s₁ := ({prev, cur} : Finset (Fin (d - 1)))) (s₂ := Finset.univ) (by simp) ?_] at hv
        · have hne : prev ≠ cur := by
            intro h
            have := congrArg Fin.val h
            simp [prev, cur] at this
            omega
          simp [pathRow, prev, cur, hprev, hne] at hv
          exact hv
        · intro k _ hk
          have hk' : k ≠ prev ∧ k ≠ cur := by
            simpa [Finset.mem_insert, Finset.mem_singleton] using hk
          simp [pathRow]
          intro h
          rcases h with h | h
          · exfalso
            apply hk'.2
            apply Fin.ext
            simpa [cur] using h.symm
          · exfalso
            apply hk'.1
            apply Fin.ext
            simp [prev]
            omega
  intro i
  exact hP i.val i.isLt


def hhXGaugeTop (d : Nat) (i : Fin (d - 1)) : Fin d := ⟨i.val, by omega⟩
def hhXGaugeBottom (d : Nat) (i : Fin (d - 1)) : Fin d := ⟨i.val + 1, by omega⟩

def hhXGaugeRow (d : Nat) (i : Fin (d - 1)) (j : Fin d) :
    HeavyHexGeneralData d → R :=
  fun p => if p = (hhXGaugeTop d i, j) ∨ p = (hhXGaugeBottom d i, j) then 1 else 0

/-- Source contract for `QecReproduction.hhXGaugeRow_apply` with the stated hypotheses. -/
lemma hhXGaugeRow_apply (d : Nat) (i : Fin (d - 1)) (j v : Fin d) (j' : Fin d) :
    hhXGaugeRow (R := R) d i j (v, j') =
      if j' = j then pathRow d i v else 0 := by
  by_cases h : j' = j
  · subst j'
    simp [hhXGaugeRow, pathRow, hhXGaugeTop, hhXGaugeBottom, Fin.ext_iff]
  · simp [hhXGaugeRow, h]

/-- Source contract for `QecReproduction.hhXGaugeRows_linearIndependent` with the stated hypotheses. -/
lemma hhXGaugeRows_linearIndependent (d : Nat) :
    LinearIndependent R (fun r : Fin (d - 1) × Fin d => hhXGaugeRow (R := R) d r.1 r.2) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hcol (j : Fin d) (v : Fin d) :
      ∑ i : Fin (d - 1), c (i, j) * pathRow d i v = 0 := by
    have h := congr_fun hc (v, j)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    rw [← Finset.univ_product_univ, Finset.sum_product] at h
    rw [Finset.sum_congr rfl (fun i _ => Finset.sum_eq_single j ?_ ?_)] at h
    · simpa [hhXGaugeRow_apply] using h
    · intro j' _ hj'
      by_cases h : j' = j
      · exact (hj' h).elim
      · simp [hhXGaugeRow_apply, Ne.symm h]
    · intro hj
      simp at hj
  intro r
  rcases r with ⟨i,j⟩
  have hp := (Fintype.linearIndependent_iff.mp (pathRow_linearIndependent (R := R) d))
    (fun i => c (i,j)) (by
      funext v
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hcol j v)
  exact hp i

def hhXGaugeMatrix (d : Nat) : Matrix (Fin (d - 1) × Fin d) (HeavyHexGeneralData d) R :=
  fun r p => hhXGaugeRow d r.1 r.2 p

/-- Source contract for `QecReproduction.hhXGaugeMatrix_rank` with the stated hypotheses. -/
theorem hhXGaugeMatrix_rank (d : Nat) :
    (hhXGaugeMatrix (R := R) d).rank = d * (d - 1) := by
  have hli : LinearIndependent R (fun r : Fin (d - 1) × Fin d =>
      hhXGaugeMatrix (R := R) d r) := by
    have heq : (fun r : Fin (d - 1) × Fin d => hhXGaugeMatrix (R := R) d r) =
        (fun r : Fin (d - 1) × Fin d => hhXGaugeRow (R := R) d r.1 r.2) := by
      funext r p
      rfl
    rw [heq]
    exact hhXGaugeRows_linearIndependent (R := R) d
  have hli' : LinearIndependent R (hhXGaugeMatrix (R := R) d).row := by
    simpa [Matrix.row] using hli
  rw [Matrix.rank_eq_finrank_span_row]
  rw [finrank_span_eq_card hli']
  simp [Fintype.card_prod, Nat.mul_comm]

/-- Source contract for `QecReproduction.hhXGaugeMatrix_rank_zmod2` with the stated hypotheses. -/
theorem hhXGaugeMatrix_rank_zmod2 (d : Nat) :
    (hhXGaugeMatrix (R := ZMod 2) d).rank = d * (d - 1) :=
  hhXGaugeMatrix_rank (R := ZMod 2) d

/-! ## General odd-`d` Z-stabilizer strip rank

The Z stabilizer generators are the `d - 1` vertical strips.  Each strip is
the sum of two adjacent columns, independent of the row.  Evaluating a linear
combination on the first data row reduces the claim to the path-incidence
independence already proved for `pathRow` above. -/

/-- The row vector of the Z stabilizer strip between columns `j` and `j+1`. -/
def hhZStripRow (d : Nat) (j : Fin (d - 1)) :
    HeavyHexGeneralData d → R :=
  fun p => pathRow (R := R) d j p.2

/-- Matrix of the `d - 1` Z stabilizer strips, with row-major data columns. -/
def hhZStabilizerMatrix (d : Nat) :
    Matrix (Fin (d - 1)) (HeavyHexGeneralData d) R :=
  fun j p => hhZStripRow (R := R) d j p

/-- Source contract for `QecReproduction.hhZStripRows_linearIndependent` with the stated hypotheses. -/
lemma hhZStripRows_linearIndependent (d : Nat) (hd : 0 < d) :
    LinearIndependent R (fun j : Fin (d - 1) => hhZStripRow (R := R) d j) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hcol (v : Fin d) :
      ∑ j : Fin (d - 1), c j * pathRow (R := R) d j v = 0 := by
    have h := congr_fun hc (((⟨0, hd⟩ : Fin d), v) : HeavyHexGeneralData d)
    simpa [hhZStripRow, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h
  have hcol' : (∑ j : Fin (d - 1), c j • pathRow (R := R) d j) = 0 := by
    funext v
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hcol v
  exact (Fintype.linearIndependent_iff.mp
    (pathRow_linearIndependent (R := R) d)) c hcol'

/-- Source contract for `QecReproduction.hhZStabilizerMatrix_rank` with the stated hypotheses. -/
theorem hhZStabilizerMatrix_rank (d : Nat) (hd : 0 < d) :
    (hhZStabilizerMatrix (R := R) d).rank = d - 1 := by
  have hli : LinearIndependent R (fun j : Fin (d - 1) =>
      hhZStabilizerMatrix (R := R) d j) := by
    have heq : (fun j : Fin (d - 1) => hhZStabilizerMatrix (R := R) d j) =
        (fun j : Fin (d - 1) => hhZStripRow (R := R) d j) := by
      funext j p
      rfl
    rw [heq]
    exact hhZStripRows_linearIndependent (R := R) d hd
  have hli' : LinearIndependent R (hhZStabilizerMatrix (R := R) d).row := by
    simpa [Matrix.row] using hli
  rw [Matrix.rank_eq_finrank_span_row]
  rw [finrank_span_eq_card hli']
  simp

/-- Source contract for `QecReproduction.hhZStabilizerMatrix_rank_zmod2` with the stated hypotheses. -/
theorem hhZStabilizerMatrix_rank_zmod2 (d : Nat) (hd : 0 < d) :
    (hhZStabilizerMatrix (R := ZMod 2) d).rank = d - 1 :=
  hhZStabilizerMatrix_rank (R := ZMod 2) d hd

end QecReproduction
