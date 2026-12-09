module

public import Qatlib.Concepts.CodingDecoding.CssRecovery.CodingDecoding

/-!
# Parameterized heavy-hexagon carrier ledger

This file is the low-cost part of the general-odd-`d` incidence attempt.  It
defines the data/syndrome-ancilla/flag carrier index types and the published
carrier, gauge, stabilizer, gauge-pair and total counts.  It deliberately does
**not** construct the general-d gauge/stabilizer support maps, nor prove their
commutation or rank; the explicit d=5 file is the finite support witness.  A
future general-d generator still needs a constructive layout plus induction
over odd `d`.
-/

@[expose] public section

namespace QecReproduction

/-- Row-major data positions for a `d × d` heavy-hexagon patch. -/
abbrev HeavyHexDataIndex (d : Nat) := Fin d × Fin d

/-- Z-syndrome carriers in the generic `(d+1)(d-1)/2` ledger. -/
abbrev HeavyHexSyndromeIndex (d : Nat) := Fin ((d + 1) * (d - 1) / 2)

/-- X-flag carriers in the generic `d(d-1)` ledger. -/
abbrev HeavyHexFlagIndex (d : Nat) := Fin (d * (d - 1))

/-- Number of Z gauge generators in the general odd-d construction. -/
def heavyHexZGaugeCount (d : Nat) : Nat := (d + 1) * (d - 1) / 2

/-- Number of X gauge generators (one flag per X gauge) in the construction. -/
def heavyHexXGaugeCount (d : Nat) : Nat := d * (d - 1)

/-- Total gauge-generator count `(d-1)(3d+1)/2`. -/
def heavyHexGaugeCount (d : Nat) : Nat := (d - 1) * (3 * d + 1) / 2

/-- Stabilizer-generator count `(d-1)(d+3)/2`. -/
def heavyHexStabilizerCount (d : Nat) : Nat := (d - 1) * (d + 3) / 2

/-- Gauge-pair units `(d-1)^2/2` used in the `n - s - pairs = 1` bookkeeping. -/
def heavyHexGaugePairs (d : Nat) : Nat := (d - 1) * (d - 1) / 2

/-- The carrier-count ledger recorded by the Python structure model. -/
structure HeavyHexGeneralLedger where
  d : Nat
  data : Nat
  syndromeAncillas : Nat
  flags : Nat
  gaugeCount : Nat
  stabilizerCount : Nat
  gaugePairs : Nat
  total : Nat

def heavyHexGeneralLedger (d : Nat) : HeavyHexGeneralLedger where
  d := d
  data := d * d
  syndromeAncillas := heavyHexZGaugeCount d
  flags := heavyHexXGaugeCount d
  gaugeCount := heavyHexGaugeCount d
  stabilizerCount := heavyHexStabilizerCount d
  gaugePairs := heavyHexGaugePairs d
  total := (5 * d * d - 2 * d - 1) / 2

/-- Source contract for `QecReproduction.heavyHex_data_card` with the stated hypotheses. -/
theorem heavyHex_data_card (d : Nat) :
    Fintype.card (HeavyHexDataIndex d) = d * d := by
  simp [HeavyHexDataIndex]

/-- Source contract for `QecReproduction.heavyHex_syndrome_card` with the stated hypotheses. -/
theorem heavyHex_syndrome_card (d : Nat) :
    Fintype.card (HeavyHexSyndromeIndex d) = (d + 1) * (d - 1) / 2 := by
  simp [HeavyHexSyndromeIndex]

/-- Source contract for `QecReproduction.heavyHex_flag_card` with the stated hypotheses. -/
theorem heavyHex_flag_card (d : Nat) :
    Fintype.card (HeavyHexFlagIndex d) = d * (d - 1) := by
  simp [HeavyHexFlagIndex]

/-- Source contract for `QecReproduction.heavyHex_ledger_fields` with the stated hypotheses. -/
theorem heavyHex_ledger_fields (d : Nat) :
    (heavyHexGeneralLedger d).d = d ∧
      (heavyHexGeneralLedger d).data = d * d ∧
      (heavyHexGeneralLedger d).syndromeAncillas = heavyHexZGaugeCount d ∧
      (heavyHexGeneralLedger d).flags = heavyHexXGaugeCount d ∧
      (heavyHexGeneralLedger d).gaugeCount = heavyHexGaugeCount d ∧
      (heavyHexGeneralLedger d).stabilizerCount =
        heavyHexStabilizerCount d ∧
      (heavyHexGeneralLedger d).gaugePairs = heavyHexGaugePairs d ∧
      (heavyHexGeneralLedger d).total = (5 * d * d - 2 * d - 1) / 2 := by
  simp [heavyHexGeneralLedger]

/-- The general formulas agree with the explicit d=5 ledger. -/
theorem heavyHex_general_d5 :
    (heavyHexGeneralLedger 5).data = 25 ∧
      (heavyHexGeneralLedger 5).syndromeAncillas = 12 ∧
      (heavyHexGeneralLedger 5).flags = 20 ∧
      (heavyHexGeneralLedger 5).gaugeCount = 32 ∧
      (heavyHexGeneralLedger 5).stabilizerCount = 16 ∧
      (heavyHexGeneralLedger 5).gaugePairs = 8 ∧
      (heavyHexGeneralLedger 5).total = 57 := by
  norm_num [heavyHexGeneralLedger, heavyHexZGaugeCount, heavyHexXGaugeCount,
    heavyHexGaugeCount, heavyHexStabilizerCount, heavyHexGaugePairs]

end QecReproduction
