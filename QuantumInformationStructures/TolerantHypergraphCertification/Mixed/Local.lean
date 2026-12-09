module

public import Mathlib.Data.Rat.Defs
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

@[expose] public section

set_option autoImplicit false

namespace HypergraphS147

abbrev Word := Fin 8
abbrev Gaussian := ℤ × ℤ
abbrev RationalComplex := ℚ × ℚ

def gm (a b : Gaussian) : Gaussian :=
  (a.1 * b.1 - a.2 * b.2, a.2 * b.1 + a.1 * b.2)

def gc (a : Gaussian) : Gaussian := (a.1, -a.2)

def ga (a b : Gaussian) : Gaussian := (a.1 + b.1, a.2 + b.2)

def qa (a b : RationalComplex) : RationalComplex := (a.1 + b.1, a.2 + b.2)

def qs (a : ℚ) (b : RationalComplex) : RationalComplex := (a * b.1, a * b.2)

def words : List Word := List.ofFn id

def bit (x : Word) (i : Fin 3) : Bool := x.val.testBit i.val

def sign (b : Bool) : ℤ := if b then -1 else 1

def paritySign (x : Word) : ℤ := sign (bit x 0) * sign (bit x 1) * sign (bit x 2)

/-- The unnormalized computational amplitude of the CCZ state with syndrome s. -/
def ccz (s x : Word) : ℤ :=
  (if x.val = 7 then -1 else 1) *
    sign (bit s 0 && bit x 0) * sign (bit s 1 && bit x 1) * sign (bit s 2 && bit x 2)

inductive Axis
  | x | y | z
  deriving DecidableEq

abbrev Axes := Axis × Axis × Axis

def pauliBra (a : Axis) (minus x : Bool) : Gaussian :=
  match a with
  | .x => (sign (minus && x), 0)
  | .y => if x then (0, -sign minus) else (1, 0)
  | .z => if minus == x then (1, 0) else (0, 0)

def braDen : Axis → ℕ
  | .z => 1
  | _ => 2

/-- Numerator of the product Pauli bra on a normalized CCZ syndrome ket. -/
def amp (a : Axes) (r s : Word) : Gaussian :=
  (words.map fun x =>
    gm (ccz s x, 0)
      (gm (pauliBra a.1 (bit r 0) (bit x 0))
        (gm (pauliBra a.2.1 (bit r 1) (bit x 1))
          (pauliBra a.2.2 (bit r 2) (bit x 2))))).foldl ga (0, 0)

/-- A matrix element of a full product Pauli outcome in the syndrome basis. -/
def effect (a : Axes) (r s t : Word) : RationalComplex :=
  let z := gm (gc (amp a r s)) (amp a r t)
  let d : ℚ := (8 * braDen a.1 * braDen a.2.1 * braDen a.2.2 : ℕ)
  ((z.1 : ℚ) / d, (z.2 : ℚ) / d)

inductive Check
  | parity | left | right

def checks : List Check := [.parity, .left, .right]

def checkWeight : Check → ℚ
  | .parity => 1 / 6
  | _ => 1 / 12

/-- Wires in the order of the measured Z wire, then the two remaining wires. -/
def screenWires (i : Fin 3) : Fin 3 × Fin 3 × Fin 3 :=
  if i = 0 then (0, 1, 2) else if i = 1 then (1, 0, 2) else (2, 0, 1)

def graphAxes : Check → Axis × Axis
  | .parity => (.y, .y)
  | .left => (.x, .z)
  | .right => (.z, .x)

def screenAxes (i : Fin 3) (c : Check) (r : Word) : Axes :=
  let (a, b) := if bit r i then graphAxes c else (Axis.x, Axis.x)
  if i = 0 then (.z, a, b) else if i = 1 then (a, .z, b) else (a, b, .z)

def screenPass (i : Fin 3) (c : Check) (r : Word) : Bool :=
  let w := screenWires i
  let a := bit r w.2.1
  let b := bit r w.2.2
  if bit r i then a == b else
    match c with
    | .parity => a == b
    | .left => !a
    | .right => !b

inductive Factor
  | i | x | y | z

abbrev Pauli := Factor × Factor × Factor

def Factor.axis : Factor → Axis
  | .y => .y
  | .z => .z
  | _ => .x

def Factor.read : Factor → Bool → ℤ
  | .i, _ => 1
  | _, b => sign b

def Pauli.axes (p : Pauli) : Axes := (p.1.axis, p.2.1.axis, p.2.2.axis)

def Pauli.read (p : Pauli) (r : Word) : ℤ :=
  p.1.read (bit r 0) * p.2.1.read (bit r 1) * p.2.2.read (bit r 2)

/-- The coefficients of (D − R)/7, in units of 1/112. -/
def paulis : List (Pauli × ℤ) := [
  ((.i,.i,.i), -2), ((.i,.i,.x), -1), ((.i,.x,.i), -1),
  ((.i,.x,.x), -1), ((.i,.x,.z), -1), ((.i,.y,.y), -1), ((.i,.z,.x), -1),
  ((.x,.i,.i), -1), ((.x,.i,.x), -1), ((.x,.i,.z), -1),
  ((.x,.x,.i), -1), ((.x,.x,.x), 7), ((.x,.x,.z), -1), ((.x,.y,.y), 7),
  ((.x,.z,.i), -1), ((.x,.z,.x), -1), ((.x,.z,.z), 1), ((.y,.i,.y), -1),
  ((.y,.x,.y), 7), ((.y,.y,.i), -1), ((.y,.y,.x), 7), ((.y,.y,.z), 1),
  ((.y,.z,.y), 1), ((.z,.i,.x), -1), ((.z,.x,.i), -1), ((.z,.x,.x), -1),
  ((.z,.x,.z), 1), ((.z,.y,.y), 1), ((.z,.z,.x), 1)]

structure Readout where
  axes : Axes
  raw : Word
  weight : ℚ
  A : ℚ
  C : ℚ

/-- The two local experiments, grown into full outcomes by reading any identity
factors in X and then ignoring those signs. -/
def readouts : List Readout :=
  ([0, 1, 2] : List (Fin 3)).flatMap (fun i => checks.flatMap fun c =>
    words.map fun r =>
      ⟨screenAxes i c r, r, 13 / 14 * checkWeight c, if screenPass i c r then 1 else -11 / 13, 0⟩)
  ++ paulis.flatMap (fun (p, b) => words.map fun r =>
    ⟨p.axes, r, (b.natAbs : ℚ) / 756, 1,
      (27 / 4) * ((sign (decide (b < 0)) * p.read r : ℤ) : ℚ)⟩)

def moment (f : Readout → ℚ) (s t : Word) : RationalComplex :=
  (readouts.map fun r => qs (r.weight * f r) (effect r.axes r.raw s t)).foldl qa (0, 0)

def screenEigen (s : Word) : ℚ :=
  if s = 0 then 1 else if paritySign s = -1 then 1 / 2 else 1 / 3

def firstEigen (s : Word) : ℚ :=
  ((if s = 0 then 8 else 0) - (paritySign s : ℚ)) / 7

def correctionEigen (s : Word) : ℚ := (if s = 0 then 1 else 0) - firstEigen s

def squareEigen (s : Word) : ℚ :=
  1 / 14 + 13 / 14 * (screenEigen s + (11 / 13) ^ 2 * (1 - screenEigen s))

def diag (f : Word → ℚ) (s t : Word) : RationalComplex :=
  (if s = t then f s else 0, 0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
/-- The exact product Pauli experiment has diagonal normalization and all five
score moments, including the mixed A C moment, on the full syndrome matrix. -/
theorem readout_moments (s t : Word) :
    moment (fun _ => 1) s t = diag (fun _ => 1) s t ∧
    moment Readout.A s t = diag firstEigen s t ∧
    moment Readout.C s t = diag correctionEigen s t ∧
    moment (fun r => r.A * r.C) s t = diag correctionEigen s t ∧
    moment (fun r => r.A ^ 2) s t = diag squareEigen s t ∧
    moment (fun r => r.C ^ 2) s t = diag (fun _ => 729 / 224) s t := by
  revert t
  fin_cases s <;> decide +kernel

/-- Each local outcome has nonnegative random-setting probability. -/
theorem readout_weights_nonnegative :
    readouts.all (fun r => decide (0 ≤ r.weight)) = true := by decide +kernel

/-- The all-zero syndrome is normalized and orthogonal to the other seven. -/
theorem ccz_orthogonal (s t : Word) :
    (words.map fun x => ccz s x * ccz t x).sum = if s = t then 8 else 0 := by
  revert t
  fin_cases s <;> decide +kernel

end HypergraphS147
