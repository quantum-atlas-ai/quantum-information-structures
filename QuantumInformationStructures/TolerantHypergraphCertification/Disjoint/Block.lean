module

public import Mathlib.Algebra.Ring.Pi
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.OfFn
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

set_option autoImplicit false

namespace HypergraphCert

inductive Outcome
  | empty | xp | xm | yp | ym | zp | zm
  deriving DecidableEq, Inhabited

inductive Axis
  | x | y | z
  deriving DecidableEq

instance : Fintype Outcome where
  elems := {.empty, .xp, .xm, .yp, .ym, .zp, .zm}
  complete x := by cases x <;> decide

instance : Fintype Axis where
  elems := {.x, .y, .z}
  complete a := by cases a <;> decide

abbrev Effect := Outcome × Outcome × Outcome

def Effect.initial : Effect := (.empty, .empty, .empty)

def Effect.get (e : Effect) (i : Fin 3) : Outcome :=
  if i.val = 0 then e.1 else if i.val = 1 then e.2.1 else e.2.2

def Effect.set (e : Effect) (i : Fin 3) (v : Outcome) : Effect :=
  if i.val = 0 then (v, e.2) else if i.val = 1 then (e.1, v, e.2.2)
  else (e.1, e.2.1, v)

def Axis.plus : Axis → Outcome
  | .x => .xp
  | .y => .yp
  | .z => .zp

def Axis.minus : Axis → Outcome
  | .x => .xm
  | .y => .ym
  | .z => .zm

def wires : List (Fin 3) := [0, 1, 2]
def words : List (Fin 8) := List.ofFn id
def bit (x : Fin 8) (i : Fin 3) : Bool := x.val.testBit i.val

abbrev Gauss := ℤ × ℤ

def gmul (a b : Gauss) : Gauss :=
  (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)

def bra (o : Outcome) (z x : Bool) : Gauss :=
  match o, x with
  | .empty, _ => if z == x then (1, 0) else (0, 0)
  | .xp, _ | .xm, false | .yp, false | .ym, false | .zp, false | .zm, true => (1, 0)
  | .xm, true => (-1, 0)
  | .yp, true => (0, -1)
  | .ym, true => (0, 1)
  | .zp, true | .zm, false => (0, 0)

def parity (x : Fin 8) : ℤ :=
  wires.foldl (fun a i => if bit x i then -a else a) 1

/-- Integer coordinates of a CCZ syndrome ket, before division by sqrt(8). -/
def syndromeSign (s x : Fin 8) : ℤ :=
  (if x.val = 7 then -1 else 1) * parity ⟨s.val &&& x.val, by
    exact lt_of_le_of_lt Nat.and_le_left s.isLt⟩

def amplitude (e : Effect) (s z : Fin 8) : Gauss :=
  words.foldl (fun a x =>
    let b := wires.foldl (fun g i => gmul g (bra (e.get i) (bit z i) (bit x i)))
      (syndromeSign s x, 0)
    (a.1 + b.1, a.2 + b.2)) (0, 0)

def isXY (o : Outcome) : Bool :=
  o == .xp || o == .xm || o == .yp || o == .ym

/-- Born probability for a partial product of Pauli outcomes on the CCZ syndrome state.
For unmeasured wires we sum squared amplitudes over their computational basis.
The integer amplitudes omit normalization, restored by the factor 2^(3 + #XY). -/
def bornAmplitude (e : Effect) (s : Fin 8) : ℚ :=
  let n := (words.map fun z =>
    if wires.all (fun i => e.get i == .empty || !bit z i) then
      let a := amplitude e s z
      a.1 * a.1 + a.2 * a.2
    else 0).sum
  (n : ℚ) / (2 : ℚ) ^ (3 + (wires.filter fun i => isXY (e.get i)).length)

def Outcome.code : Outcome → Nat
  | .empty => 0 | .xp => 1 | .xm => 2 | .yp => 3 | .ym => 4 | .zp => 5 | .zm => 6

/-- Each row stores eight numerators with denominator 64, low syndrome first,
seven bits per entry. Outcome indices follow the declaration order. -/
def packedRows : Array Nat := #[
    36312488334073920, 9078122151155760, 27234366182918160, 18156244167036960, 18156244167036960, 18156244167036960, 18156244167036960,
    9079230185084976, 4539061041763368, 4540169143321608, 4539615092542488, 4539615092542488, 1108101566496, 9078122083518480,
    27233258148988944, 4539061109392392, 22694197039596552, 13616629074494472, 13616629074494472, 18155136065470464, 9078122083518480,
    18156244167036960, 4539061075577880, 13617183091459080, 13616629040679960, 4539615126357000, 9078122083518480, 9078122083518480,
    18156244167036960, 4539061075577880, 13617183091459080, 4539615126357000, 13616629040679960, 9078122083518480, 9078122083518480,
    18156244167036960, 67637280, 18156244099399680, 9078122083518480, 9078122083518480, 9078122083518480, 9078122083518480,
    18156244167036960, 9078122083518480, 9078122083518480, 9078122083518480, 9078122083518480, 9078122083518480, 9078122083518480,
    9218868162332720, 4539061042283560, 4679807120049160, 4609434081166360, 4609434081166360, 140746078814240, 9078122083518480,
    4539069631693864, 2269530520879652, 2269539110814212, 2269534815846932, 2269534815846932, 8589934624, 4539061041759240,
    4679798530638856, 2269530521403908, 2410268009234948, 2339899265319428, 2339899265319428, 140737488879616, 4539061041759240,
    4609434081166360, 2269530521141780, 2339903560024580, 2339899265057300, 2269534816109060, 70373039407120, 4539061041759240,
    4609434081166360, 2269530521141780, 2339903560024580, 2269534816109060, 2339899265057300, 70373039407120, 4539061041759240,
    140746078814240, 524320, 140746078289920, 70373039407120, 70373039407120, 70373039407120, 70373039407120,
    9078122083518480, 4539061041759240, 4539061041759240, 4539061041759240, 4539061041759240, 70373039407120, 9007749044111360,
    27093620171741200, 4539061108872200, 22554559062869000, 13546810085870600, 13546810085870600, 18015498088222720, 9078122083518480,
    4540160553391112, 2269530520883716, 2270630032507396, 2270080276695556, 2270080276695556, 1099511631872, 4539061041759240,
    22553459618350088, 2269530587988484, 20283929030361604, 11276729809175044, 11276729809175044, 18014398576590848, 4539061041759240,
    13546810085870600, 2269530554436100, 11277279531434500, 11276729775622660, 2270080310247940, 9007749044111360, 4539061041759240,
    13546810085870600, 2269530554436100, 11277279531434500, 2270080310247940, 11276729775622660, 9007749044111360, 4539061041759240,
    18015498088222720, 67112960, 18015498021109760, 9007749044111360, 9007749044111360, 9007749044111360, 9007749044111360,
    9078122083518480, 4539061041759240, 4539061041759240, 4539061041759240, 4539061041759240, 9007749044111360, 70373039407120,
    18156244167036960, 4539061075577880, 13617183091459080, 13546810052576280, 4609434114460680, 9078122083518480, 9078122083518480,
    4539615092542488, 2269530520881684, 2270084571660804, 2270080276693524, 2269534815848964, 554050783248, 4539061041759240,
    13616629074494472, 2269530554696196, 11347098519798276, 11276729775882756, 2339899298611716, 9077568032735232, 4539061041759240,
    13546264625021976, 2269530554434068, 11276734070587908, 11276729775620628, 2269534849401348, 4539061041759240, 9007203583262736,
    4609979542014984, 2269530521143812, 2340449020871172, 2270080276955652, 2339899265059332, 4539061041759240, 70918500255744,
    9078122083518480, 33818640, 9078122049699840, 4539061041759240, 4539061041759240, 4539061041759240, 4539061041759240,
    9078122083518480, 4539061041759240, 4539061041759240, 9007749010817040, 70373072701440, 4539061041759240, 4539061041759240,
    18156244167036960, 4539061075577880, 13617183091459080, 4609434114460680, 13546810052576280, 9078122083518480, 9078122083518480,
    4539615092542488, 2269530520881684, 2270084571660804, 2269534815848964, 2270080276693524, 554050783248, 4539061041759240,
    13616629074494472, 2269530554696196, 11347098519798276, 2339899298611716, 11276729775882756, 9077568032735232, 4539061041759240,
    4609979542014984, 2269530521143812, 2340449020871172, 2339899265059332, 2270080276955652, 4539061041759240, 70918500255744,
    13546264625021976, 2269530554434068, 11276734070587908, 2269534849401348, 11276729775620628, 4539061041759240, 9007203583262736,
    9078122083518480, 33818640, 9078122049699840, 4539061041759240, 4539061041759240, 4539061041759240, 4539061041759240,
    9078122083518480, 4539061041759240, 4539061041759240, 70373072701440, 9007749010817040, 4539061041759240, 4539061041759240,
    18156244167036960, 67637280, 18156244099399680, 9078122083518480, 9078122083518480, 9078122083518480, 9078122083518480,
    1108101566496, 4128, 1108101562368, 554050783248, 554050783248, 554050783248, 554050783248,
    18155136065470464, 67633152, 18155135997837312, 9077568032735232, 9077568032735232, 9077568032735232, 9077568032735232,
    9078122083518480, 33818640, 9078122049699840, 4539061041759240, 4539061041759240, 4539061041759240, 4539061041759240,
    9078122083518480, 33818640, 9078122049699840, 4539061041759240, 4539061041759240, 4539061041759240, 4539061041759240,
    9078122083518480, 33818640, 9078122049699840, 4539061041759240, 4539061041759240, 4539061041759240, 4539061041759240,
    9078122083518480, 33818640, 9078122049699840, 4539061041759240, 4539061041759240, 4539061041759240, 4539061041759240,
    18156244167036960, 9078122083518480, 9078122083518480, 9078122083518480, 9078122083518480, 9078122083518480, 9078122083518480,
    9078122083518480, 4539061041759240, 4539061041759240, 4539061041759240, 4539061041759240, 554050783248, 9077568032735232,
    9078122083518480, 4539061041759240, 4539061041759240, 4539061041759240, 4539061041759240, 9077568032735232, 554050783248,
    9078122083518480, 4539061041759240, 4539061041759240, 9077567998920720, 554084597760, 4539061041759240, 4539061041759240,
    9078122083518480, 4539061041759240, 4539061041759240, 554084597760, 9077567998920720, 4539061041759240, 4539061041759240,
    9078122083518480, 33818640, 9078122049699840, 4539061041759240, 4539061041759240, 4539061041759240, 4539061041759240,
    9078122083518480, 9078122049699840, 33818640, 4539061041759240, 4539061041759240, 4539061041759240, 4539061041759240
  ]

def bornRat (e : Effect) (s : Fin 8) : ℚ :=
  let row := packedRows[(e.1.code * 7 + e.2.1.code) * 7 + e.2.2.code]?.getD 0
  ((row >>> (7 * s.val)) % 128 : ℕ) / 64

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
/-- Every packed table entry equals its directly evaluated Born probability. -/
theorem bornRat_eq_amplitude (e : Effect) (s : Fin 8) : bornRat e s = bornAmplitude e s := by
  rcases e with ⟨a, b, c⟩
  cases a <;> cases b <;> revert c s <;> decide +kernel

def yesWeight : Fin 8 → ℚ := ![95, 0, 0, 1, 0, 1, 1, 2] / 100
def noWeight : Fin 8 → ℚ := ![94, 1, 1, 0, 1, 0, 0, 3] / 100

def baseRat (e : Effect) : ℚ := bornRat e 0
def deltaRat (e : Effect) : ℚ := (words.map fun s => (parity s : ℚ) * bornRat e s).sum
def yesRat (e : Effect) : ℚ := (words.map fun s => yesWeight s * bornRat e s).sum
def noRat (e : Effect) : ℚ := (words.map fun s => noWeight s * bornRat e s).sum

def score (e : Effect) : ℚ := deltaRat e ^ 2 / baseRat e

/-- Unnormalized second-moment bound for a block at a partial Pauli effect.
With two X/Y outcomes, only the last axis giving even Y parity contributes. -/
def blockPotential (e : Effect) : ℚ :=
  if wires.any (fun i => e.get i == .zp || e.get i == .zm) then 0 else
  let unseen := wires.filter fun i => e.get i == .empty
  match unseen with
  | [] => score e
  | [i] =>
    let axis := if (wires.filter fun j => e.get j == .yp || e.get j == .ym).length == 1
      then Axis.y else Axis.x
    score (e.set i axis.plus) + score (e.set i axis.minus)
  | [_, _] =>
    if wires.any (fun i => e.get i == .xp) then 112 / 9
    else if wires.any (fun i => e.get i == .xm) then 16
    else 64 / 5
  | _ => 256 / 9

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
/-- Each partial effect obeys the support and quadratic bounds used by the copy potential. -/
theorem block_bounds (e : Effect) :
    0 ≤ baseRat e ∧ (19 / 20) * baseRat e ≤ yesRat e ∧
    (47 / 50) * baseRat e ≤ noRat e ∧
    yesRat e - noRat e = deltaRat e / 100 ∧
    0 ≤ blockPotential e ∧ deltaRat e ^ 2 ≤ baseRat e * blockPotential e ∧
    (baseRat e = 0 → blockPotential e = 0) := by
  rcases e with ⟨a, b, c⟩
  cases a <;> cases b <;> revert c <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
/-- The first measurement of a wire conserves all four masses and does not increase the potential. -/
theorem block_split (e : Effect) (i : Fin 3) (a : Axis) (h : e.get i = .empty) :
    let l := e.set i a.plus
    let r := e.set i a.minus
    baseRat l + baseRat r = baseRat e ∧
    yesRat l + yesRat r = yesRat e ∧ noRat l + noRat r = noRat e ∧
    deltaRat l + deltaRat r = deltaRat e ∧ blockPotential l + blockPotential r ≤ blockPotential e := by
  rcases e with ⟨x, y, z⟩
  cases x <;> cases y <;> revert z i a h <;> decide +kernel

/-- An empty record has unit mass, zero parity contrast and the stated initial potential. -/
theorem block_initial : baseRat Effect.initial = 1 ∧ yesRat Effect.initial = 1 ∧
    noRat Effect.initial = 1 ∧ deltaRat Effect.initial = 0 ∧
    blockPotential Effect.initial = 256 / 9 := by decide +kernel

end HypergraphCert
