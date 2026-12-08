import Std.Tactic

namespace MarkedEndpointBox

def subsets {α : Type} (k : Nat) (xs : List α) : List (List α) :=
  match xs with
  | [] => if k == 0 then [[]] else []
  | a :: tail => match k with
    | 0 => [[]]
    | n + 1 =>
      (subsets n tail).map (a :: ·) ++ subsets (n + 1) tail
termination_by structural xs

def gap (a b : Nat) : Nat := max (a - b) (b - a)

def coordinates (m p : Nat) : Nat × Nat :=
  let r := m / 2 + 1
  let width := m + 1 - r
  (r + (p - 2) / width, r + (p - 2) % width)

def dist (m a b : Nat) : Nat :=
  if a == b then 0 else
  if a < 2 && b < 2 then m else
  if a == 0 then (coordinates m b).1 else
  if a == 1 then (coordinates m b).2 else
  if b == 0 then (coordinates m a).1 else
  if b == 1 then (coordinates m a).2 else
  let (x, y) := coordinates m a
  let (u, v) := coordinates m b
  max (gap x u) (gap y v)

def collinear (m : Nat) : List Nat → Bool
  | [a, b, c] =>
    let x := dist m a b
    let y := dist m a c
    let z := dist m b c
    x + y == z || x + z == y || y + z == x
  | _ => false

def chainLength (m : Nat) : List Nat → Nat
  | a :: b :: tail => dist m a b + chainLength m (b :: tail)
  | _ => 0

def insert (m first a : Nat) : List Nat → List Nat
  | [] => [a]
  | b :: tail => if dist m first a ≤ dist m first b then a :: b :: tail
                 else b :: insert m first a tail

def orderedByDistance (m first : Nat) : List Nat → List Nat
  | [] => []
  | a :: tail => insert m first a (orderedByDistance m first tail)

def geodesicOrder (m : Nat) (points : List Nat) (first : Nat) : Bool :=
  let ordered := orderedByDistance m first points
  chainLength m ordered == dist m first (ordered.getLastD first)

def compatible (m : Nat) (chosen : List Nat) (v : Nat) : Bool :=
  (subsets 3 chosen).all (fun triple => (subsets 3 (v :: triple)).any (collinear m)) &&
  (subsets 4 chosen).all (fun quadruple =>
    let points := v :: quadruple
    !(points.any (geodesicOrder m points)))

def extension (m needed : Nat) (chosen candidates : List Nat) : Bool :=
  match candidates with
  | [] => needed == 0
  | v :: tail =>
    if needed == 0 then true else
      (compatible m chosen v && extension m (needed - 1) (v :: chosen) tail) ||
      extension m needed chosen tail
termination_by structural candidates

def hasSix (m : Nat) : Bool :=
  let width := m + 1 - (m / 2 + 1)
  extension m 6 [0, 1] (List.range' 2 (width * width))

set_option maxRecDepth 25000
set_option maxHeartbeats 0

theorem boxFive : hasSix 5 = false := by native_decide
theorem boxSix : hasSix 6 = false := by native_decide
theorem boxSeven : hasSix 7 = false := by native_decide
theorem boxEight : hasSix 8 = false := by native_decide

end MarkedEndpointBox
