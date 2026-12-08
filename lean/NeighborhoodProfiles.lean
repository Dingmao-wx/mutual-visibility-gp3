import Std.Tactic

namespace NeighborhoodProfiles

abbrev Edge := Nat × Nat
abbrev Profile := List Int

def anchorDist (n : Nat) (edges : List Edge) (i j : Nat) : Int :=
  if j = n || edges.contains (i, j) then 1 else 2

def pairs (xs : List Nat) : List Edge :=
  xs.flatMap fun i => (xs.filter (i < ·)).map fun j => (i, j)

def triples (xs : List Nat) : List (Nat × Nat × Nat) :=
  (pairs xs).flatMap fun (i, j) => (xs.filter (j < ·)).map fun k => (i, j, k)

def offsets : Nat → List Profile
  | 0 => [[0]]
  | n + 1 => ([-1, 0, 1] : List Int).flatMap fun v => (offsets n).map (v :: ·)

def collinear (a b c : Int) : Bool :=
  a + b == c || a + c == b || b + c == a

def possibleProfile (n : Nat) (edges : List Edge) (p : Profile) : Bool :=
  let anchors := List.range (n + 1)
  let d := anchorDist n edges
  (pairs anchors).all (fun (i, j) => (p[i]! - p[j]!).natAbs ≤ (d i j).natAbs) &&
  (triples anchors).all (fun (i, j, k) =>
    collinear (d i j) (d i k) (d j k) ||
    (p[i]! - p[j]!).natAbs == (d i j).natAbs ||
    (p[i]! - p[k]!).natAbs == (d i k).natAbs ||
    (p[j]! - p[k]!).natAbs == (d j k).natAbs)

def compatible (n : Nat) (edges : List Edge) (p q : Profile) : Bool :=
  let anchors := List.range (n + 1)
  let d := anchorDist n edges
  let diff := fun i => (p[i]! - q[i]!).natAbs
  let s := fun i => p[i]! + q[i]!
  let extra := (pairs anchors).filter fun (i, j) =>
    (p[i]! - p[j]!).natAbs != (d i j).natAbs &&
    (q[i]! - q[j]!).natAbs != (d i j).natAbs
  ([1, 2] : List Nat).any (fun v =>
    anchors.all (fun i => diff i ≤ v) &&
    extra.all (fun (i, j) => v == diff i || v == diff j)) ||
  ([-2, -1, 0] : List Int).any (fun v =>
    anchors.all (fun i => v ≤ s i) &&
    extra.all (fun (i, j) => v == s i || v == s j))

def capacity (n : Nat) (edges : List Edge) (p : Profile) : Nat :=
  if compatible n edges p p then 3 else 1

def weightedCliques (n : Nat) (edges : List Edge) :
    Nat → List Profile → Nat
  | 0, _ => 0
  | _ + 1, [] => 0
  | f + 1, p :: ps =>
      max (weightedCliques n edges f ps)
          (capacity n edges p +
           weightedCliques n edges f (ps.filter (compatible n edges p)))

def bound (n : Nat) (edges : List Edge) : Nat :=
  let ps := (offsets n).filter (possibleProfile n edges)
  weightedCliques n edges ps.length ps

def pathCapacity (p : Profile) : Nat :=
  if ([-1, 0, 1] : List Int).any (fun v =>
      (p.filter (· == v)).length ≥ 2 && p.any (· < v)) then 1 else 3

def pathBound (n : Nat) (edges : List Edge) : Nat :=
  ((offsets n).filter (possibleProfile n edges)).foldl (fun s p => s + pathCapacity p) 0

def bfsProfiles (n : Nat) (edges : List Edge) : List Profile :=
  (offsets n).filter fun p => p.contains (-1) && possibleProfile n edges p

def singleParents (n : Nat) (edges : List Edge) : List Nat :=
  (List.range n).filter fun i =>
    (bfsProfiles n edges).any fun p =>
      p[i]! == -1 && (p.filter (· == -1)).length == 1

def wheelEdges : List Edge := [(0, 1), (0, 4), (1, 2), (2, 3), (3, 4)]

def wheelRotations (rim : Profile) : List Profile :=
  (List.range 5).map fun start =>
    ((List.range 5).map fun i => rim[(start + i) % 5]!) ++ [0]

def wheelOrdinary : List Profile :=
  wheelRotations [-1, 0, 1, 1, 0] ++ wheelRotations [-1, -1, 0, 1, 0]

def possibleSecondLayer (n : Nat) (edges : List Edge) (p : Profile) : Bool :=
  let anchors := List.range (n + 1)
  let d := anchorDist n edges
  let explainsPair := fun i j =>
    (p[i]! - p[j]!).natAbs == (d i j).natAbs ||
      (p[i]! == -1 && p[j]! == -1 && d i j == 2)
  p.contains (-1) &&
  (pairs anchors).all (fun (i, j) => (p[i]! - p[j]!).natAbs ≤ (d i j).natAbs) &&
  (triples anchors).all (fun (i, j, k) =>
    collinear (d i j) (d i k) (d j k) ||
    explainsPair i j || explainsPair i k || explainsPair j k)

set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem wheelFarProfiles :
    ((bfsProfiles 5 wheelEdges).all wheelOrdinary.contains &&
      (bfsProfiles 5 wheelEdges).length == 10) = true := by decide

theorem wheelNearProfiles :
    let allowed := wheelOrdinary ++ wheelRotations [-1, -1, 0, -1, 0] ++ [[-1, -1, -1, -1, -1, 0]]
    (((offsets 5).filter (possibleSecondLayer 5 wheelEdges)).all allowed.contains &&
      ((offsets 5).filter (possibleSecondLayer 5 wheelEdges)).length == 16) = true := by decide

def squareWheelEdges : List Edge := [(0, 1), (0, 3), (1, 2), (2, 3)]

theorem squareWheelWithExtraNoRimNeighbor :
    (((offsets 5).filter (fun p =>
      possibleSecondLayer 5 squareWheelEdges p &&
      squareWheelEdges.all (fun (i, j) => !(p[i]! == -1 && p[j]! == -1)))).all
        (fun p => (List.range 4).all (fun i => p[i]! != -1))) = true := by
  decide

#print axioms squareWheelWithExtraNoRimNeighbor

def squareWheelProfiles : List Profile :=
  ([[-1, 0, 1, 0], [-1, 0, -1, 0], [-1, -1, -1, 0], [-1, -1, -1, -1]] : List Profile).flatMap
    fun rim => (List.range 4).map fun start =>
      ((List.range 4).map fun i => rim[(start + i) % 4]!) ++ [0]

theorem squareWheelFarProfiles :
    ((bfsProfiles 4 squareWheelEdges).all squareWheelProfiles.contains &&
     (bfsProfiles 4 squareWheelEdges).length == 11) = true := by decide

theorem squareWheelNearProfiles :
    let profiles := (offsets 4).filter (possibleSecondLayer 4 squareWheelEdges)
    (profiles.all squareWheelProfiles.contains && profiles.length == 11) = true := by decide

theorem squareWheelMergeRectangle {height inside : Nat} (level : 2 ≤ height)
    (insideBounds : 1 ≤ inside ∧ inside ≤ 2) :
    2 < height + height ∧ inside < height + height ∧
      height < 2 + height ∧ height < inside + height := by omega

theorem wheelAdjacentTypeDistance {h k d : Int} {adjustment : Int}
    (leftBound : h - k + 1 ≤ d) (rightBound : k - h + 1 ≤ d)
    (upper : d < h + k + adjustment)
    (options : d = (h-k+1).natAbs ∨ d = (h-k-1).natAbs ∨ d = h+k+adjustment) :
    d = (h-k).natAbs + 1 := by
  rcases options with option | option | option
  · omega
  · omega
  · omega

theorem wheelSharedClosestDistance {h k d : Int}
    (total : d < h + k) (shiftBound : h - k + 1 ≤ d)
    (options : d = (h-k).natAbs ∨ d = h+k) :
    h < k ∧ d = k - h := by
  omega

theorem wheelFarPairDistance {h k d : Int}
    (firstBound : h - k + 2 ≤ d) (secondBound : k - h + 2 ≤ d)
    (options : d = (h-k).natAbs ∨ d = h+k) :
    d = h+k := by
  omega

theorem degreeThree0 : bound 3 [] = 18 := by decide
theorem degreeThree1 : bound 3 [(1, 2)] = 12 := by decide
theorem degreeThree2 : bound 3 [(0, 1), (0, 2)] = 12 := by decide

theorem degreeFourP3 : bound 4 [(1, 3), (2, 3)] = 10 := by decide
theorem degreeFourClaw : bound 4 [(0, 3), (1, 3), (2, 3)] = 3 := by decide
theorem degreeFourP4 : bound 4 [(0, 1), (0, 3), (1, 2)] = 6 := by decide
theorem degreeFourC4 : bound 4 [(0, 1), (0, 3), (1, 2), (2, 3)] = 6 := by decide

theorem degreeFiveC4 : bound 5 [(0, 1), (0, 3), (1, 2), (2, 3)] = 6 := by decide
theorem degreeFiveMissing : bound 5 [(0, 1), (1, 3), (1, 4), (2, 3), (2, 4)] = 3 := by decide
theorem degreeFiveC5 : bound 5 [(0, 1), (0, 4), (1, 2), (2, 3), (3, 4)] = 5 := by decide
theorem degreeFiveComplete : bound 5 [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)] = 3 := by decide

theorem pathsDegreeThree0 : pathBound 3 [] = 18 := by decide
theorem pathsDegreeThree1 : pathBound 3 [(1, 2)] = 20 := by decide
theorem pathsDegreeThree2 : pathBound 3 [(0, 1), (0, 2)] = 16 := by decide
theorem pathsDegreeFourP3 : pathBound 4 [(1, 3), (2, 3)] = 16 := by decide
theorem pathsDegreeFourClaw : pathBound 4 [(0, 3), (1, 3), (2, 3)] = 6 := by decide
theorem pathsDegreeFourP4 : pathBound 4 [(0, 1), (0, 3), (1, 2)] = 14 := by decide
theorem pathsDegreeFourC4 : pathBound 4 [(0, 1), (0, 3), (1, 2), (2, 3)] = 20 := by decide
theorem pathsDegreeFiveC4 : pathBound 5 [(0, 1), (0, 3), (1, 2), (2, 3)] = 12 := by decide
theorem pathsDegreeFiveMissing : pathBound 5 [(0, 1), (1, 3), (1, 4), (2, 3), (2, 4)] = 8 := by decide
theorem pathsDegreeFiveC5 : pathBound 5 [(0, 1), (0, 4), (1, 2), (2, 3), (3, 4)] = 10 := by decide
theorem pathsDegreeFiveComplete :
    pathBound 5 [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)] = 6 := by decide

theorem clawCommonZero :
    (bfsProfiles 4 [(0, 3), (1, 3), (2, 3)]).all (fun p => p[3]! == 0) = true := by
  decide

theorem missingCommonZero :
    (bfsProfiles 5 [(0, 1), (1, 3), (1, 4), (2, 3), (2, 4)]).all
      (fun p => p[1]! == 0) = true := by
  decide

theorem completeCommonZero :
    (bfsProfiles 5 [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)]).all
      (fun p => p[0]! == 0) = true := by
  decide

theorem missingSingleParents :
    singleParents 5 [(0, 1), (1, 3), (1, 4), (2, 3), (2, 4)] = [0, 3, 4] := by
  decide

theorem completeSingleParents :
    singleParents 5 [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)] = [2, 3, 4] := by
  decide

theorem squareIsolateProfiles :
    (bfsProfiles 5 [(0, 1), (0, 3), (1, 2), (2, 3)]).all (fun p =>
      (p[4]! == 1 && ((p.take 4).filter (· == -1)).length ≥ 3) ||
      (p[4]! == -1 && ((p.take 4).filter (· == 1)).length ≥ 3)) = true := by
  decide

theorem squareIsolateSingleParents :
    singleParents 5 [(0, 1), (0, 3), (1, 2), (2, 3)] = [4] := by
  decide

theorem parentRectangle {d u v : Nat}
    (hd : 4 ≤ d) (hu : 0 < u ∧ u ≤ 2) (hv : 0 < v ∧ v ≤ 2) :
    ¬ (u + d = d ∨ d + d = u ∨ v + d = d ∨ d + d = v) := by
  omega

theorem radial_dichotomy {r s d edge : Nat}
    (leS : r ≤ s) (hR : 2 ≤ r)
    (short : 0 < edge ∧ edge ≤ 2) (hd : 0 < d)
    (triangles : edge + r = r ∨ r + r = edge ∨
      edge + s = s ∨ s + s = edge ∨
      r + s = d ∨ r + d = s ∨ s + d = r) :
    d = s - r ∨ d = r + s := by omega

theorem saturation_of_lipschitz {x z y first last : Int}
    (total : y = x + first + last)
    (left : z ≤ x + first) (right : y ≤ z + last) :
    z = x + first := by omega

#print axioms degreeThree0
#print axioms degreeFiveC4
#print axioms pathsDegreeThree1

end NeighborhoodProfiles
