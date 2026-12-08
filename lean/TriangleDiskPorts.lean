import Std.Tactic

namespace TriangleDiskPorts

abbrev Distances := Array (Array Nat)

def gap (a b : Nat) : Nat := max (a - b) (b - a)

def crossPorts : List (Nat × Nat) := [(0, 2), (0, 3), (1, 2), (1, 3)]

def adjacentPorts : List (Nat × Nat) := [(0, 1), (2, 3)]

def portMetric (cross : Array Nat) (a b : Nat) : Nat :=
  let lo := min a b
  let hi := max a b
  if lo = hi then 0
  else if hi - lo = 1 && lo != 1 then 1
  else cross[2 * lo + hi - 2]!

def externalTriangle (cross profile : Array Nat) : Bool :=
  ((adjacentPorts ++ crossPorts).any fun (a, b) =>
    portMetric cross a b == 1 && profile[a]! == 1 && profile[b]! == 1)

def compatible (cross profile : Array Nat) : Bool :=
  (adjacentPorts ++ crossPorts).all fun (a, b) =>
    let d := portMetric cross a b
    gap profile[a]! profile[b]! ≤ d && d ≤ profile[a]! + profile[b]!

def arrays4 (values : List Nat) : List (Array Nat) :=
  values.flatMap fun a => values.flatMap fun b => values.flatMap fun c =>
    values.map fun d => #[a, b, c, d]

def crossOptions (m : Nat) : List (Array Nat) :=
  (arrays4 [m, m + 1, m + 2]).filter fun q =>
    q.contains m &&
    ([(0, 1), (2, 3), (0, 2), (1, 3)] : List (Nat × Nat)).all
      (fun (a, b) => gap q[a]! q[b]! ≤ 1)

def midpointOptions (m : Nat) : List (Array Nat) :=
  let pairs : List (Nat × Nat) := [(0, 0), (0, 1), (1, 0)]
  pairs.flatMap fun (a, b) =>
    pairs.map fun (c, d) => #[m / 2 + a, m / 2 + b, (m + 1) / 2 + c, (m + 1) / 2 + d]

def portIndex (n x : Nat) : Option Nat :=
  if x < 2 then some x else if n - 2 ≤ x && x < n then some (x + 4 - n) else none

def initialDistance (n : Nat) (cross profile : Array Nat) (a b : Nat)
    (triangular : Bool) : Nat :=
  let inside := if triangular then (gap a b + 1) / 2 else gap (a / 2) (b / 2) + gap (a % 2) (b % 2)
  if a = b then 0
  else
    match portIndex n a, portIndex n b with
    | some i, some j => min inside (portMetric cross i j)
    | some i, none => if b = n then profile[i]! else inside
    | none, some j => if a = n then profile[j]! else inside
    | none, none => if a = n || b = n then 100 else inside

def close (n : Nat) (d : Distances) (p : Nat) : Distances :=
  ((List.range (n + 1)).map fun a =>
    ((List.range (n + 1)).map fun b => min d[a]![b]! (d[a]![p]! + d[p]![b]!)).toArray).toArray

def metric (n : Nat) (cross profile : Array Nat) (triangular : Bool) : Distances :=
  let vertices := List.range (n + 1)
  let initial := (vertices.map fun a =>
    (vertices.map fun b => initialDistance n cross profile a b triangular).toArray).toArray
  [0, 1, n - 2, n - 1].foldl (close n) initial

def strict (d : Distances) (a b c : Nat) : Bool :=
  let x := d[a]![b]!
  let y := d[a]![c]!
  let z := d[b]![c]!
  x < y + z && y < x + z && z < x + y

def hasFour (n : Nat) (cross profile : Array Nat) (triangular : Bool := true) : Bool :=
  let d := metric n cross profile triangular
  let vertices := List.range (n + 1)
  vertices.any fun a => vertices.any fun b =>
    a < b && (vertices.any fun c => b < c && strict d a b c &&
      (vertices.any fun e => c < e && strict d a b e && strict d a c e && strict d b c e))

def unresolvedMidpoints (n m : Nat) (triangular : Bool := true) : List (Array Nat × Array Nat) :=
  (crossOptions m).flatMap fun cross => (midpointOptions m).filterMap fun profile =>
    if compatible cross profile && !hasFour n cross profile triangular then some (cross, profile) else none

theorem eight_midpoints :
    (List.range 9).all (fun x => (unresolvedMidpoints 8 (x + 1)).isEmpty) = true := by
  native_decide

theorem ordinary_four_midpoints :
    (List.range 9).all (fun x => (unresolvedMidpoints 8 (x + 1) false).isEmpty) = true := by
  native_decide

def pairOfExteriorEdges (cross : Array Nat) : Bool :=
  ([(0, 1), (2, 3), (0, 2), (1, 3)] : List (Nat × Nat)).any
    (fun (a, b) => cross[a]! == 1 && cross[b]! == 1)

theorem seven_midpoints :
    ((List.range 9).flatMap (fun x => (unresolvedMidpoints 7 (x + 1)).map Prod.fst)).all
      (fun p => pairOfExteriorEdges p ||
        (#[#[1, 2, 2, 1], #[1, 2, 2, 3], #[3, 2, 2, 1]] : Array (Array Nat)).contains p) = true := by
  native_decide

def unresolvedNeighbors (cross degrees : Array Nat) : List (Array Nat) :=
  (arrays4 [1, 2, 3, 4]).filter fun profile =>
    profile.contains 1 && compatible cross profile && !externalTriangle cross profile &&
    (List.range 4).all (fun a => profile[a]! != 1 || degrees[a]! < 4) &&
    !hasFour 7 cross profile

theorem seven_double_edge_neighbors :
    unresolvedNeighbors #[1, 2, 2, 1] #[3, 4, 4, 3] = [] := by
  native_decide

theorem seven_single_edge_neighbors :
    unresolvedNeighbors #[1, 2, 2, 3] #[3, 3, 4, 2] = [#[2, 1, 3, 4], #[3, 4, 2, 1]] := by
  native_decide

theorem seven_external_bridge :
    hasFour 7 #[1, 2, 2, 3] #[2, 1, 2, 1] = true ∧
    hasFour 7 #[1, 2, 2, 3] #[2, 1, 3, 2] = true ∧
    hasFour 7 #[1, 2, 2, 3] #[3, 2, 2, 1] = true := by
  native_decide

theorem lift_strict {left right inside shift : Nat}
    (h₁ : left < right + inside) (h₂ : right < left + inside) (h₃ : inside < left + right) :
    left + shift < right + shift + inside ∧ right + shift < left + shift + inside ∧
    inside < left + shift + (right + shift) := by
  omega

namespace SixVertices

def vertices (n : Nat) : List Nat := List.range n
def ports (n : Nat) : List Nat := [0, 1, n - 2, n - 1]

def strip (endDistance a b : Nat) : Nat :=
  if gap a b = 5 then endDistance else (gap a b + 1) / 2

def extension (n endDistance : Nat) (p : Array Nat) : Array Nat :=
  ((vertices n).map fun a =>
    (((List.range 4).map fun i => p[i]! + strip endDistance (ports n)[i]! a).foldl min 100)).toArray

def strictTriple (x y z : Nat) : Bool :=
  x < y + z && y < x + z && z < x + y

def possible (n endDistance height : Nat) (p : Array Nat) : Bool :=
  let vertices := vertices n
  let d := strip endDistance
  let q := fun i => height + p[i]!
  let pairOK := vertices.all fun a => vertices.all fun b =>
    !(a < b) ||
      (d a b ≤ q a + q b && !(d a b == 1 && q a == 1 && q b == 1))
  let createsFour := vertices.any fun a => vertices.any fun b =>
    a < b && (vertices.any fun c =>
      b < c && strictTriple (d a b) (d a c) (d b c) &&
      strictTriple (d a b) (q a) (q b) &&
      strictTriple (d a c) (q a) (q c) &&
      strictTriple (d b c) (q b) (q c))
  pairOK && !createsFour

def profiles (n endDistance height : Nat) : List (Array Nat) :=
  (arrays4 [0, 1, 2, 3]).filterMap fun p =>
    let q := extension n endDistance p
    if p.contains 0 &&
        (List.range 4).all (fun i => q[(ports n)[i]!]! == p[i]!) &&
        possible n endDistance height q
    then some q else none

def leftEar : Array Nat := #[0, 1, 1, 2, 2, 3]
def rightEar : Array Nat := #[3, 2, 2, 1, 1, 0]
def leftShoulder : List (Array Nat) :=
  [#[0, 0, 1, 1, 2, 1], #[0, 0, 1, 1, 2, 2],
   #[1, 0, 1, 1, 2, 1], #[1, 0, 1, 1, 2, 2]]
def rightShoulder : List (Array Nat) :=
  [#[1, 2, 1, 1, 0, 0], #[2, 2, 1, 1, 0, 0],
   #[1, 2, 1, 1, 0, 1], #[2, 2, 1, 1, 0, 1]]
def shared : Array Nat := #[1, 0, 1, 1, 0, 1]

theorem distance_two_neighbors : profiles 6 2 1 = [] := by native_decide

theorem chord_ears_have_no_external_neighbor :
    (profiles 6 1 1).all (fun p => p[0]! > 0 && p[5]! > 0) = true := by native_decide

theorem chord_unequal_by_one :
    possible 6 1 1 #[1, 0, 1, 1, 1, 2] = false ∧
    possible 6 1 2 #[1, 0, 1, 1, 1, 2] = false ∧
    possible 6 1 1 #[2, 1, 1, 1, 0, 1] = false ∧
    possible 6 1 2 #[2, 1, 1, 1, 0, 1] = false := by native_decide

theorem strip_profiles :
    (profiles 6 3 1 ++ profiles 6 3 2).all (fun p =>
      (leftEar :: rightEar :: shared :: leftShoulder ++ rightShoulder).contains p) = true := by
  native_decide

def canBeAdjacent (p q : Array Nat) : Bool :=
  ([0, 1, 2] : List Nat).any fun shift =>
    (vertices 6).all fun k => gap (1 + p[k]!) (shift + q[k]!) ≤ 1

theorem no_direct_join :
    (leftEar :: leftShoulder).all (fun p =>
      (rightEar :: rightShoulder).all (fun q => !canBeAdjacent p q)) = true := by
  native_decide

theorem left_ear_has_no_join_to_shared :
    canBeAdjacent leftEar shared = false := by native_decide

#print axioms distance_two_neighbors
#print axioms chord_ears_have_no_external_neighbor
#print axioms chord_unequal_by_one
#print axioms strip_profiles
#print axioms no_direct_join
#print axioms left_ear_has_no_join_to_shared

end SixVertices

namespace FiveVertices

def rows : Array (Array Nat) :=
  #[#[0, 0, 1, 1, 2], #[0, 1, 1, 0, 1], #[0, 1, 1, 2, 1], #[0, 1, 1, 2, 2],
    #[1, 0, 1, 0, 1], #[1, 0, 1, 1, 0], #[1, 0, 1, 1, 2], #[1, 2, 1, 1, 0],
    #[2, 1, 1, 0, 0], #[2, 1, 1, 0, 1], #[2, 2, 1, 1, 0]]

theorem strip_profiles :
    (SixVertices.profiles 5 2 1 ++ SixVertices.profiles 5 2 2).all rows.contains = true := by
  native_decide

def pairs (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap fun a => ((List.range n).filter (a < ·)).map (a, ·)

def triples (n : Nat) : List (Nat × Nat × Nat) :=
  (pairs n).flatMap fun (a, b) => ((List.range n).filter (b < ·)).map (a, b, ·)

def strictAt (d : Nat → Nat → Nat) (a b c : Nat) : Bool :=
  SixVertices.strictTriple (d a b) (d a c) (d b c)

def seedDistance (u v : Nat) (six : Array Nat) (a b : Nat) : Nat :=
  let i := min a b
  let j := max a b
  if i = j then 0
  else if j < 5 then SixVertices.strip 2 i j
  else if i < 5 then 1 + rows[#[u, 6, 9, v][j - 5]!]![i]!
  else six[if i = 5 then j - 6 else if i = 6 then j - 6 + 2 else 5]!

def seedValid (u v : Nat) (six : Array Nat) : Bool :=
  let d := seedDistance u v six
  (triples 9).all (fun (a, b, c) =>
    gap (d a b) (d a c) ≤ d b c && d b c ≤ d a b + d a c) &&
  !(triples 9).any (fun (a, b, c) =>
    strictAt d a b c && (List.range 9).any fun e =>
      c < e && strictAt d a b e && strictAt d a c e && strictAt d b c e)

def portOptions : List (Nat × Nat × Array Nat) :=
  [2, 3].flatMap fun u => [7, 10].flatMap fun v =>
    (arrays4 [1, 2, 3, 4]).flatMap fun first =>
      [1, 2, 3, 4].flatMap fun e =>
        [1, 2, 3, 4].filterMap fun f =>
          let six := (first.push e).push f
          if seedValid u v six then some (u, v, six) else none

def allowedSeeds : List (Nat × Nat × Array Nat) :=
  [(2, 7, #[3, 4, 1, 1, 4, 3]), (2, 7, #[3, 4, 3, 1, 4, 3]),
   (2, 10, #[3, 4, 2, 1, 4, 3]), (2, 10, #[3, 4, 3, 1, 4, 3]),
   (3, 7, #[3, 4, 2, 1, 4, 3]), (3, 7, #[3, 4, 3, 1, 4, 3]),
   (3, 10, #[3, 4, 2, 1, 4, 3]), (3, 10, #[3, 4, 3, 1, 4, 3]),
   (3, 10, #[3, 4, 4, 1, 4, 3])]

theorem port_neighbors : portOptions = allowedSeeds := by native_decide

def railOfRow : Array Nat := #[1, 2, 0, 0, 4, 1, 1, 3, 2, 2, 3]

def extensionOptions (u v : Nat) (six : Array Nat) (row h : Nat) : List (Array Nat) :=
  let d := seedDistance u v six
  let q := rows[row]!
  ((List.range 4).foldl (fun ds i =>
    let lower := h + q[(SixVertices.ports 5)[i]!]! - 1
    let values := if railOfRow[row]! == i then [h - 1] else [lower, lower + 1, lower + 2]
    ds.flatMap fun acc => values.map (acc.push ·)) [#[]]).filterMap fun ext =>
      let dist := ((List.range 5).map fun a => h + q[a]!).toArray ++ ext
      if (pairs 9).all (fun (a,b) => gap dist[a]! dist[b]! ≤ d a b && d a b ≤ dist[a]! + dist[b]!) &&
        !(triples 9).any (fun (a,b,c) =>
          strictAt d a b c &&
          SixVertices.strictTriple (d a b) dist[a]! dist[b]! &&
          SixVertices.strictTriple (d a c) dist[a]! dist[c]! &&
          SixVertices.strictTriple (d b c) dist[b]! dist[c]!)
      then some dist else none

def extensionPossible (u v : Nat) (six : Array Nat) (row h : Nat) : Bool :=
  !(extensionOptions u v six row h).isEmpty

theorem port_extension_restrictions :
    allowedSeeds.all (fun (u, v, six) =>
      [2, 3, 4].all fun h =>
        !extensionPossible u v six 1 h && !extensionPossible u v six 5 h &&
        (!extensionPossible u v six 4 h || (u == 3 && v == 10 && six[2]! == 4))) = true := by
  native_decide

def earRail (rail : Nat) : Bool := rail == 0 || rail == 3

def profileRows : List Nat := [0, 2, 3, 4, 6, 7, 8, 9, 10]

theorem no_ear_shoulder_edge_at_first_layer :
    allowedSeeds.all (fun (u, v, six) => profileRows.all (fun row =>
      (extensionOptions u v six row 2).all (fun d =>
        (List.range 4).all (fun i =>
          earRail (railOfRow[row]!) == earRail i || d[5 + i]! != 1)))) = true := by
  native_decide

def twoExtensionsCanBeAdjacent (u v : Nat) (six : Array Nat) (a b h k : Nat) : Bool :=
  let d := seedDistance u v six
  let va := rows[a]!
  let vb := rows[b]!
  (List.range 5).all (fun i => gap (h + va[i]!) (k + vb[i]!) ≤ 1) &&
  (extensionOptions u v six a h).any (fun x =>
    (extensionOptions u v six b k).any (fun y =>
      (List.range 9).all (fun i => gap x[i]! y[i]! ≤ 1) &&
      !(pairs 9).any (fun (i,j) =>
        x[i]! == y[i]! && x[j]! == y[j]! &&
        SixVertices.strictTriple (d i j) x[i]! x[j]! &&
        SixVertices.strictTriple (d i j) y[i]! y[j]!)))

theorem no_ear_shoulder_edge_at_higher_layers :
    allowedSeeds.all (fun (u, v, six) => [2, 3, 4].all (fun h =>
      [0, 1].all (fun shift => profileRows.all (fun a => profileRows.all (fun b =>
        earRail (railOfRow[a]!) == earRail (railOfRow[b]!) ||
        !twoExtensionsCanBeAdjacent u v six a b h (h + shift)))))) = true := by
  native_decide

#print axioms strip_profiles
#print axioms port_neighbors
#print axioms port_extension_restrictions
#print axioms no_ear_shoulder_edge_at_first_layer
#print axioms no_ear_shoulder_edge_at_higher_layers

end FiveVertices

namespace Diamond

open FiveVertices (pairs triples strictAt)

def rows : Array (Array Nat) :=
  #[#[0, 0, 1, 0], #[0, 0, 1, 1], #[0, 1, 0, 0], #[0, 1, 0, 1],
    #[0, 1, 1, 0], #[0, 1, 1, 2], #[1, 0, 0, 1], #[1, 0, 1, 0],
    #[1, 0, 1, 1], #[1, 1, 0, 0], #[1, 1, 0, 1], #[2, 1, 1, 0]]

def core (a b : Nat) : Nat :=
  if a == b then 0 else if gap a b == 3 then 2 else 1

def validAdded (d : Nat → Nat → Nat) (n : Nat) (x : Array Nat) : Bool :=
  (pairs n).all (fun (a,b) => gap x[a]! x[b]! ≤ d a b && d a b ≤ x[a]! + x[b]!) &&
  !(triples n).any (fun (a,b,c) => strictAt d a b c &&
    SixVertices.strictTriple (d a b) x[a]! x[b]! &&
    SixVertices.strictTriple (d a c) x[a]! x[c]! &&
    SixVertices.strictTriple (d b c) x[b]! x[c]!)

def boundedRows (height : Nat) : List (Array Nat) :=
  (arrays4 [0, 1, 2]).filter fun p =>
    p.contains 0 &&
    ((height != 1) || (pairs 4).all (fun (a,b) => !(core a b == 1 && p[a]! == 0 && p[b]! == 0))) &&
    validAdded core 4 (p.map (height + ·))

theorem local_profiles : (boundedRows 1 ++ boundedRows 2).all rows.contains = true := by
  native_decide

def indexPair (n a b : Nat) : Nat :=
  (pairs n).idxOf (min a b, max a b)

def seedMetric (types : Array Nat) (ext : Array Nat) (a b : Nat) : Nat :=
  let i := min a b
  let j := max a b
  if i = j then 0
  else if j < 4 then core i j
  else if i < 4 then 1 + rows[types[j - 4]!]![i]!
  else ext[indexPair types.size (i - 4) (j - 4)]!

def admissibleSeeds (types : Array Nat) : List (Array Nat) :=
  let n := 4 + types.size
  let candidates := (pairs types.size).foldl (fun ds _ =>
    ds.flatMap (fun acc => [1, 2, 3, 4].map (acc.push ·))) [#[]]
  candidates.filter fun ext =>
    let d := seedMetric types ext
    (triples n).all (fun (a,b,c) => gap (d a b) (d a c) ≤ d b c && d b c ≤ d a b + d a c) &&
    !(triples n).any (fun (a,b,c) => strictAt d a b c &&
      (List.range n).any fun e => c < e && strictAt d a b e && strictAt d a c e && strictAt d b c e)

theorem two_shoulders_excluded :
    admissibleSeeds #[4, 8, 10] = [] ∧ admissibleSeeds #[5, 8, 10, 11] = [] := by
  native_decide

def seedEdges : List (Array Nat) :=
  [#[1, 4, 3], #[2, 4, 2], #[2, 4, 3], #[3, 4, 1], #[3, 4, 2], #[3, 4, 3]]

theorem distinct_ears_seed : admissibleSeeds #[5, 8, 11] = seedEdges := by native_decide

def nearest (p : Array Nat) (anchor : List Nat) : List Nat :=
  let minDist := anchor.foldl (fun m i => min m p[i]!) 3
  anchor.filter fun i => p[i]! == minDist

def seedAnchorCompatible (row h newDistance seedRow : Nat) : Bool :=
  let p := rows[row]!
  let q := rows[seedRow]!
  ([[0, 1, 2], [1, 2, 3]] : List (List Nat)).all (fun a =>
    let near := nearest p a
    near != nearest q a || newDistance == gap (h + p[near.head!]!) (1 + q[near.head!]!))

def extensionsFrom (types ports ext : Array Nat) (row h : Nat) : List (Array Nat) :=
  let d := seedMetric types ext
  let p := rows[row]!
  let ranges := (List.range types.size).foldl (fun ds j =>
    let port := ports[j]!
    let low := h + p[port]! - 1
    let options := [low, low + 1, low + 2].filter fun g => seedAnchorCompatible row h g types[j]!
    ds.flatMap fun acc => options.map (acc.push ·)) [#[]]
  ranges.filterMap fun tail =>
    let x := p.map (h + ·) ++ tail
    if validAdded d (4 + types.size) x then some x else none

def extensions (ext : Array Nat) (row h : Nat) : List (Array Nat) :=
  extensionsFrom #[5, 8, 11] #[0, 1, 3] ext row h

theorem shared_ear_excludes_joint_shoulder :
    (admissibleSeeds #[4, 8]).all (fun ext => [2, 3, 4].all (fun h =>
      (extensionsFrom #[4, 8] #[0, 1] ext 0 h).isEmpty)) = true := by
  native_decide

def allowedRows : List Nat := [1, 4, 5, 7, 8, 11]

theorem distinct_ear_profiles :
    seedEdges.all (fun ext => [2, 3, 4].all (fun h => (List.range 12).all (fun row =>
      rows[row]![2]! != 1 || allowedRows.contains row || (extensions ext row h).isEmpty))) = true := by
  native_decide

def twoPointsPossible (ext : Array Nat) (a b h k distance : Nat) : Bool :=
  let d := seedMetric #[5, 8, 11] ext
  (extensions ext a h).any fun x =>
    (extensions ext b k).any fun y =>
      (List.range 7).all (fun i => gap x[i]! y[i]! ≤ distance && distance ≤ x[i]! + y[i]!) &&
      !(pairs 7).any (fun (i,j) =>
        SixVertices.strictTriple distance x[i]! y[i]! &&
        SixVertices.strictTriple distance x[j]! y[j]! &&
        SixVertices.strictTriple (d i j) x[i]! x[j]! &&
        SixVertices.strictTriple (d i j) y[i]! y[j]!)

theorem no_later_joint_ear_type :
    seedEdges.all (fun ext =>
      (extensions ext 4 2).isEmpty &&
      [2, 3, 4].all (fun h =>
        !twoPointsPossible ext 5 4 h (h + 1) 1 && !twoPointsPossible ext 11 4 h (h + 1) 1)) = true := by
  native_decide

theorem double_track_start_distance_ne_two :
    seedEdges.all (fun ext =>
      [2, 3, 4].all (fun h => !twoPointsPossible ext 1 7 h h 2)) = true := by
  native_decide

#print axioms local_profiles
#print axioms two_shoulders_excluded
#print axioms distinct_ears_seed
#print axioms shared_ear_excludes_joint_shoulder
#print axioms distinct_ear_profiles
#print axioms no_later_joint_ear_type
#print axioms double_track_start_distance_ne_two

end Diamond

namespace SingleTriangle

def rows : Array (Array Nat) :=
  #[#[0, 1, 1], #[1, 0, 1], #[1, 1, 0], #[0, 0, 1], #[0, 1, 0], #[1, 0, 0]]

def seedMetric (ext : Array Nat) (a b : Nat) : Nat :=
  let i := min a b
  let j := max a b
  if i = j then 0
  else if j < 3 then 1
  else if i < 3 then 1 + rows[j - 3]![i]!
  else ext[if i = 3 then j - 4 else 2]!

def seedValid (ext : Array Nat) : Bool :=
  let d := seedMetric ext
  (FiveVertices.triples 6).all (fun (a,b,c) => gap (d a b) (d a c) ≤ d b c && d b c ≤ d a b + d a c) &&
  !(FiveVertices.triples 6).any (fun (a,b,c) => FiveVertices.strictAt d a b c &&
    (List.range 6).any fun e =>
      c < e && FiveVertices.strictAt d a b e &&
      FiveVertices.strictAt d a c e && FiveVertices.strictAt d b c e)

def seeds : List (Array Nat) :=
  ([1, 2, 3] : List Nat).flatMap fun a =>
    [1, 2, 3].flatMap fun b => [1, 2, 3].filterMap fun c =>
      if seedValid #[a, b, c] then some #[a, b, c] else none

def sortThree (v : Array Nat) : Array Nat :=
  let low := min v[0]! (min v[1]! v[2]!)
  let high := max v[0]! (max v[1]! v[2]!)
  #[low, v[0]! + v[1]! + v[2]! - low - high, high]

theorem possible_seed_patterns :
    ((seeds.map sortThree).eraseDups ==
      [#[1, 1, 1], #[1, 1, 2], #[1, 2, 3], #[1, 3, 3], #[2, 3, 3], #[3, 3, 3]]) = true := by
  native_decide

def extensionOptions (ext : Array Nat) (row h : Nat) : List (Array Nat) :=
  let p := rows[row]!
  let options := (List.range 3).foldl (fun ds i =>
    let low := h + p[i]! - 1
    let values := if row == i then [h - 1] else [low, low + 1, low + 2]
    ds.flatMap fun acc => values.map (acc.push ·)) [#[]]
  options.filterMap (fun tail =>
    let x := p.map (h + ·) ++ tail
    if Diamond.validAdded (seedMetric ext) 6 x then some x else none)

def extensionPossible (ext : Array Nat) (row h : Nat) : Bool :=
  !(extensionOptions ext row h).isEmpty

theorem extension_when_two_seed_vertices_are_close :
    ([#[1, 1, 2], #[1, 2, 3]] : List (Array Nat)).all (fun ext => [2, 3, 4].all (fun h =>
      !extensionPossible ext 0 h && !extensionPossible ext 5 h)) = true := by
  native_decide

def side (row : Nat) : Bool := row == 0 || row == 1 || row == 3

theorem separated_third_branch :
    ([#[1, 3, 3], #[2, 3, 3]] : List (Array Nat)).all (fun ext =>
      (List.range 6).all (fun row =>
        (extensionOptions ext row 2).all (fun x =>
          (List.range 3).all (fun i => side row == side i || x[3 + i]! != 1))) &&
      [2, 3, 4].all (fun h =>
        [0, 1].all (fun shift =>
          (List.range 6).all (fun a => (List.range 6).all (fun b => side a == side b ||
            (extensionOptions ext a h).all (fun x => (extensionOptions ext b (h + shift)).all (fun y =>
              (List.range 6).any (fun i => gap x[i]! y[i]! > 1) ||
              (FiveVertices.pairs 6).any (fun (i,j) =>
                x[i]! == y[i]! && x[j]! == y[j]! &&
                SixVertices.strictTriple (seedMetric ext i j) x[i]! x[j]! &&
                SixVertices.strictTriple (seedMetric ext i j) y[i]! y[j]!)))))))) = true := by
  native_decide

theorem distant_seed_at_height_two :
    (List.range 3).all (fun row =>
      (extensionOptions #[3, 3, 3] row 2).all (fun x =>
        (List.range 3).any (fun i => i != row && x[3 + i]! == 4))) = true := by
  native_decide

#print axioms possible_seed_patterns
#print axioms extension_when_two_seed_vertices_are_close
#print axioms separated_third_branch
#print axioms distant_seed_at_height_two

end SingleTriangle

#print axioms eight_midpoints
#print axioms ordinary_four_midpoints
#print axioms seven_midpoints
#print axioms seven_double_edge_neighbors
#print axioms seven_single_edge_neighbors
#print axioms seven_external_bridge
#print axioms lift_strict

end TriangleDiskPorts
