# Exact Lean statements for the manuscript

The rows in Appendix B of the revised manuscript point to the fully qualified declarations below. Each code block reproduces the declaration header from the supplied Lean 4.19.0 source. The types of the test definitions are included where the appendix points to a predicate. The predicates and their enumerated domains are defined in the linked source files.

The LRAT soundness declaration takes an explicit successful checker result. Archived DIMACS/LRAT pairs are identified individually by the formula ledger and the SHA-256 manifest. In Lean 4.19.0, native finite computations depend on `Lean.ofReduceBool` when recorded as theorems. See the Lean build log for the reported axiom lines.

## Global

### `acceptedCertificateIsUnsat`

[CheckCertificates.lean, line 39](../lean/CheckCertificates.lean#L39)

```lean
theorem acceptedCertificateIsUnsat (cnf : CNF Nat) (certificate : Array LRAT.IntAction) :
    LRAT.check certificate cnf = true → cnf.Unsat
```

## NeighborhoodProfiles

### `NeighborhoodProfiles.possibleProfile`

[NeighborhoodProfiles.lean, line 24](../lean/NeighborhoodProfiles.lean#L24)

```lean
def possibleProfile (n : Nat) (edges : List Edge) (p : Profile) : Bool
```

### `NeighborhoodProfiles.possibleSecondLayer`

[NeighborhoodProfiles.lean, line 89](../lean/NeighborhoodProfiles.lean#L89)

```lean
def possibleSecondLayer (n : Nat) (edges : List Edge) (p : Profile) : Bool
```

### `NeighborhoodProfiles.clawCommonZero`

[NeighborhoodProfiles.lean, line 191](../lean/NeighborhoodProfiles.lean#L191)

```lean
theorem clawCommonZero :
    (bfsProfiles 4 [(0, 3), (1, 3), (2, 3)]).all (fun p => p[3]! == 0) = true
```

### `NeighborhoodProfiles.missingCommonZero`

[NeighborhoodProfiles.lean, line 195](../lean/NeighborhoodProfiles.lean#L195)

```lean
theorem missingCommonZero :
    (bfsProfiles 5 [(0, 1), (1, 3), (1, 4), (2, 3), (2, 4)]).all
      (fun p => p[1]! == 0) = true
```

### `NeighborhoodProfiles.completeCommonZero`

[NeighborhoodProfiles.lean, line 200](../lean/NeighborhoodProfiles.lean#L200)

```lean
theorem completeCommonZero :
    (bfsProfiles 5 [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)]).all
      (fun p => p[0]! == 0) = true
```

### `NeighborhoodProfiles.missingSingleParents`

[NeighborhoodProfiles.lean, line 205](../lean/NeighborhoodProfiles.lean#L205)

```lean
theorem missingSingleParents :
    singleParents 5 [(0, 1), (1, 3), (1, 4), (2, 3), (2, 4)] = [0, 3, 4]
```

### `NeighborhoodProfiles.squareIsolateProfiles`

[NeighborhoodProfiles.lean, line 213](../lean/NeighborhoodProfiles.lean#L213)

```lean
theorem squareIsolateProfiles :
    (bfsProfiles 5 [(0, 1), (0, 3), (1, 2), (2, 3)]).all (fun p =>
      (p[4]! == 1 && ((p.take 4).filter (· == -1)).length ≥ 3) ||
      (p[4]! == -1 && ((p.take 4).filter (· == 1)).length ≥ 3)) = true
```

### `NeighborhoodProfiles.squareIsolateSingleParents`

[NeighborhoodProfiles.lean, line 219](../lean/NeighborhoodProfiles.lean#L219)

```lean
theorem squareIsolateSingleParents :
    singleParents 5 [(0, 1), (0, 3), (1, 2), (2, 3)] = [4]
```

### `NeighborhoodProfiles.wheelFarProfiles`

[NeighborhoodProfiles.lean, line 104](../lean/NeighborhoodProfiles.lean#L104)

```lean
theorem wheelFarProfiles :
    ((bfsProfiles 5 wheelEdges).all wheelOrdinary.contains &&
      (bfsProfiles 5 wheelEdges).length == 10) = true
```

### `NeighborhoodProfiles.wheelNearProfiles`

[NeighborhoodProfiles.lean, line 108](../lean/NeighborhoodProfiles.lean#L108)

```lean
theorem wheelNearProfiles :
    let allowed := wheelOrdinary ++ wheelRotations [-1, -1, 0, -1, 0] ++ [[-1, -1, -1, -1, -1, 0]]
    (((offsets 5).filter (possibleSecondLayer 5 wheelEdges)).all allowed.contains &&
      ((offsets 5).filter (possibleSecondLayer 5 wheelEdges)).length == 16) = true
```

### `NeighborhoodProfiles.squareWheelFarProfiles`

[NeighborhoodProfiles.lean, line 129](../lean/NeighborhoodProfiles.lean#L129)

```lean
theorem squareWheelFarProfiles :
    ((bfsProfiles 4 squareWheelEdges).all squareWheelProfiles.contains &&
     (bfsProfiles 4 squareWheelEdges).length == 11) = true
```

### `NeighborhoodProfiles.squareWheelNearProfiles`

[NeighborhoodProfiles.lean, line 133](../lean/NeighborhoodProfiles.lean#L133)

```lean
theorem squareWheelNearProfiles :
    let profiles := (offsets 4).filter (possibleSecondLayer 4 squareWheelEdges)
    (profiles.all squareWheelProfiles.contains && profiles.length == 11) = true
```

### `NeighborhoodProfiles.squareWheelWithExtraNoRimNeighbor`

[NeighborhoodProfiles.lean, line 115](../lean/NeighborhoodProfiles.lean#L115)

```lean
theorem squareWheelWithExtraNoRimNeighbor :
    (((offsets 5).filter (fun p =>
      possibleSecondLayer 5 squareWheelEdges p &&
      squareWheelEdges.all (fun (i, j) => !(p[i]! == -1 && p[j]! == -1)))).all
        (fun p => (List.range 4).all (fun i => p[i]! != -1))) = true
```

## TriangleSurfaceArithmetic

### `TriangleSurfaceArithmetic.residueBases`

[TriangleSurfaceArithmetic.lean, line 34](../lean/TriangleSurfaceArithmetic.lean#L34)

```lean
theorem residueBases :
    gaps.map (fun (a, b, c, d) => a + b + c + d) = List.range' 20 8 ∧
    gaps.all (fun (a, b, c, d) =>
      decide (0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
        cycleGaps a b c d ∧ cycleTriangles a b c d)) = true
```

### `TriangleSurfaceArithmetic.growGaps`

[TriangleSurfaceArithmetic.lean, line 41](../lean/TriangleSurfaceArithmetic.lean#L41)

```lean
theorem growGaps {a b c d : Nat} (h : cycleGaps a b c d) :
    cycleGaps (a + 2) (b + 2) (c + 2) (d + 2)
```

### `TriangleSurfaceArithmetic.growTriangles`

[TriangleSurfaceArithmetic.lean, line 59](../lean/TriangleSurfaceArithmetic.lean#L59)

```lean
theorem growTriangles {a b c d : Nat} (h : cycleTriangles a b c d) :
    cycleTriangles (a + 2) (b + 2) (c + 2) (d + 2)
```

## TriangleDiskPorts

### `TriangleDiskPorts.eight_midpoints`

[TriangleDiskPorts.lean, line 85](../lean/TriangleDiskPorts.lean#L85)

```lean
theorem eight_midpoints :
    (List.range 9).all (fun x => (unresolvedMidpoints 8 (x + 1)).isEmpty) = true
```

### `TriangleDiskPorts.seven_midpoints`

[TriangleDiskPorts.lean, line 97](../lean/TriangleDiskPorts.lean#L97)

```lean
theorem seven_midpoints :
    ((List.range 9).flatMap (fun x => (unresolvedMidpoints 7 (x + 1)).map Prod.fst)).all
      (fun p => pairOfExteriorEdges p ||
        (#[#[1, 2, 2, 1], #[1, 2, 2, 3], #[3, 2, 2, 1]] : Array (Array Nat)).contains p) = true
```

### `TriangleDiskPorts.seven_double_edge_neighbors`

[TriangleDiskPorts.lean, line 109](../lean/TriangleDiskPorts.lean#L109)

```lean
theorem seven_double_edge_neighbors :
    unresolvedNeighbors #[1, 2, 2, 1] #[3, 4, 4, 3] = []
```

### `TriangleDiskPorts.seven_single_edge_neighbors`

[TriangleDiskPorts.lean, line 113](../lean/TriangleDiskPorts.lean#L113)

```lean
theorem seven_single_edge_neighbors :
    unresolvedNeighbors #[1, 2, 2, 3] #[3, 3, 4, 2] = [#[2, 1, 3, 4], #[3, 4, 2, 1]]
```

### `TriangleDiskPorts.seven_external_bridge`

[TriangleDiskPorts.lean, line 117](../lean/TriangleDiskPorts.lean#L117)

```lean
theorem seven_external_bridge :
    hasFour 7 #[1, 2, 2, 3] #[2, 1, 2, 1] = true ∧
    hasFour 7 #[1, 2, 2, 3] #[2, 1, 3, 2] = true ∧
    hasFour 7 #[1, 2, 2, 3] #[3, 2, 2, 1] = true
```

## HeightNormalization

### `HeightNormalization.weak_and_strict_preserved`

[HeightNormalization.lean, line 12](../lean/HeightNormalization.lean#L12)

```lean
theorem weak_and_strict_preserved (a b c shift : Int) (nonnegative : 0 ≤ shift)
    (sum_slack : c < (a - shift) + (b - shift)) :
    (Weak a b c ↔ Weak (a - shift) (b - shift) c) ∧
    (Strict a b c ↔ Strict (a - shift) (b - shift) c)
```

### `HeightNormalization.mixed_side_sum_slack`

[HeightNormalization.lean, line 19](../lean/HeightNormalization.lean#L19)

```lean
theorem mixed_side_sum_slack (a b c : Int)
    (left : 3 ≤ a) (right : 3 ≤ b) (fixed : c ≤ 4) : c < a + b
```

### `HeightNormalization.core_side_sum_slack`

[HeightNormalization.lean, line 23](../lean/HeightNormalization.lean#L23)

```lean
theorem core_side_sum_slack (a b c : Int)
    (left : 2 ≤ a) (right : 2 ≤ b) (fixed : c ≤ 3) : c < a + b
```

### `HeightNormalization.affine_mixed_side_preserved`

[HeightNormalization.lean, line 27](../lean/HeightNormalization.lean#L27)

```lean
theorem affine_mixed_side_preserved (distance height offset shift : Int) :
    distance = height + offset ↔ distance - shift = (height - shift) + offset
```

### `HeightNormalization.height_gap_preserved`

[HeightNormalization.lean, line 31](../lean/HeightNormalization.lean#L31)

```lean
theorem height_gap_preserved (h k shift : Int) :
    k - h = (k - shift) - (h - shift)
```

## TriangleDiskPorts.SixVertices

### `TriangleDiskPorts.SixVertices.profiles`

[TriangleDiskPorts.lean, line 159](../lean/TriangleDiskPorts.lean#L159)

```lean
def profiles (n endDistance height : Nat) : List (Array Nat)
```

### `TriangleDiskPorts.SixVertices.distance_two_neighbors`

[TriangleDiskPorts.lean, line 177](../lean/TriangleDiskPorts.lean#L177)

```lean
theorem distance_two_neighbors : profiles 6 2 1 = []
```

### `TriangleDiskPorts.SixVertices.chord_ears_have_no_external_neighbor`

[TriangleDiskPorts.lean, line 179](../lean/TriangleDiskPorts.lean#L179)

```lean
theorem chord_ears_have_no_external_neighbor :
    (profiles 6 1 1).all (fun p => p[0]! > 0 && p[5]! > 0) = true
```

### `TriangleDiskPorts.SixVertices.chord_unequal_by_one`

[TriangleDiskPorts.lean, line 182](../lean/TriangleDiskPorts.lean#L182)

```lean
theorem chord_unequal_by_one :
    possible 6 1 1 #[1, 0, 1, 1, 1, 2] = false ∧
    possible 6 1 2 #[1, 0, 1, 1, 1, 2] = false ∧
    possible 6 1 1 #[2, 1, 1, 1, 0, 1] = false ∧
    possible 6 1 2 #[2, 1, 1, 1, 0, 1] = false
```

### `TriangleDiskPorts.SixVertices.strip_profiles`

[TriangleDiskPorts.lean, line 188](../lean/TriangleDiskPorts.lean#L188)

```lean
theorem strip_profiles :
    (profiles 6 3 1 ++ profiles 6 3 2).all (fun p =>
      (leftEar :: rightEar :: shared :: leftShoulder ++ rightShoulder).contains p) = true
```

### `TriangleDiskPorts.SixVertices.no_direct_join`

[TriangleDiskPorts.lean, line 197](../lean/TriangleDiskPorts.lean#L197)

```lean
theorem no_direct_join :
    (leftEar :: leftShoulder).all (fun p =>
      (rightEar :: rightShoulder).all (fun q => !canBeAdjacent p q)) = true
```

## TriangleDiskPorts.FiveVertices

### `TriangleDiskPorts.FiveVertices.strip_profiles`

[TriangleDiskPorts.lean, line 221](../lean/TriangleDiskPorts.lean#L221)

```lean
theorem strip_profiles :
    (SixVertices.profiles 5 2 1 ++ SixVertices.profiles 5 2 2).all rows.contains = true
```

### `TriangleDiskPorts.FiveVertices.port_neighbors`

[TriangleDiskPorts.lean, line 265](../lean/TriangleDiskPorts.lean#L265)

```lean
theorem port_neighbors : portOptions = allowedSeeds
```

### `TriangleDiskPorts.FiveVertices.port_extension_restrictions`

[TriangleDiskPorts.lean, line 288](../lean/TriangleDiskPorts.lean#L288)

```lean
theorem port_extension_restrictions :
    allowedSeeds.all (fun (u, v, six) =>
      [2, 3, 4].all fun h =>
        !extensionPossible u v six 1 h && !extensionPossible u v six 5 h &&
        (!extensionPossible u v six 4 h || (u == 3 && v == 10 && six[2]! == 4))) = true
```

### `TriangleDiskPorts.FiveVertices.no_ear_shoulder_edge_at_first_layer`

[TriangleDiskPorts.lean, line 299](../lean/TriangleDiskPorts.lean#L299)

```lean
theorem no_ear_shoulder_edge_at_first_layer :
    allowedSeeds.all (fun (u, v, six) => profileRows.all (fun row =>
      (extensionOptions u v six row 2).all (fun d =>
        (List.range 4).all (fun i =>
          earRail (railOfRow[row]!) == earRail i || d[5 + i]! != 1)))) = true
```

### `TriangleDiskPorts.FiveVertices.no_ear_shoulder_edge_at_higher_layers`

[TriangleDiskPorts.lean, line 319](../lean/TriangleDiskPorts.lean#L319)

```lean
theorem no_ear_shoulder_edge_at_higher_layers :
    allowedSeeds.all (fun (u, v, six) => [2, 3, 4].all (fun h =>
      [0, 1].all (fun shift => profileRows.all (fun a => profileRows.all (fun b =>
        earRail (railOfRow[a]!) == earRail (railOfRow[b]!) ||
        !twoExtensionsCanBeAdjacent u v six a b h (h + shift)))))) = true
```

## TriangleDiskPorts.Diamond

### `TriangleDiskPorts.Diamond.local_profiles`

[TriangleDiskPorts.lean, line 359](../lean/TriangleDiskPorts.lean#L359)

```lean
theorem local_profiles : (boundedRows 1 ++ boundedRows 2).all rows.contains = true
```

### `TriangleDiskPorts.Diamond.two_shoulders_excluded`

[TriangleDiskPorts.lean, line 383](../lean/TriangleDiskPorts.lean#L383)

```lean
theorem two_shoulders_excluded :
    admissibleSeeds #[4, 8, 10] = [] ∧ admissibleSeeds #[5, 8, 10, 11] = []
```

### `TriangleDiskPorts.Diamond.shared_ear_excludes_joint_shoulder`

[TriangleDiskPorts.lean, line 418](../lean/TriangleDiskPorts.lean#L418)

```lean
theorem shared_ear_excludes_joint_shoulder :
    (admissibleSeeds #[4, 8]).all (fun ext => [2, 3, 4].all (fun h =>
      (extensionsFrom #[4, 8] #[0, 1] ext 0 h).isEmpty)) = true
```

### `TriangleDiskPorts.Diamond.distinct_ears_seed`

[TriangleDiskPorts.lean, line 390](../lean/TriangleDiskPorts.lean#L390)

```lean
theorem distinct_ears_seed : admissibleSeeds #[5, 8, 11] = seedEdges
```

### `TriangleDiskPorts.Diamond.distinct_ear_profiles`

[TriangleDiskPorts.lean, line 425](../lean/TriangleDiskPorts.lean#L425)

```lean
theorem distinct_ear_profiles :
    seedEdges.all (fun ext => [2, 3, 4].all (fun h => (List.range 12).all (fun row =>
      rows[row]![2]! != 1 || allowedRows.contains row || (extensions ext row h).isEmpty))) = true
```

### `TriangleDiskPorts.Diamond.no_later_joint_ear_type`

[TriangleDiskPorts.lean, line 441](../lean/TriangleDiskPorts.lean#L441)

```lean
theorem no_later_joint_ear_type :
    seedEdges.all (fun ext =>
      (extensions ext 4 2).isEmpty &&
      [2, 3, 4].all (fun h =>
        !twoPointsPossible ext 5 4 h (h + 1) 1 && !twoPointsPossible ext 11 4 h (h + 1) 1)) = true
```

### `TriangleDiskPorts.Diamond.double_track_start_distance_ne_two`

[TriangleDiskPorts.lean, line 448](../lean/TriangleDiskPorts.lean#L448)

```lean
theorem double_track_start_distance_ne_two :
    seedEdges.all (fun ext =>
      [2, 3, 4].all (fun h => !twoPointsPossible ext 1 7 h h 2)) = true
```

## TriangleDiskPorts.SingleTriangle

### `TriangleDiskPorts.SingleTriangle.possible_seed_patterns`

[TriangleDiskPorts.lean, line 494](../lean/TriangleDiskPorts.lean#L494)

```lean
theorem possible_seed_patterns :
    ((seeds.map sortThree).eraseDups ==
      [#[1, 1, 1], #[1, 1, 2], #[1, 2, 3], #[1, 3, 3], #[2, 3, 3], #[3, 3, 3]]) = true
```

### `TriangleDiskPorts.SingleTriangle.extension_when_two_seed_vertices_are_close`

[TriangleDiskPorts.lean, line 512](../lean/TriangleDiskPorts.lean#L512)

```lean
theorem extension_when_two_seed_vertices_are_close :
    ([#[1, 1, 2], #[1, 2, 3]] : List (Array Nat)).all (fun ext => [2, 3, 4].all (fun h =>
      !extensionPossible ext 0 h && !extensionPossible ext 5 h)) = true
```

### `TriangleDiskPorts.SingleTriangle.separated_third_branch`

[TriangleDiskPorts.lean, line 519](../lean/TriangleDiskPorts.lean#L519)

```lean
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
                SixVertices.strictTriple (seedMetric ext i j) y[i]! y[j]!)))))))) = true
```

### `TriangleDiskPorts.SingleTriangle.distant_seed_at_height_two`

[TriangleDiskPorts.lean, line 535](../lean/TriangleDiskPorts.lean#L535)

```lean
theorem distant_seed_at_height_two :
    (List.range 3).all (fun row =>
      (extensionOptions #[3, 3, 3] row 2).all (fun x =>
        (List.range 3).any (fun i => i != row && x[3 + i]! == 4))) = true
```

## MutualVisibility.SharpSeven

### `MutualVisibility.SharpSeven.gp_upper`

[SharpSeven.lean, line 67](../lean/SharpSeven.lean#L67)

```lean
theorem gp_upper : G.GPAtMostThree connected
```

### `MutualVisibility.SharpSeven.a_general_position_triple`

[SharpSeven.lean, line 72](../lean/SharpSeven.lean#L72)

```lean
theorem a_general_position_triple :
    (0 : V) ≠ 2 ∧ (0 : V) ≠ 6 ∧ (2 : V) ≠ 6 ∧ G.StrictTriple connected 0 2 6
```

### `MutualVisibility.SharpSeven.visible_seven`

[SharpSeven.lean, line 84](../lean/SharpSeven.lean#L84)

```lean
theorem visible_seven : G.HasVisible connected 7
```

### `MutualVisibility.SharpSeven.no_visible_eight`

[SharpSeven.lean, line 102](../lean/SharpSeven.lean#L102)

```lean
theorem no_visible_eight : ¬ G.HasVisible connected 8
```
