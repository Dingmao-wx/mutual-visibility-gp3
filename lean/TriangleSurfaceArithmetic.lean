import Std.Tactic

namespace TriangleSurfaceArithmetic

def halfUp (n : Nat) : Nat := (n + 1) / 2

def strictTriangle (x y z : Nat) : Prop :=
  x < y + z ∧ y < x + z ∧ z < x + y

def cycleGaps (a b c d : Nat) : Prop :=
  2 * a < a + b + c + d ∧ 2 * b < a + b + c + d ∧
  2 * c < a + b + c + d ∧ 2 * d < a + b + c + d

def cycleTriangles (a b c d : Nat) : Prop :=
  let x := halfUp (min (a + b) (c + d))
  let y := halfUp (min (b + c) (d + a))
  strictTriangle (halfUp a) (halfUp b) x ∧
  strictTriangle (halfUp b) (halfUp c) y ∧
  strictTriangle (halfUp c) (halfUp d) x ∧
  strictTriangle (halfUp d) (halfUp a) y

instance (a b c d : Nat) : Decidable (cycleGaps a b c d) := by
  unfold cycleGaps
  infer_instance

instance (a b c d : Nat) : Decidable (cycleTriangles a b c d) := by
  simp only [cycleTriangles, strictTriangle]
  infer_instance

def gaps : List (Nat × Nat × Nat × Nat) :=
  [(5, 5, 5, 5), (5, 5, 5, 6), (5, 5, 5, 7), (5, 5, 5, 8),
   (5, 5, 7, 7), (5, 7, 6, 7), (5, 7, 7, 7), (5, 7, 8, 7)]

theorem residueBases :
    gaps.map (fun (a, b, c, d) => a + b + c + d) = List.range' 20 8 ∧
    gaps.all (fun (a, b, c, d) =>
      decide (0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
        cycleGaps a b c d ∧ cycleTriangles a b c d)) = true := by
  decide

theorem growGaps {a b c d : Nat} (h : cycleGaps a b c d) :
    cycleGaps (a + 2) (b + 2) (c + 2) (d + 2) := by
  simp only [cycleGaps] at *
  omega

private theorem halfAddTwo (n : Nat) : halfUp (n + 2) = halfUp n + 1 := by
  unfold halfUp
  omega

private theorem halfAddFour (n : Nat) : halfUp (n + 4) = halfUp n + 2 := by
  unfold halfUp
  omega

private theorem minGrow (a b c d : Nat) :
    min (a + 2 + (b + 2)) (c + 2 + (d + 2)) = min (a + b) (c + d) + 4 := by
  simp only [Nat.min_def]
  split <;> split <;> omega

theorem growTriangles {a b c d : Nat} (h : cycleTriangles a b c d) :
    cycleTriangles (a + 2) (b + 2) (c + 2) (d + 2) := by
  simp only [cycleTriangles, minGrow, halfAddTwo, halfAddFour, strictTriangle] at *
  omega

theorem curvatureIdentity {vertices edges faces boundary : Int}
    (h : 3 * faces = 2 * edges - boundary) :
    6 * (vertices - edges + faces) = 6 * vertices - 2 * edges - 2 * boundary := by
  omega

theorem dualBranchBound {terminal branching degreeFour degreeFive : Nat}
    (curvature : 2 * terminal + 2 * degreeFour + degreeFive ≤ 6)
    (degreeSum : branching + 2 = terminal + 2 * (degreeFour + degreeFive)) :
    terminal + branching ≤ 10 := by
  omega

end TriangleSurfaceArithmetic
