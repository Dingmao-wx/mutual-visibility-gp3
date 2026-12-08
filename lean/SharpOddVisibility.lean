import Std.Tactic

namespace SharpOddVisibility

abbrev Vertex := Fin 7

def vertices : List Vertex := List.finRange 7

def edges : List (Vertex × Vertex) :=
  [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4), (0, 5), (5, 6), (1, 6)]

def adjacent (a b : Vertex) : Bool :=
  edges.contains (a, b) || edges.contains (b, a)

def reachableWithin (allowed : Vertex → Bool) (start : Vertex) : Nat → Vertex → Bool
  | 0, endVertex => allowed endVertex && start == endVertex
  | steps + 1, endVertex =>
      reachableWithin allowed start steps endVertex ||
        (allowed endVertex && vertices.any fun prior =>
          adjacent prior endVertex && reachableWithin allowed start steps prior)

inductive WalkWithin (allowed : Vertex → Bool) (start : Vertex) : Nat → Vertex → Prop
  | startHere : allowed start = true → WalkWithin allowed start 0 start
  | increaseBudget : WalkWithin allowed start steps target →
      WalkWithin allowed start (steps + 1) target
  | takeEdge : WalkWithin allowed start steps prior → adjacent prior target = true →
      allowed target = true → WalkWithin allowed start (steps + 1) target

theorem reachableWithin_spec (allowed : Vertex → Bool) (start : Vertex)
    (steps : Nat) (target : Vertex) :
    reachableWithin allowed start steps target = true ↔ WalkWithin allowed start steps target := by
  induction steps generalizing target with
  | zero =>
    simp only [reachableWithin, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨ok, rfl⟩
      exact .startHere ok
    · intro walk
      cases walk with
      | startHere ok => exact ⟨ok, rfl⟩
  | succ steps ih =>
    simp only [reachableWithin, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true]
    constructor
    · rintro (shorter | ⟨ok, prior, _, edge, initialWalk⟩)
      · exact .increaseBudget ((ih target).mp shorter)
      · exact .takeEdge ((ih prior).mp initialWalk) edge ok
    · intro walk
      cases walk with
      | increaseBudget initialWalk => exact Or.inl ((ih target).mpr initialWalk)
      | takeEdge initialWalk edge ok =>
        have allVertices : ∀ x : Vertex, x ∈ vertices := by decide
        exact Or.inr ⟨ok, _, allVertices _, edge, (ih _).mpr initialWalk⟩

def distance (allowed : Vertex → Bool) (a b : Vertex) : Nat :=
  ((List.range 7).find? fun steps => reachableWithin allowed a steps b).getD 7

def dist : Vertex → Vertex → Nat := distance (fun _ => true)

def strict (a b c : Vertex) : Bool :=
  let ab := dist a b
  let ac := dist a c
  let bc := dist b c
  ab < ac + bc && ac < ab + bc && bc < ab + ac

def visible (marks : List Vertex) (a b : Vertex) : Bool :=
  distance (fun w => w == a || w == b || !marks.contains w) a b == dist a b

def pairs : List (Vertex × Vertex) :=
  vertices.flatMap fun a => (vertices.filter (a < ·)).map fun b => (a, b)

def triples : List (Vertex × Vertex × Vertex) :=
  pairs.flatMap fun (a, b) => (vertices.filter (b < ·)).map fun c => (a, b, c)

theorem connected_check :
    pairs.all (fun (a, b) => dist a b < 7) = true := by native_decide

theorem triangle_free_check :
    triples.all (fun (a, b, c) => !(adjacent a b && adjacent b c && adjacent a c)) =
      true := by native_decide

theorem odd_cycle_check :
    (adjacent 0 1 && adjacent 1 2 && adjacent 2 3 && adjacent 3 4 && adjacent 4 0) =
      true := by native_decide

theorem gp_three_check : strict 0 2 4 = true := by native_decide

theorem no_gp_four_check :
    triples.all (fun (a, b, c) =>
      (vertices.filter (c < ·)).all (fun d =>
        !(strict a b c && strict a b d && strict a c d && strict b c d))) =
      true := by native_decide

theorem visible_four_check :
    let marks : List Vertex := [2, 4, 5, 6]
    (pairs.filter (fun (a, b) => marks.contains a && marks.contains b)).all
      (fun (a, b) => visible marks a b) = true := by native_decide

theorem no_visible_five_check :
    triples.all (fun (a, b, c) =>
      (pairs.filter (fun (d, _) => c < d)).all (fun (d, e) =>
        let marks := [a, b, c, d, e]
        !(pairs.filter (fun (x, y) => marks.contains x && marks.contains y)).all
          (fun (x, y) => visible marks x y))) = true := by native_decide

end SharpOddVisibility
