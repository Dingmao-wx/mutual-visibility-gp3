import Std.Tactic

namespace BipartiteCycleArithmetic

theorem square_rectangle {height : Nat} (positive : 2 ≤ height) :
    2 < height + height ∧ height < 2 + height := by
  omega

theorem threshold_pairwise {first second : Nat} (firstPositive : 0 < first)
    (secondPositive : 0 < second) :
    first - second + 2 < first + second + 2 ∧
      second - first + 2 < first + second + 2 := by
  omega

theorem opposite_columns {first second dist : Nat}
    (options : dist = first - second ∨ dist = second - first ∨ dist = first + second + 2)
    (lower : max (first - second) (second - first) + 2 ≤ dist) :
    dist = first + second + 2 := by
  have leftBound := Nat.le_max_left (first - second) (second - first)
  have rightBound := Nat.le_max_right (first - second) (second - first)
  omega

theorem even_shift_not_start {radius : Nat} (radiusBound : 3 ≤ radius) :
    (1 ≠ 0 ∧ 1 ≠ radius - 1) ∧ (radius ≠ 0 ∧ radius ≠ radius - 1) := by
  omega

theorem first_rung_rectangle {radius height first second : Nat}
    (radiusBound : 3 ≤ radius) (heightBound : 2 ≤ height)
    (firstBound : height + radius - 3 ≤ first ∧ first ≤ height + radius - 2)
    (secondBound : height + radius - 3 ≤ second ∧ second ≤ height + radius - 2) :
    3 < first + second ∧ first < 3 + second ∧ second < 3 + first := by
  omega

#print axioms square_rectangle
#print axioms threshold_pairwise
#print axioms opposite_columns
#print axioms even_shift_not_start
#print axioms first_rung_rectangle

end BipartiteCycleArithmetic
