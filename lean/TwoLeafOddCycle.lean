import Std.Tactic

namespace TwoLeafOddCycle

theorem strip_triangle {gap same cross₁ cross₂ : Nat}
    (span : 2 ≤ gap)
    (sameBounds : 2 ≤ same ∧ same ≤ 3)
    (firstBounds : gap ≤ cross₁ ∧ cross₁ ≤ gap + 1)
    (secondBounds : gap ≤ cross₂ ∧ cross₂ ≤ gap + 1) :
    same < cross₁ + cross₂ ∧ cross₁ < same + cross₂ ∧ cross₂ < same + cross₁ := by
  omega

theorem saturation_intermediate {left middle right step span : Int}
    (leftBound : middle - left ≤ step)
    (rightBound : right - middle ≤ span - step)
    (total : right - left = span) :
    middle = left + step := by
  omega

theorem odd_cycle_antipode_not_covered {radius separation : Nat}
    (closer : separation < radius) :
    2 * radius + 1 - (separation + 1) ≥ separation + 1 ∧
    separation < separation + 1 ∧
    radius - (radius - separation) = separation := by
  omega

theorem odd_cycle_not_isometric_in_two_coordinates {radius : Nat}
    (triangleFree : 2 ≤ radius) :
    4 < 2 * radius + 1 := by
  omega

theorem saturated_sign_count {radius count : Nat}
    (balance : count ≤ 2 * radius + 1 - count) : count ≤ radius := by
  omega

theorem equal_excess_intermediate {left right middle target f g : Int}
    (leftBound : f - left ≤ middle)
    (rightBound : right - f ≤ right - left - middle)
    (otherLeftBound : target - left - g ≤ middle)
    (otherRightBound : g - (target - right) ≤ right - left - middle) :
    f = left + middle ∧ f + g = target := by
  omega

theorem two_replacements_strict {radius between : Nat}
    (cycleRadius : 2 ≤ radius) (betweenBounds : 1 ≤ between ∧ between ≤ radius) :
    between < radius + radius ∧ radius < between + radius ∧
      1 < radius + radius ∧ radius < 1 + radius := by
  omega

theorem parallel_pairs_strict {gap : Nat} (layerGap : 2 ≤ gap) :
    2 < gap + gap ∧ gap < 2 + gap := by
  omega

theorem even_cycle_replacements_strict {radius between : Nat}
    (cycleRadius : 3 ≤ radius) (betweenBounds : 1 ≤ between ∧ between ≤ radius) :
    between < (radius - 1) + (radius - 1) ∧ radius - 1 < between + (radius - 1) ∧
      2 < (radius - 1) + (radius - 1) ∧ radius - 1 < 2 + (radius - 1) := by
  omega

#print axioms strip_triangle
#print axioms saturation_intermediate
#print axioms odd_cycle_antipode_not_covered
#print axioms saturated_sign_count
#print axioms equal_excess_intermediate
#print axioms two_replacements_strict
#print axioms parallel_pairs_strict
#print axioms even_cycle_replacements_strict

end TwoLeafOddCycle
