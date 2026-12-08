import Std.Tactic

namespace AttachmentWindow

variable {V : Type} (dist : V → V → Nat)

theorem distance_right
    (triangle : ∀ x y z, dist x z ≤ dist x y + dist y z)
    (path : Nat → V) {s : V} {r i m : Nat}
    (hr : r ≤ i) (hi : i ≤ m)
    (attach : dist s (path r) = 1)
    (rightEnd : dist s (path m) = m - r + 1)
    (firstPart : dist (path r) (path i) = i - r)
    (lastPart : dist (path i) (path m) = m - i) :
    dist s (path i) = i - r + 1 := by
  have upper := triangle s (path r) (path i)
  have lower := triangle s (path i) (path m)
  omega

theorem separated_attachments
    {left right gap withinLeft withinRight : Nat}
    (hleft : 0 < withinLeft) (hright : 0 < withinRight)
    (shortLeft : withinLeft ≤ 2) (shortRight : withinRight ≤ 2)
    (order : 0 < left)
    (separation : right = left + gap) :
    (right + 1) - (left - 1) = gap + 2 ∧
    (right + 1) - left + 1 = gap + 2 ∧
    right - (left - 1) + 1 = gap + 2 ∧
    withinLeft < 2 * (gap + 2) ∧ withinRight < 2 * (gap + 2) := by
  omega

theorem strict_triangle_of_equal_cross {gap within : Nat}
    (positive : 0 < within) (short : within ≤ 2) :
    within < (gap + 2) + (gap + 2) ∧
    gap + 2 < within + (gap + 2) ∧
    gap + 2 < (gap + 2) + within := by omega

end AttachmentWindow
