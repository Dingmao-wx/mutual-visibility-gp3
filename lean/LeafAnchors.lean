import Std.Tactic

namespace LeafAnchors

theorem outside_interval_distance {d p q : Nat}
    (firstBound : p ≤ d) (secondBound : q ≤ d)
    (someEquality : d = p ∨ d = q) :
    d = max p q := by
  rcases someEquality with equality | equality
  · subst d; exact (Nat.max_eq_left secondBound).symm
  · subst d; exact (Nat.max_eq_right firstBound).symm

theorem three_branch_distances_strict {a b : Nat}
    (positiveA : 0 < a) (positiveB : 0 < b) :
    a + b > max a b ∧ a + max a b > b ∧ b + max a b > a := by
  by_cases order : a ≤ b
  · rw [Nat.max_eq_right order]; omega
  · rw [Nat.max_eq_left (by omega : b ≤ a)]; omega

theorem two_anchors_forced {x y r delta : Int}
    (p : x = r) (q : y = r + delta)
    (d : delta > 0) (branch : r > 0) :
    x + y > 0 ∧ y > x := by omega

#print axioms outside_interval_distance
#print axioms three_branch_distances_strict

end LeafAnchors
