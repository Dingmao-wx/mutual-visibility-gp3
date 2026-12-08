import Std.Tactic

namespace BipartiteRailArithmetic

def strictTriangle (a b c : Nat) : Prop :=
  a < b + c ∧ b < a + c ∧ c < a + b

theorem splitStarts {k l d t : Nat}
    (hk : 3 ≤ k) (hl : 3 ≤ l) (hd : d = k + l - 3) (ht : 0 < t ∧ t ≤ 2) :
    strictTriangle (k + 1) d l ∧ strictTriangle d d t ∧ strictTriangle l l t := by
  unfold strictTriangle
  omega

theorem taggedCover (pairs single extra : Nat)
    (hp : pairs ≤ 2) (hs : single ≤ 4) (he : extra ≤ 1) :
    pairs + single + extra ≤ 7 := by
  omega

end BipartiteRailArithmetic
