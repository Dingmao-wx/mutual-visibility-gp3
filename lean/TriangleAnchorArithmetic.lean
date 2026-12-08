import Std.Tactic

namespace TriangleAnchorArithmetic

def cornerSets : List (List Nat) :=
  [[0], [1], [2], [0, 1], [0, 2], [1, 2]]

def subset (a b : List Nat) : Bool :=
  a.all b.contains

def incomparable (a b : List Nat) : Bool :=
  !(subset a b) && !(subset b a)

def valid (a b c : List Nat) : Bool :=
  ([0, 1, 2] : List Nat).all fun v =>
    ([a, b, c] : List (List Nat)).any (·.contains v) &&
    ([a, b, c] : List (List Nat)).any fun s => !(s.contains v)

def validTriples : List (List Nat × List Nat × List Nat) :=
  cornerSets.flatMap fun a =>
    cornerSets.flatMap fun b =>
      (cornerSets.filter fun c => a != b && a != c && b != c && valid a b c).map
        fun c => (a, b, c)

theorem horizontalTypeCount : validTriples.length = 6 * 14 := by decide

theorem oneTypeIncomparableToBoth :
    validTriples.all (fun (a, b, c) =>
      (incomparable a b && incomparable a c) ||
      (incomparable b a && incomparable b c) ||
      (incomparable c a && incomparable c b)) = true := by
  decide

theorem farStartsContradiction {k l : Nat} (hk : 2 ≤ k) (hl : 2 ≤ l) :
    max (k - l) (l - k) + 2 < k + l := by
  omega

theorem equalCrossStrict {d a b : Nat}
    (hs : 2 ≤ d) (ha : 0 < a ∧ a ≤ 2) (hb : 0 < b ∧ b ≤ 2) :
    d < d + a ∧ a < 2 * d ∧ d < d + b ∧ b < 2 * d := by
  omega

theorem horizontalApexStrict {a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    a + b < (a + 1) + (b + 1) ∧
    a + 1 < (a + b) + (b + 1) ∧ b + 1 < (a + b) + (a + 1) := by
  omega

end TriangleAnchorArithmetic
