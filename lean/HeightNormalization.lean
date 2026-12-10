import Std.Tactic

namespace HeightNormalization

/-- The weak and strict triangle tests on three side lengths. -/
def Weak (a b c : Int) : Prop := a ≤ b + c ∧ b ≤ a + c ∧ c ≤ a + b

def Strict (a b c : Int) : Prop := a < b + c ∧ b < a + c ∧ c < a + b

/-- Lowering the two mixed sides leaves their difference unchanged. When
their lowered sum exceeds the fixed side, the sum comparison is unchanged. -/
theorem weak_and_strict_preserved (a b c shift : Int) (nonnegative : 0 ≤ shift)
    (sum_slack : c < (a - shift) + (b - shift)) :
    (Weak a b c ↔ Weak (a - shift) (b - shift) c) ∧
    (Strict a b c ↔ Strict (a - shift) (b - shift) c) := by
  unfold Weak Strict
  constructor <;> omega

theorem mixed_side_sum_slack (a b c : Int)
    (left : 3 ≤ a) (right : 3 ≤ b) (fixed : c ≤ 4) : c < a + b := by
  omega

theorem core_side_sum_slack (a b c : Int)
    (left : 2 ≤ a) (right : 2 ≤ b) (fixed : c ≤ 3) : c < a + b := by
  omega

theorem affine_mixed_side_preserved (distance height offset shift : Int) :
    distance = height + offset ↔ distance - shift = (height - shift) + offset := by
  omega

theorem height_gap_preserved (h k shift : Int) :
    k - h = (k - shift) - (h - shift) := by
  omega

#print axioms weak_and_strict_preserved
#print axioms mixed_side_sum_slack
#print axioms core_side_sum_slack
#print axioms affine_mixed_side_preserved
#print axioms height_gap_preserved

end HeightNormalization
