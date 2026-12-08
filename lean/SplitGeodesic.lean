import Std.Tactic

namespace SplitGeodesic

variable {V : Type} (dist : V → V → Nat)

def Noncollinear (u v w : V) : Prop :=
  dist u v + dist v w > dist u w ∧
  dist u v + dist u w > dist v w ∧
  dist u w + dist v w > dist u v

theorem cross_eq
    (triangle : ∀ x y z, dist x z ≤ dist x y + dist y z)
    {a x c y e : V}
    (straight : dist a e = dist a x + dist x c + dist c y + dist y e) :
    dist x y = dist x c + dist c y := by
  have hx := triangle a x e
  have hy := triangle x y e
  have hc := triangle x c y
  omega

theorem split_quadruple
    (symm : ∀ x y, dist x y = dist y x)
    (triangle : ∀ x y z, dist x z ≤ dist x y + dist y z)
    {a e c b b' d d' : V} {p q : Nat}
    (bp : dist b c = p) (bp' : dist b' c = p)
    (dq : dist c d = q) (dq' : dist c d' = q)
    (ba : dist a b = dist a b')
    (de : dist d e = dist d' e)
    (straight : dist a e = dist a b + p + q + dist d e)
    (hbb : 0 < dist b b') (hdd : 0 < dist d d') :
    Noncollinear dist b b' d ∧ Noncollinear dist b b' d' ∧
    Noncollinear dist b d d' ∧ Noncollinear dist b' d d' := by
  have left : dist b b' ≤ 2 * p := by
    have h := triangle b c b'
    rw [symm c b', bp, bp'] at h
    omega
  have right : dist d d' ≤ 2 * q := by
    have h := triangle d c d'
    rw [symm d c, dq, dq'] at h
    omega
  have cross₁ : dist b d = p + q := by
    rw [← bp, ← dq]
    apply cross_eq dist triangle (a := a) (e := e)
    omega
  have cross₂ : dist b' d = p + q := by
    rw [← bp', ← dq]
    apply cross_eq dist triangle (a := a) (e := e)
    omega
  have cross₃ : dist b d' = p + q := by
    rw [← bp, ← dq']
    apply cross_eq dist triangle (a := a) (e := e)
    omega
  have cross₄ : dist b' d' = p + q := by
    rw [← bp', ← dq']
    apply cross_eq dist triangle (a := a) (e := e)
    omega
  simp only [Noncollinear, cross₁, cross₂, cross₃, cross₄]
  omega

end SplitGeodesic
