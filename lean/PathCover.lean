import TriangleAnchor

namespace MutualVisibility

theorem double_capacity {k m : Nat} (color : Fin k → Fin m)
    (no_three : ∀ i j l, i ≠ j → i ≠ l → j ≠ l →
      color i = color j → color i = color l → False) : k ≤ 2*m := by
  classical
  have minColor (r : Fin k) : ∃ i : Fin k, color i = color r ∧
      ∀ j : Fin k, color j = color r → i.val ≤ j.val := by
    let P (v : Nat) := ∃ j : Fin k, j.val = v ∧ color j = color r
    obtain ⟨n, ⟨i, hi, same⟩, hm⟩ := Graph.exists_min_nat P ⟨r.val, r, rfl, rfl⟩
    exact ⟨i, same, fun j hj => hi.symm ▸ hm j.val ⟨j, rfl, hj⟩⟩
  let leader (r : Fin k) : Fin k := Classical.choose (minColor r)
  have leader_spec (r : Fin k) := Classical.choose_spec (minColor r)
  have sameLeader (i j : Fin k) (e : color i = color j) : leader i = leader j := by
    have hi : color (leader i) = color i := (leader_spec i).1
    have hj : color (leader j) = color j := (leader_spec j).1
    apply Fin.ext
    exact Nat.le_antisymm ((leader_spec i).2 _ (hj.trans e.symm))
      ((leader_spec j).2 _ (hi.trans e))
  let slot (r : Fin k) : Nat := if r = leader r then 0 else 1
  have slot_le (r : Fin k) : slot r ≤ 1 := by dsimp [slot]; split <;> omega
  let pointer (r : Fin k) : Fin (2*m) :=
    ⟨2*(color r).val + slot r, by have := (color r).isLt; have := slot_le r; omega⟩
  apply fin_injective_le pointer
  intro i j equal
  have vals : 2*(color i).val + slot i = 2*(color j).val + slot j :=
    congrArg (fun n : Fin (2*m) => n.val) equal
  have boundi := slot_le i
  have boundj := slot_le j
  have sameColor : color i = color j := Fin.ext (by omega)
  have slots : slot i = slot j := by omega
  have common := sameLeader i j sameColor
  by_cases hi : i = leader i
  · have hj : j = leader j := by
      dsimp [slot] at slots
      rw [if_pos hi] at slots
      split at slots
      · assumption
      · omega
    exact hi.trans (common.trans hj.symm)
  · apply Classical.byContradiction
    intro different
    have hj : j ≠ leader i := by
      intro eq
      have he : j = leader j := eq.trans common
      dsimp [slot] at slots
      rw [if_neg hi, if_pos he] at slots
      omega
    exact no_three i j (leader i) different hi hj sameColor (leader_spec i).1.symm

namespace Graph

variable {V : Type} (G : Graph V)

theorem at_most_two_single_angle (conn : G.Connected) (gp : G.GPAtMostThree conn)
    {a b c : V} (t : G.Triangle a b c) {S : V → Prop} (vis : G.MutuallyVisible conn S)
    {x y z : V} (hx : G.SingleAngle conn a b c x) (hy : G.SingleAngle conn a b c y)
    (hz : G.SingleAngle conn a b c z) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (mx : S x) (my : S y) (mz : S z) : False := by
  have hxy : G.dist conn a x ≠ G.dist conn a y :=
    fun h => xy (G.single_angle_layer_injective conn gp t.2.2 hx hy h)
  have hxz : G.dist conn a x ≠ G.dist conn a z :=
    fun h => xz (G.single_angle_layer_injective conn gp t.2.2 hx hz h)
  have hyz : G.dist conn a y ≠ G.dist conn a z :=
    fun h => yz (G.single_angle_layer_injective conn gp t.2.2 hy hz h)
  rcases (show
      (G.dist conn a x > G.dist conn a y ∧ G.dist conn a y > G.dist conn a z) ∨
      (G.dist conn a x > G.dist conn a z ∧ G.dist conn a z > G.dist conn a y) ∨
      (G.dist conn a y > G.dist conn a x ∧ G.dist conn a x > G.dist conn a z) ∨
      (G.dist conn a y > G.dist conn a z ∧ G.dist conn a z > G.dist conn a x) ∨
      (G.dist conn a z > G.dist conn a x ∧ G.dist conn a x > G.dist conn a y) ∨
      (G.dist conn a z > G.dist conn a y ∧ G.dist conn a y > G.dist conn a x) by omega)
    with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact G.single_angle_no_three_marked conn gp t vis hx hy hz h₁ h₂ mx my mz
  · exact G.single_angle_no_three_marked conn gp t vis hx hz hy h₁ h₂ mx mz my
  · exact G.single_angle_no_three_marked conn gp t vis hy hx hz h₁ h₂ my mx mz
  · exact G.single_angle_no_three_marked conn gp t vis hy hz hx h₁ h₂ my mz mx
  · exact G.single_angle_no_three_marked conn gp t vis hz hx hy h₁ h₂ mz mx my
  · exact G.single_angle_no_three_marked conn gp t vis hz hy hx h₁ h₂ mz my mx

/-- The case where all marks lie on the three single-angle classes. -/
theorem single_angle_cover_bound (conn : G.Connected) (gp : G.GPAtMostThree conn)
    {a b c : V} (t : G.Triangle a b c) {k : Nat} (f : Fin k → V)
    (hf : ∀ i j, f i = f j → i = j) (vis : G.MutuallyVisible conn (Range f))
    (cover : ∀ i, G.SingleAngle conn a b c (f i) ∨
       G.SingleAngle conn b a c (f i) ∨ G.SingleAngle conn c a b (f i)) : k ≤ 6 := by
  let P (index : Fin 3) (x : V) : Prop := Fin.cases
    (G.SingleAngle conn a b c x)
    (Fin.cases (G.SingleAngle conn b a c x) (fun _ => G.SingleAngle conn c a b x)) index
  have represented (i : Fin k) : ∃ v, P v (f i) := by
    rcases cover i with h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
  let color (i : Fin k) := Classical.choose (represented i)
  have correct (i : Fin k) : P (color i) (f i) := Classical.choose_spec (represented i)
  apply double_capacity color
  intro i j l ij il jl ci cl
  have h (q : Fin 3) (p₁ : P q (f i)) (p₂ : P q (f j)) (p₃ : P q (f l)) : False := by
    have distinct {i j : Fin k} (h : i ≠ j) : f i ≠ f j := fun e => h (hf i j e)
    revert p₁ p₂ p₃
    refine Fin.cases ?_ (fun r => ?_) q
    · intro p₁ p₂ p₃
      exact G.at_most_two_single_angle conn gp t vis p₁ p₂ p₃
        (distinct ij) (distinct il) (distinct jl) ⟨i,rfl⟩ ⟨j,rfl⟩ ⟨l,rfl⟩
    · refine Fin.cases ?_ (fun s => ?_) r
      · intro p₁ p₂ p₃
        exact G.at_most_two_single_angle conn gp ⟨G.symm t.1, t.2.2, t.2.1⟩ vis p₁ p₂ p₃
          (distinct ij) (distinct il) (distinct jl) ⟨i,rfl⟩ ⟨j,rfl⟩ ⟨l,rfl⟩
      · intro p₁ p₂ p₃
        exact G.at_most_two_single_angle conn gp ⟨G.symm t.2.1, G.symm t.2.2, t.1⟩ vis p₁ p₂ p₃
          (distinct ij) (distinct il) (distinct jl) ⟨i,rfl⟩ ⟨j,rfl⟩ ⟨l,rfl⟩
  exact h (color i) (correct i) (ci.symm ▸ correct j) (cl.symm ▸ correct l)

#print axioms single_angle_cover_bound

end Graph
end MutualVisibility
