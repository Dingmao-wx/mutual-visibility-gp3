import VisibilityGraph

namespace MutualVisibility

theorem fin_injective_le {n m : Nat} (f : Fin n → Fin m)
    (injective : ∀ a b, f a = f b → a = b) : n ≤ m := by
  induction n generalizing m with
  | zero => omega
  | succ n ih =>
    cases m with
    | zero => exact Fin.elim0 (f 0)
    | succ m =>
      let omitted := (f 0).val
      have hne (x : Fin n) : (f x.succ).val ≠ omitted := by
        intro eq
        have hz := injective x.succ 0 (Fin.ext eq)
        have hx := congrArg (fun x : Fin (n+1) => x.val) hz
        simp at hx
      let g : Fin n → Fin m := fun x =>
        ⟨if (f x.succ).val < omitted then (f x.succ).val else (f x.succ).val - 1, by
          have h := (f x.succ).isLt
          have ho := (f 0).isLt
          have hn := hne x
          dsimp [omitted] at *
          split <;> omega⟩
      have g_inj (x y : Fin n) (eq : g x = g y) : x = y := by
        apply Fin.succ_inj.mp
        apply injective
        apply Fin.ext
        have hx := hne x
        have hy := hne y
        have hxy := congrArg (fun x : Fin m => x.val) eq
        change (if (f x.succ).val < omitted then (f x.succ).val else (f x.succ).val - 1) =
          (if (f y.succ).val < omitted then (f y.succ).val else (f y.succ).val - 1) at hxy
        split at hxy <;> split at hxy <;> omega
      have := ih g g_inj
      omega

theorem fin_injective_surjective {n : Nat} (f : Fin n → Fin n)
    (injective : ∀ a b, f a = f b → a = b) (x : Fin n) : ∃ i, f i = x := by
  classical
  apply Classical.byContradiction
  intro missing
  let g : Fin (n + 1) → Fin n := Fin.cases x f
  have g_inj (a b : Fin (n+1)) (eq : g a = g b) : a = b := by
    revert eq
    refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b
    · intro _
      rfl
    · intro h
      exact False.elim (missing ⟨b, h.symm⟩)
    · intro h
      exact False.elim (missing ⟨a, h⟩)
    · intro h
      exact congrArg Fin.succ (injective a b h)
  have := fin_injective_le g g_inj
  omega

def Counterexample (n : Nat) : Prop :=
  ∃ (G : Graph (Fin n)) (conn : G.Connected), G.GPAtMostThree conn ∧ G.HasVisible conn 8

def MinimalOrder (n : Nat) : Prop := ∀ m, m < n → ¬ Counterexample m

theorem minimal_counterexample (h : ∃ n, Counterexample n) :
    ∃ n, Counterexample n ∧ MinimalOrder n := by
  obtain ⟨n, hn, hmin⟩ := Graph.exists_min_nat Counterexample h
  exact ⟨n, hn, fun m hlt hm => Nat.not_le_of_lt hlt (hmin m hm)⟩

theorem order_ge_eight {n : Nat} (h : Counterexample n) : 8 ≤ n := by
  obtain ⟨_, _, _, f, hf, _⟩ := h
  exact fin_injective_le f hf

/-- Once a triangle is known to exist and all triangles are isolated, it suffices
to rule out eight marked vertices in the subcubic case. -/
theorem no_eight_of_isolated {n : Nat} (G : Graph (Fin n)) (conn : G.Connected)
    (gp : G.GPAtMostThree conn) (tri : G.HasTriangle) (isolated : G.IsolatedTriangles)
    (subcubic_case : G.Subcubic → G.HasTriangle → G.IsolatedTriangles → ¬ G.HasVisible conn 8) :
    ¬ G.HasVisible conn 8 :=
  subcubic_case (G.subcubic_of_isolated_triangles conn gp isolated) tri isolated

namespace Graph

inductive TriangleReach {V : Type} (G : Graph V) : V → V → Prop where
  | refl (x : V) : TriangleReach G x x
  | next {x y z : V} : TriangleReach G x y → (∃ w, G.Triangle y z w) → TriangleReach G x z

def TriangleComponentsAtMostThree {V : Type} (G : Graph V) : Prop :=
  ∀ a b c d, FourDistinct a b c d → TriangleReach G a b →
    TriangleReach G a c → TriangleReach G a d → False

theorem isolated_of_small_triangle_components {V : Type} (G : Graph V)
    (bound : G.TriangleComponentsAtMostThree) : G.IsolatedTriangles := by
  classical
  intro a b c x y abc axy
  have reached {b c : V} (t : G.Triangle a b c) :
      TriangleReach G a b := .next (.refl a) ⟨c, t⟩
  have reachedC {b c : V} (t : G.Triangle a b c) :
      TriangleReach G a c := reached ⟨t.2.1, t.1, G.symm t.2.2⟩
  have ab : a ≠ b := fun eq => G.loopless b (eq ▸ abc.1)
  have ac : a ≠ c := fun eq => G.loopless c (eq ▸ abc.2.1)
  have bc : b ≠ c := fun eq => G.loopless c (eq ▸ abc.2.2)
  have aux {z : V} (az : G.Adj a z) (r : TriangleReach G a z) : z = b ∨ z = c := by
    by_cases h₁ : z = b
    · exact Or.inl h₁
    by_cases h₂ : z = c
    · exact Or.inr h₂
    have nez : a ≠ z := fun eq => G.loopless z (eq ▸ az)
    exact False.elim (bound a b c z ⟨ab, ac, nez, bc, Ne.symm h₁, Ne.symm h₂⟩
      (reached abc) (reachedC abc) r)
  exact ⟨aux axy.1 (reached axy), aux axy.2.1 (reachedC axy)⟩

end Graph

/-- Explicit interfaces for the three graph-specific parts of the manuscript proof. -/
structure ReductionHypotheses : Prop where
  triangle : ∀ n (G : Graph (Fin n)) (conn : G.Connected),
    G.GPAtMostThree conn → G.HasVisible conn 8 → G.HasTriangle
  small_components : ∀ n (G : Graph (Fin n)) (conn : G.Connected),
    MinimalOrder n → G.GPAtMostThree conn → G.HasVisible conn 8 → G.TriangleComponentsAtMostThree
  subcubic_case : ∀ n (G : Graph (Fin n)) (conn : G.Connected),
    G.GPAtMostThree conn → G.Subcubic → G.HasTriangle → G.IsolatedTriangles →
      ¬ G.HasVisible conn 8

theorem assemble (h : ReductionHypotheses) (n : Nat) (G : Graph (Fin n)) (conn : G.Connected)
    (gp : G.GPAtMostThree conn) : ¬ G.HasVisible conn 8 := by
  intro hv
  obtain ⟨m, ⟨H, hc, hg, hm⟩, hmin⟩ := minimal_counterexample ⟨n, G, conn, gp, hv⟩
  exact no_eight_of_isolated H hc hg (h.triangle m H hc hg hm)
    (H.isolated_of_small_triangle_components (h.small_components m H hc hmin hg hm)) (h.subcubic_case m H hc hg) hm

theorem assemble_cardinality (h : ReductionHypotheses) {n k : Nat} (G : Graph (Fin n))
    (conn : G.Connected) (gp : G.GPAtMostThree conn) (visible : G.HasVisible conn k) : k ≤ 7 := by
  apply Nat.le_of_not_gt
  intro more
  exact assemble h n G conn gp (G.visible_mono conn more visible)

#print axioms assemble_cardinality
#print axioms assemble
#print axioms minimal_counterexample

end MutualVisibility

