import Assembly

namespace MutualVisibility.SharpSeven

abbrev V := Fin 8

def part (x : V) : Nat := if x.val < 2 then 0 else if x.val < 5 then 1 else 2

def adj (x y : V) : Prop :=
  part x ≠ part y ∧ ¬ (x = 2 ∧ y = 5) ∧ ¬ (x = 5 ∧ y = 2)

instance (x y : V) : Decidable (adj x y) := by unfold adj; infer_instance

def G : Graph V where
  Adj := adj
  symm := by decide
  loopless := by decide

def d (x y : V) : Nat := if x = y then 0 else if adj x y then 1 else 2

def intermediate (a b : V) : V := if a = 1 ∨ b = 1 then 2 else 1

theorem two_hop : ∀ a b : V, a ≠ b → ¬ adj a b →
    adj a (intermediate a b) ∧ adj (intermediate a b) b := by decide

theorem valid_distance (a b : V) : G.IsDistance a b (d a b) := by
  by_cases h : a = b
  · subst b
    rw [show d a a = 0 by simp [d]]
    exact ⟨.nil _, fun _ _ => Nat.zero_le _⟩
  · by_cases e : adj a b
    · rw [show d a b = 1 by simp [d, h, e]]
      refine ⟨G.walk_of_adj e, fun k p => ?_⟩
      cases k with
      | zero => exact False.elim (h (p.zero G))
      | succ => omega
    · rw [show d a b = 2 by simp [d, h, e]]
      obtain ⟨ac, cb⟩ := two_hop a b h e
      refine ⟨.cons ac (G.walk_of_adj cb), fun k p => ?_⟩
      cases k with
      | zero => exact False.elim (h (p.zero G))
      | succ k =>
        cases k with
        | zero => exact False.elim (e (p.one G))
        | succ => omega

theorem connected : G.Connected :=
  fun a b => ⟨d a b, (valid_distance a b).1⟩

theorem distance (a b : V) : G.dist connected a b = d a b :=
  G.eq_dist connected (valid_distance a b)

def strict (a b c : V) : Prop :=
  d a b + d b c > d a c ∧ d a b + d a c > d b c ∧ d a c + d b c > d a b

instance (a b c : V) : Decidable (strict a b c) := by unfold strict; infer_instance

instance (a b c e : V) : Decidable (Graph.FourDistinct a b c e) := by
  unfold Graph.FourDistinct
  infer_instance

theorem no_general_position_quad :
    ∀ a b c e : V, Graph.FourDistinct a b c e →
      strict a b c → strict a b e → strict a c e → strict b c e → False := by
  native_decide

theorem gp_upper : G.GPAtMostThree connected := by
  unfold Graph.GPAtMostThree Graph.StrictTriple
  simp only [distance]
  exact no_general_position_quad

theorem a_general_position_triple :
    (0 : V) ≠ 2 ∧ (0 : V) ≠ 6 ∧ (2 : V) ≠ 6 ∧ G.StrictTriple connected 0 2 6 := by
  simp only [Graph.StrictTriple, distance]
  decide

def mark (i : Fin 7) : V := if i.val = 0 then 0 else i.succ

theorem mark_inj : ∀ i j, mark i = mark j → i = j := by decide
theorem bypass_unmarked : ∀ i, mark i ≠ 1 := by decide
theorem bypass_edges : ∀ i j, i ≠ j → ¬ adj (mark i) (mark j) →
    adj (mark i) 1 ∧ adj 1 (mark j) := by decide

theorem visible_seven : G.HasVisible connected 7 := by
  refine ⟨mark, mark_inj, ?_⟩
  intro a b ha hb hn
  obtain ⟨i, rfl⟩ := ha
  obtain ⟨j, rfl⟩ := hb
  have hij : i ≠ j := fun eq => hn (congrArg mark eq)
  unfold Graph.Sees
  rw [distance]
  by_cases adjac : adj (mark i) (mark j)
  · rw [show d (mark i) (mark j) = 1 by simp [d, hn, adjac]]
    exact .cons (Or.inl rfl) adjac (.nil (Or.inr (Or.inl rfl)))
  · rw [show d (mark i) (mark j) = 2 by simp [d, hn, adjac]]
    obtain ⟨hi, hj⟩ := bypass_edges i j hij adjac
    have no : ¬ Graph.Range mark 1 := fun ⟨k, hk⟩ => bypass_unmarked k hk
    exact .cons (Or.inl rfl) hi (.cons (Or.inr (Or.inr no)) hj (.nil (Or.inr (Or.inl rfl))))

theorem edge_not_present : ¬ adj (0 : V) 1 := by decide

theorem no_visible_eight : ¬ G.HasVisible connected 8 := by
  rintro ⟨f, hinj, hvisible⟩
  have complete : ∀ x : V, Graph.Range f x := fin_injective_surjective f hinj
  have h := hvisible 0 1 (complete 0) (complete 1) (by decide)
  unfold Graph.Sees at h
  rw [distance, show d (0 : V) 1 = 2 by decide] at h
  cases h with
  | cons _ ac tail =>
    cases tail with
    | cons allowed cb last =>
      cases last
      rcases allowed with eq | eq | missing
      · rw [eq] at ac
        exact G.loopless 0 ac
      · rw [eq] at cb
        exact G.loopless 1 cb
      · exact missing (complete _)

#print axioms gp_upper
#print axioms a_general_position_triple
#print axioms visible_seven
#print axioms no_visible_eight

end MutualVisibility.SharpSeven
