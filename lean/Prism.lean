import Assembly

namespace MutualVisibility.Graph

variable {V : Type} (G : Graph V)

theorem all_of_closed (conn : G.Connected) {S : V → Prop} (start : ∃ x, S x)
    (closed : ∀ x y, S x → G.Adj x y → S y) : ∀ x, S x := by
  have propagates {x y : V} {k : Nat} (p : G.Walk x y k) (hx : S x) : S y := by
    induction p with
    | nil => exact hx
    | cons edge _ ih => exact ih (closed _ _ hx edge)
  intro x
  obtain ⟨a, ha⟩ := start
  obtain ⟨k, p⟩ := conn a x
  exact propagates p ha

theorem exhaust_neighbors_of_subcubic (sub : G.Subcubic) {r a b c x : V}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ea : G.Adj r a) (eb : G.Adj r b) (ec : G.Adj r c) (ex : G.Adj r x) :
    x = a ∨ x = b ∨ x = c := by
  classical
  by_cases ha : x = a
  · exact Or.inl ha
  by_cases hb : x = b
  · exact Or.inr (Or.inl hb)
  by_cases hc : x = c
  · exact Or.inr (Or.inr hc)
  exact False.elim (sub r a b c x ea eb ec ex ⟨ab, ac, Ne.symm ha, bc, Ne.symm hb, Ne.symm hc⟩)

def prismAdjacent (i j : Fin 6) : Prop :=
  (i.val / 3 = j.val / 3 ∧ i ≠ j) ∨
  (i.val / 3 ≠ j.val / 3 ∧ i.val % 3 = j.val % 3)

instance (i j : Fin 6) : Decidable (prismAdjacent i j) := by
  unfold prismAdjacent
  infer_instance

def prismNeighbor (i : Fin 6) (k : Fin 3) : Fin 6 :=
  if k = 0 then ⟨(i.val / 3) * 3 + (i.val + 1) % 3, by have := i.isLt; omega⟩
  else if k = 1 then ⟨(i.val / 3) * 3 + (i.val + 2) % 3, by have := i.isLt; omega⟩
  else ⟨(i.val + 3) % 6, by omega⟩

theorem neighbors_in_prism : ∀ i k, prismAdjacent i (prismNeighbor i k) := by decide
theorem prism_neighbors_distinct : ∀ i k l, k ≠ l → prismNeighbor i k ≠ prismNeighbor i l := by
  decide

/-- The isolated-triangle seed with all three external distances equal to one
is a triangular prism, and three incident edges at each seed exhaust its component. -/
theorem prism_excludes_eight (conn : G.Connected) (sub : G.Subcubic)
    (f : Fin 6 → V) (inj : ∀ i j, f i = f j → i = j)
    (edges : ∀ i j, prismAdjacent i j → G.Adj (f i) (f j)) :
    ¬ G.HasVisible conn 8 := by
  have connectedImage : ∀ x, Range f x := by
    refine G.all_of_closed conn ⟨f 0, 0, rfl⟩ ?_
    intro a x ha ax
    obtain ⟨i, rfl⟩ := ha
    have different {a b : Fin 3} (h : a ≠ b) :
        f (prismNeighbor i a) ≠ f (prismNeighbor i b) :=
      fun eq => prism_neighbors_distinct i a b h (inj _ _ eq)
    have e (k : Fin 3) := edges i (prismNeighbor i k) (neighbors_in_prism i k)
    rcases G.exhaust_neighbors_of_subcubic sub
      (different (a := 0) (b := 1) (by decide))
      (different (a := 0) (b := 2) (by decide))
      (different (a := 1) (b := 2) (by decide)) (e 0) (e 1) (e 2) ax with h | h | h
    · exact ⟨prismNeighbor i 0, h.symm⟩
    · exact ⟨prismNeighbor i 1, h.symm⟩
    · exact ⟨prismNeighbor i 2, h.symm⟩
  intro ⟨mark, mark_inj, _⟩
  let tag (i : Fin 8) := Classical.choose (connectedImage (mark i))
  have equalMark (i : Fin 8) : f (tag i) = mark i := Classical.choose_spec (connectedImage (mark i))
  have tagInj (i j : Fin 8) (h : tag i = tag j) : i = j :=
    mark_inj i j ((equalMark i).symm.trans ((congrArg f h).trans (equalMark j)))
  have := fin_injective_le tag tagInj
  omega

#print axioms prism_excludes_eight

end MutualVisibility.Graph
