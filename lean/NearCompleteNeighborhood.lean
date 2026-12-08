import MarkedRouteModel

namespace MutualVisibility.Graph

variable {V : Type} (G : Graph V)

theorem independent_neighbor_triple_spans_two_levels
    (conn : G.Connected) (gp : G.GPAtMostThree conn)
    {v x : V} (far : 3 ≤ G.dist conn v x) (f : Fin 3 → V)
    (inj : ∀ i j, f i = f j → i = j)
    (nbr : ∀ i, G.Adj v (f i)) (ind : ∀ i j, i ≠ j → ¬ G.Adj (f i) (f j)) :
    ∃ i j, G.dist conn (f i) x + 1 = G.dist conn v x ∧
      G.dist conn (f j) x = G.dist conn v x + 1 := by
  have separated {i j : Fin 3} (hij : i ≠ j) :
      G.dist conn (f i) (f j) = 2 :=
    G.common_neighbor_dist_eq_two conn (nbr i) (nbr j) (fun e => hij (inj i j e)) (ind i j hij)
  have middle (i : Fin 3) : G.dist conn (f i) x + 1 ≥ G.dist conn v x ∧
      G.dist conn (f i) x ≤ G.dist conn v x + 1 := by
    have t₁ := G.dist_triangle conn v (f i) x
    have t₂ := G.dist_triangle conn (f i) v x
    rw [(G.dist_eq_one conn).mpr (nbr i)] at t₁
    rw [(G.dist_eq_one conn).mpr (G.symm (nbr i))] at t₂
    omega
  have out (i : Fin 3) : f i ≠ x := by
    intro eq
    have d := G.dist_le conn (Walk.nil x)
    have h := middle i
    rw [eq] at h
    omega
  have nab : (0 : Fin 3) ≠ 1 := by decide
  have nac : (0 : Fin 3) ≠ 2 := by decide
  have nbc : (1 : Fin 3) ≠ 2 := by decide
  have ct := four_point_equality conn gp
    ⟨fun e => nab (inj _ _ e), fun e => nac (inj _ _ e), out 0,
      fun e => nbc (inj _ _ e), out 1, out 2⟩
  have endpoints {i j : Fin 3} (ij : i ≠ j) (h : TightTriple conn (f i) (f j) x) :
      ∃ a b, G.dist conn (f a) x + 1 = G.dist conn v x ∧
        G.dist conn (f b) x = G.dist conn v x + 1 := by
    have q := middle i
    have r := middle j
    unfold TightTriple at h
    rw [separated ij] at h
    rcases h with h | h | h
    · exact ⟨j, i, by omega, by omega⟩
    · exact ⟨i, j, by omega, by omega⟩
    · omega
  rcases ct with inner | left | mid | right
  · unfold TightTriple at inner
    rw [separated nab, separated nac, separated nbc] at inner
    omega
  · exact endpoints nab left
  · exact endpoints nac mid
  · exact endpoints nbc right

/-- A neighborhood inducing K₃,₃ or K₃,₃ with one edge missing forces
eccentricity at most two at its center. -/
theorem eccentricity_of_complete_split (conn : G.Connected) (gp : G.GPAtMostThree conn)
    (v : V) (a b : Fin 3 → V)
    (ainj : ∀ i j, a i = a j → i = j) (binj : ∀ i j, b i = b j → i = j)
    (anbr : ∀ i, G.Adj v (a i)) (bnbr : ∀ i, G.Adj v (b i))
    (aind : ∀ i j, i ≠ j → ¬ G.Adj (a i) (a j))
    (bind : ∀ i j, i ≠ j → ¬ G.Adj (b i) (b j))
    (missing : ∀ i j i' j', ¬ G.Adj (a i) (b j) → ¬ G.Adj (a i') (b j') →
      i = i' ∧ j = j') (x : V) : G.dist conn v x ≤ 2 := by
  apply Nat.le_of_not_gt
  intro far
  obtain ⟨an, af, hand, hafd⟩ :=
    G.independent_neighbor_triple_spans_two_levels conn gp far a ainj anbr aind
  obtain ⟨bn, bf, hbnd, hbfd⟩ :=
    G.independent_neighbor_triple_spans_two_levels conn gp far b binj bnbr bind
  have no₁ : ¬ G.Adj (a an) (b bf) := by
    intro e
    have limited := G.dist_triangle conn (b bf) (a an) x
    rw [(G.dist_eq_one conn).mpr (G.symm e)] at limited
    omega
  have no₂ : ¬ G.Adj (a af) (b bn) := by
    intro e
    have limited := G.dist_triangle conn (a af) (b bn) x
    rw [(G.dist_eq_one conn).mpr e] at limited
    omega
  have same := (missing an bf af bn no₁ no₂).1
  rw [same] at hand
  omega

#print axioms eccentricity_of_complete_split

end MutualVisibility.Graph
