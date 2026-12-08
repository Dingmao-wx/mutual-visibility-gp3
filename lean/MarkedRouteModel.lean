import ShortestRoutes

namespace MutualVisibility.Graph

variable {V : Type} {G : Graph V}

theorem Route.walks_at {a b : V} {k : Nat} (p : G.Route a b k)
    (i : Nat) (hi : i < p.vertices.length) :
    G.Walk a p.vertices[i] i ∧ G.Walk p.vertices[i] b (k-i) := by
  induction p generalizing i with
  | nil x =>
    have eq : i = 0 := by simp [vertices] at hi; omega
    subst i
    exact ⟨.nil x, .nil x⟩
  | @cons x y b n edge tail ih =>
    cases i with
    | zero =>
      exact ⟨.nil x, Walk.cons edge tail.toWalk⟩
    | succ i =>
      have ht : i < tail.vertices.length := by simp [vertices] at hi; omega
      obtain ⟨p₁, p₂⟩ := ih i ht
      refine ⟨.cons edge p₁, ?_⟩
      simpa [vertices, Nat.succ_sub_succ_eq_sub] using p₂

theorem Route.distances_at {a b : V} {k : Nat} (p : G.Route a b k)
    (conn : G.Connected) (shortest : G.dist conn a b = k)
    (i : Nat) (hi : i < p.vertices.length) :
    G.dist conn a p.vertices[i] = i ∧ G.dist conn p.vertices[i] b = k-i := by
  obtain ⟨left, right⟩ := p.walks_at i hi
  have leftBound := G.dist_le conn left
  have rightBound := G.dist_le conn right
  have both := G.dist_triangle conn a p.vertices[i] b
  rw [p.length_vertices] at hi
  omega

theorem Route.segment_walk {a b : V} {k : Nat} (p : G.Route a b k)
    {i j : Nat} (hi : i < p.vertices.length) (hj : j < p.vertices.length) (order : i ≤ j) :
    G.Walk p.vertices[i] p.vertices[j] (j-i) := by
  induction p generalizing i j with
  | nil x =>
    have h₁ : i = 0 := by simp [vertices] at hi; omega
    have h₂ : j = 0 := by simp [vertices] at hj; omega
    subst i j
    exact .nil x
  | @cons x y b n edge tail ih =>
    cases i with
    | zero => exact (Route.walks_at (.cons edge tail) j hj).1
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        have h₁ : i < tail.vertices.length := by simp [vertices] at hi; omega
        have h₂ : j < tail.vertices.length := by simp [vertices] at hj; omega
        simpa [vertices, Nat.succ_sub_succ_eq_sub] using ih h₁ h₂ (by omega)

theorem Route.segment_distance {a b : V} {k : Nat} (p : G.Route a b k)
    (conn : G.Connected) (shortest : G.dist conn a b = k)
    {i j : Nat} (hi : i < p.vertices.length) (hj : j < p.vertices.length) (order : i ≤ j) :
    G.dist conn p.vertices[i] p.vertices[j] = j-i := by
  have fromI := (p.distances_at conn shortest i hi).1
  have fromJ := (p.distances_at conn shortest j hj).1
  have upper := G.dist_le conn (p.segment_walk hi hj order)
  have lower := G.dist_triangle conn a p.vertices[i] p.vertices[j]
  omega

def Between (conn : G.Connected) (a b c : V) : Prop :=
  ∃ p : G.Route a c (G.dist conn a c), b ∈ p.vertices

theorem between_iff_distance_add (conn : G.Connected) {a b c : V} :
    Between conn a b c ↔ G.dist conn a b + G.dist conn b c = G.dist conn a c := by
  constructor
  · rintro ⟨p, hb⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
    obtain ⟨left, right⟩ := p.distances_at conn rfl i hi
    rw [p.length_vertices] at hi
    omega
  · intro eq
    obtain ⟨left⟩ := (G.isDistance_dist conn a b).1.existsRoute
    obtain ⟨right⟩ := (G.isDistance_dist conn b c).1.existsRoute
    have eq' : G.dist conn b c + G.dist conn a b = G.dist conn a c := by omega
    refine ⟨eq' ▸ left.join right, ?_⟩
    rw [Route.vertices_reindex]
    exact left.mem_join_right right right.start_mem

def TightTriple (conn : G.Connected) (a b c : V) : Prop :=
  G.dist conn a b + G.dist conn b c = G.dist conn a c ∨
  G.dist conn a b + G.dist conn a c = G.dist conn b c ∨
  G.dist conn a c + G.dist conn b c = G.dist conn a b

theorem tight_of_not_strict (conn : G.Connected) {a b c : V}
    (h : ¬ G.StrictTriple conn a b c) : TightTriple conn a b c := by
  have t₁ := G.dist_triangle conn a b c
  have t₂ := G.dist_triangle conn b a c
  have t₃ := G.dist_triangle conn a c b
  rw [G.dist_symm conn b a] at t₂
  rw [G.dist_symm conn c b] at t₃
  unfold StrictTriple at h
  unfold TightTriple
  omega

theorem four_point_equality (conn : G.Connected) (gp : G.GPAtMostThree conn)
    {a b c d : V} (ne : FourDistinct a b c d) :
    TightTriple conn a b c ∨ TightTriple conn a b d ∨
      TightTriple conn a c d ∨ TightTriple conn b c d := by
  apply Classical.byContradiction
  intro h
  have strict {a b c : V} (h : ¬ TightTriple conn a b c) : G.StrictTriple conn a b c :=
    Classical.byContradiction (fun bad => h (tight_of_not_strict conn bad))
  apply gp a b c d ne
  · exact strict (fun hh => h (Or.inl hh))
  · exact strict (fun hh => h (Or.inr (Or.inl hh)))
  · exact strict (fun hh => h (Or.inr (Or.inr (Or.inl hh))))
  · exact strict (fun hh => h (Or.inr (Or.inr (Or.inr hh))))

/-- Geometric existence and bounds for the auxiliary vertices in the
bounded marked-diameter model, including the distances along each route. -/
theorem marked_route_profile (conn : G.Connected) {n D : Nat} (f : Fin n → V)
    (vis : G.MutuallyVisible conn (Range f))
    (diam : ∀ i j, G.dist conn (f i) (f j) ≤ D)
    {a b : Fin n} (ne : f a ≠ f b) :
    ∃ p : G.Route (f a) (f b) (G.dist conn (f a) (f b)),
      (∀ i (hi : i < p.vertices.length),
        0 < i → i < G.dist conn (f a) (f b) → ∀ j : Fin n,
        1 ≤ G.dist conn p.vertices[i] (f j) ∧
          G.dist conn p.vertices[i] (f j) ≤ D + min i (G.dist conn (f a) (f b) - i)) ∧
      (∀ i j (hi : i < p.vertices.length) (hj : j < p.vertices.length), i ≤ j →
        G.dist conn p.vertices[i] p.vertices[j] = j-i) := by
  obtain ⟨p, allowed⟩ := (vis (f a) (f b) ⟨a,rfl⟩ ⟨b,rfl⟩ ne).existsRoute
  refine ⟨p, ?_, fun _ _ hi hj h => p.segment_distance conn rfl hi hj h⟩
  intro i hi lo high j
  obtain ⟨di, dj⟩ := p.distances_at conn rfl i hi
  have t₁ := G.dist_triangle conn p.vertices[i] (f a) (f j)
  have t₂ := G.dist_triangle conn p.vertices[i] (f b) (f j)
  rw [G.dist_symm conn p.vertices[i] (f a), di] at t₁
  rw [dj] at t₂
  have u₁ := diam a j
  have u₂ := diam b j
  have positive : 0 < G.dist conn p.vertices[i] (f j) := by
    apply G.dist_pos conn
    intro eq
    have h := allowed p.vertices[i] (List.getElem_mem hi)
    rw [eq] at h di dj
    have zero (x : V) : G.dist conn x x = 0 := Nat.eq_zero_of_le_zero (G.dist_le conn (Walk.nil x))
    rcases h with e | e | unmarked
    · rw [e, zero] at di
      omega
    · rw [e, zero] at dj
      omega
    · exact unmarked ⟨j, rfl⟩
  constructor
  · omega
  · simp only [Nat.min_def]
    split <;> omega

#print axioms marked_route_profile
#print axioms four_point_equality
#print axioms between_iff_distance_add

end MutualVisibility.Graph
