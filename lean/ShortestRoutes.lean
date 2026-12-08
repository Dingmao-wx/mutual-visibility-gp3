import Assembly

namespace MutualVisibility
namespace Graph

variable {V : Type} {G : Graph V}

inductive Route : V → V → Nat → Type where
  | nil (x : V) : Route x x 0
  | cons {x y z k} : G.Adj x y → Route y z k → Route x z (k+1)

def Route.vertices {a b : V} {k : Nat} (p : G.Route a b k) : List V :=
  match p with
  | .nil x => [x]
  | @Route.cons _ _ x _ _ _ _ q => x :: q.vertices

theorem Route.length_vertices {a b : V} {k : Nat} (p : G.Route a b k) :
    p.vertices.length = k+1 := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [vertices, ih, Nat.add_assoc]

theorem Route.start_mem {a b : V} {k : Nat} (p : G.Route a b k) : a ∈ p.vertices := by
  cases p <;> simp [vertices]

theorem Route.end_mem {a b : V} {k : Nat} (p : G.Route a b k) : b ∈ p.vertices := by
  induction p with
  | nil => simp [vertices]
  | cons _ _ ih => simp [vertices, ih]

theorem Route.toWalk {a b : V} {k : Nat} (p : G.Route a b k) : G.Walk a b k := by
  induction p with
  | nil => exact .nil _
  | cons e _ ih => exact .cons e ih

def Route.join {a b c : V} {k l : Nat} (p : G.Route a b k) (q : G.Route b c l) :
    G.Route a c (l + k) :=
  match p with
  | .nil _ => q
  | .cons e tail => .cons e (tail.join q)

theorem Route.mem_join_right {a b c x : V} {k l : Nat} (p : G.Route a b k) (q : G.Route b c l)
    (h : x ∈ q.vertices) : x ∈ (p.join q).vertices := by
  induction p with
  | nil => exact h
  | cons e _ ih => exact List.mem_cons_of_mem _ (ih q h)

theorem Route.vertices_reindex {a b : V} {k l : Nat} (p : G.Route a b k) (h : k = l) :
    (h ▸ p : G.Route a b l).vertices = p.vertices := by
  cases h
  rfl

theorem Walk.existsRoute {a b : V} {k : Nat} (p : G.Walk a b k) : Nonempty (G.Route a b k) := by
  induction p with
  | nil => exact ⟨.nil _⟩
  | cons edge _ ih =>
    obtain ⟨q⟩ := ih
    exact ⟨.cons edge q⟩

theorem Route.suffix_walk {a b x : V} {k : Nat} (p : G.Route a b k)
    (mem : x ∈ p.vertices) : ∃ j, j ≤ k ∧ G.Walk x b j := by
  induction p with
  | nil a =>
    have he : x = a := by simpa [vertices] using mem
    subst x
    exact ⟨0, Nat.le_refl _, .nil _⟩
  | @cons a y b k e q ih =>
    rcases List.mem_cons.mp mem with eq | h
    · subst x
      exact ⟨k+1, Nat.le_refl _, (Route.cons e q).toWalk⟩
    · obtain ⟨j, hj, pw⟩ := ih h
      exact ⟨j, Nat.le_trans hj (Nat.le_succ k), pw⟩

theorem Route.nodup_of_shortest {a b : V} {k : Nat} (p : G.Route a b k)
    (shortest : G.IsDistance a b k) : p.vertices.Nodup := by
  induction p with
  | nil => simp [vertices]
  | @cons a y b k e q ih =>
    apply List.nodup_cons.mpr
    constructor
    · intro mem
      obtain ⟨j, hj, pw⟩ := q.suffix_walk mem
      have hm := shortest.2 _ pw
      omega
    · apply ih
      refine ⟨q.toWalk, ?_⟩
      intro l r
      have hm := shortest.2 _ (Walk.cons e r)
      omega

theorem AllowedWalk.existsRoute {P : V → Prop} {a b : V} {k : Nat}
    (p : G.AllowedWalk P a b k) : ∃ r : G.Route a b k, ∀ x ∈ r.vertices, P x := by
  induction p with
  | @nil x hx =>
    refine ⟨.nil x, fun t ht => ?_⟩
    have eq : t = x := by simpa [Route.vertices] using ht
    exact eq ▸ hx
  | @cons a y b k ha edge _ ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨.cons edge r, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with eq | hin
    · exact eq ▸ ha
    · exact hr x hin

end Graph

theorem list_nodup_append {V : Type} {a b : List V}
    (ha : a.Nodup) (hb : b.Nodup) (disjoint : ∀ x, x ∈ a → x ∈ b → False) :
    (a ++ b).Nodup := by
  rw [List.Nodup, List.pairwise_append]
  exact ⟨ha, hb, fun x hx y hy eq => disjoint x hx (eq.symm ▸ hy)⟩

theorem list_nodup_of_injective {V : Type} {k : Nat} (f : Fin k → V)
    (hf : ∀ i j, f i = f j → i = j) : (List.ofFn f).Nodup := by
  rw [List.Nodup, List.pairwise_iff_getElem]
  intro i j hi hj hlt h
  rw [List.getElem_ofFn, List.getElem_ofFn] at h
  have eq := congrArg (fun t : Fin k => t.val) (hf _ _ h)
  simp at eq
  omega

theorem list_nodup_length {n : Nat} (l : List (Fin n)) (no : l.Nodup) : l.length ≤ n := by
  apply fin_injective_le (fun i : Fin l.length => l[i.val])
  intro i j eq
  apply Fin.ext
  apply List.getElem?_inj i.isLt no
  rw [List.getElem?_eq_getElem i.isLt, List.getElem?_eq_getElem j.isLt, eq]

theorem avoiding_distance_le_order {n k : Nat} (G : Graph (Fin n)) (conn : G.Connected)
    {f : Fin k → Fin n} (hf : ∀ i j, f i = f j → i = j) {a b : Fin n}
    (ne : a ≠ b) (seen : G.Sees conn (Graph.Range f) a b) :
    k + (G.dist conn a b - 1) ≤ n := by
  obtain ⟨p, allowed⟩ := seen.existsRoute
  let inside := (p.vertices.erase a).erase b
  have no := p.nodup_of_shortest (G.isDistance_dist conn a b)
  have hstart := p.start_mem
  have hend := (List.mem_erase_of_ne (Ne.symm ne)).mpr p.end_mem
  have len : inside.length = G.dist conn a b - 1 := by
    dsimp [inside]
    rw [List.length_erase_of_mem hend, List.length_erase_of_mem hstart, p.length_vertices]
    omega
  have unseen (v : Fin n) (mem : v ∈ inside) : ¬ Graph.Range f v := by
    have left := List.mem_of_mem_erase mem
    have all := List.mem_of_mem_erase left
    have na : v ≠ a := by
      rw [no.erase_eq_filter] at left
      simpa using (List.mem_filter.mp left).2
    have nb : v ≠ b := by
      change v ∈ (p.vertices.erase a).erase b at mem
      rw [(no.erase a).erase_eq_filter] at mem
      simpa using (List.mem_filter.mp mem).2
    rcases allowed v all with e | e | h
    · exact False.elim (na e)
    · exact False.elim (nb e)
    · exact h
  have unionNo := list_nodup_append (list_nodup_of_injective f hf) ((no.erase a).erase b)
    (fun x hr hi => unseen x hi (List.mem_ofFn.mp hr))
  have count := list_nodup_length _ unionNo
  rwa [List.length_append, List.length_ofFn, len] at count

theorem order_ge_twelve_of_distant_marks {n : Nat} (G : Graph (Fin n)) (conn : G.Connected)
    {f : Fin 8 → Fin n} (hf : ∀ i j, f i = f j → i = j)
    (hv : G.MutuallyVisible conn (Graph.Range f)) {i j : Fin 8} (hij : i ≠ j)
    (far : 5 ≤ G.dist conn (f i) (f j)) : 12 ≤ n := by
  have ne : f i ≠ f j := fun eq => hij (hf _ _ eq)
  have count := avoiding_distance_le_order G conn hf ne
    (hv (f i) (f j) ⟨i, rfl⟩ ⟨j, rfl⟩ ne)
  omega

theorem no_eight_at_order_at_most_eight {n : Nat} (G : Graph (Fin n)) (conn : G.Connected)
    (gp : G.GPAtMostThree conn) (size : n ≤ 8) : ¬ G.HasVisible conn 8 := by
  rintro ⟨f, inj, visible⟩
  have ne {i j : Fin 8} (h : i ≠ j) : f i ≠ f j := fun eq => h (inj _ _ eq)
  have complete {i j : Fin 8} (h : i ≠ j) : G.dist conn (f i) (f j) = 1 := by
    have pos := G.dist_pos conn (ne h)
    have count := avoiding_distance_le_order G conn inj (ne h)
      (visible (f i) (f j) ⟨i,rfl⟩ ⟨j,rfl⟩ (ne h))
    omega
  have strict {i j k : Fin 8} (a : i ≠ j) (b : i ≠ k) (c : j ≠ k) :
      G.StrictTriple conn (f i) (f j) (f k) := by
    unfold Graph.StrictTriple
    rw [complete a, complete b, complete c]
    decide
  exact gp (f 0) (f 1) (f 2) (f 3)
    ⟨ne (by decide),ne (by decide),ne (by decide),ne (by decide),ne (by decide),ne (by decide)⟩
    (strict (by decide) (by decide) (by decide)) (strict (by decide) (by decide) (by decide))
    (strict (by decide) (by decide) (by decide)) (strict (by decide) (by decide) (by decide))

#print axioms avoiding_distance_le_order
#print axioms no_eight_at_order_at_most_eight

end MutualVisibility

