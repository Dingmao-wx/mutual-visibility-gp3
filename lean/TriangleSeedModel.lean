import MarkedRouteModel
import TriangleDiskPorts
import Prism

namespace MutualVisibility.Graph

open TriangleDiskPorts

private theorem ordered_triple_of_mem {n a b c : Nat}
    (mem : (a,b,c) ∈ FiveVertices.triples n) : a < b ∧ b < c ∧ c < n := by
  simp only [FiveVertices.triples, FiveVertices.pairs, List.mem_flatMap, List.mem_filter,
    List.mem_map, List.mem_range, decide_eq_true_eq, Prod.mk.injEq] at mem
  obtain ⟨⟨i,j⟩, hm, k, ⟨kn,jk⟩, ai,bj,ck⟩ := mem
  obtain ⟨w, _, z, ⟨_, wz⟩, ew,ez⟩ := hm
  change i = a at ai
  change j = b at bj
  change j < k at jk
  omega

variable {V : Type} (G : Graph V)

/-- The finite seed checker accepts the distances of any realized seed in
a graph with general position number at most three. -/
theorem single_triangle_seed_valid (conn : G.Connected) (gp : G.GPAtMostThree conn)
    (f : Fin 6 → V) (inj : ∀ i j, f i = f j → i = j) (ext : Array Nat)
    (distances : ∀ i j : Fin 6, SingleTriangle.seedMetric ext i.val j.val =
      G.dist conn (f i) (f j)) : SingleTriangle.seedValid ext = true := by
  let d := SingleTriangle.seedMetric ext
  have sep {i j : Fin 6} (h : i.val < j.val) : f i ≠ f j := by
    intro equal
    exact (Nat.ne_of_lt h) (congrArg Fin.val (inj i j equal))
  have metric {a b c : Nat} (an : a < 6) (bn : b < 6) (cn : c < 6) :
      gap (d a b) (d a c) ≤ d b c ∧ d b c ≤ d a b + d a c := by
    let a' : Fin 6 := ⟨a,an⟩
    let b' : Fin 6 := ⟨b,bn⟩
    let c' : Fin 6 := ⟨c,cn⟩
    have aa := G.dist_triangle conn (f a') (f b') (f c')
    have bb := G.dist_triangle conn (f a') (f c') (f b')
    have cc := G.dist_triangle conn (f b') (f a') (f c')
    rw [G.dist_symm conn (f c') (f b')] at bb
    rw [G.dist_symm conn (f b') (f a')] at cc
    rw [← distances a' b', ← distances a' c', ← distances b' c'] at aa bb cc
    change d a c ≤ d a b + d b c at aa
    change d a b ≤ d a c + d b c at bb
    change d b c ≤ d a b + d a c at cc
    refine ⟨?_, cc⟩
    rw [gap, Nat.max_def]
    split <;> omega
  have strict (i j k : Fin 6)
      (h : FiveVertices.strictAt d i.val j.val k.val = true) :
      G.StrictTriple conn (f i) (f j) (f k) := by
    unfold FiveVertices.strictAt SixVertices.strictTriple at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
    change d i.val j.val < d i.val k.val + d j.val k.val ∧
      d i.val k.val < d i.val j.val + d j.val k.val ∧
      d j.val k.val < d i.val j.val + d i.val k.val at h
    unfold StrictTriple
    rw [← distances i j, ← distances i k, ← distances j k]
    exact ⟨h.2.1, h.2.2, h.1⟩
  unfold SingleTriangle.seedValid
  simp only [Bool.and_eq_true]
  constructor
  · apply List.all_eq_true.mpr
    rintro ⟨a,b,c⟩ mem
    obtain ⟨ab,bc,cn⟩ := ordered_triple_of_mem mem
    have h := metric (a := a) (b := b) (c := c) (by omega) (by omega) cn
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact h
  · rw [Bool.not_eq_true'] 
    apply Bool.eq_false_iff.mpr
    intro candidate
    obtain ⟨⟨a,b,c⟩, mem, both⟩ := List.any_eq_true.mp candidate
    obtain ⟨ab,bc,cn⟩ := ordered_triple_of_mem mem
    simp only [Bool.and_eq_true] at both
    obtain ⟨e, he, found⟩ := List.any_eq_true.mp both.2
    have en := List.mem_range.mp he
    have h : c < e ∧ FiveVertices.strictAt d a b e = true ∧
        FiveVertices.strictAt d a c e = true ∧ FiveVertices.strictAt d b c e = true := by
      simpa [Bool.and_assoc] using found
    obtain ⟨ce, abe, ace, bce⟩ := h
    let i : Fin 6 := ⟨a,by omega⟩
    let j : Fin 6 := ⟨b,by omega⟩
    let k : Fin 6 := ⟨c,cn⟩
    let l : Fin 6 := ⟨e,en⟩
    exact gp (f i) (f j) (f k) (f l)
      ⟨sep ab,sep (Nat.lt_trans ab bc),sep (by omega : a < e),
        sep bc,sep (Nat.lt_trans bc ce),sep ce⟩
      (strict i j k both.1) (strict i j l abe) (strict i k l ace) (strict j k l bce)

def isolatedTriangleSeedPatterns : List (Array Nat) :=
  [#[1,1,1], #[1,1,2], #[1,2,3], #[1,3,3], #[2,3,3], #[3,3,3]]

private theorem small_seed_enumeration : ∀ a b c : Fin 3,
    SingleTriangle.seedValid #[a.val+1,b.val+1,c.val+1] = true →
    isolatedTriangleSeedPatterns.contains (SingleTriangle.sortThree #[a.val+1,b.val+1,c.val+1]) =
      true := by native_decide

theorem single_triangle_possible_patterns (conn : G.Connected) (gp : G.GPAtMostThree conn)
    (f : Fin 6 → V) (inj : ∀ i j, f i = f j → i = j)
    {a b c : Nat} (boundA : 1 ≤ a ∧ a ≤ 3) (boundB : 1 ≤ b ∧ b ≤ 3)
    (boundC : 1 ≤ c ∧ c ≤ 3)
    (distances : ∀ i j : Fin 6, SingleTriangle.seedMetric #[a,b,c] i.val j.val =
      G.dist conn (f i) (f j)) :
    isolatedTriangleSeedPatterns.contains (SingleTriangle.sortThree #[a,b,c]) = true := by
  have valid := G.single_triangle_seed_valid conn gp f inj #[a,b,c] distances
  let i : Fin 3 := ⟨a-1, by omega⟩
  let j : Fin 3 := ⟨b-1, by omega⟩
  let k : Fin 3 := ⟨c-1, by omega⟩
  have ha : i.val + 1 = a := by dsimp [i]; omega
  have hb : j.val + 1 = b := by dsimp [j]; omega
  have hc : k.val + 1 = c := by dsimp [k]; omega
  have check := small_seed_enumeration i j k
  rw [ha,hb,hc] at check
  exact check valid

theorem single_triangle_111_excludes_eight (conn : G.Connected) (sub : G.Subcubic)
    (f : Fin 6 → V) (inj : ∀ i j, f i = f j → i = j)
    (distances : ∀ i j : Fin 6, SingleTriangle.seedMetric #[1,1,1] i.val j.val =
      G.dist conn (f i) (f j)) : ¬ G.HasVisible conn 8 := by
  have check : ∀ i j : Fin 6, prismAdjacent i j →
      SingleTriangle.seedMetric #[1,1,1] i.val j.val = 1 := by decide
  exact G.prism_excludes_eight conn sub f inj (fun i j h =>
    (G.dist_eq_one conn).mp ((distances i j).symm.trans (check i j h)))

#print axioms single_triangle_seed_valid
#print axioms single_triangle_possible_patterns
#print axioms single_triangle_111_excludes_eight

end MutualVisibility.Graph

