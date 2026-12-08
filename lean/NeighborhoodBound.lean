import MarkedRouteModel
import NeighborhoodEnumeration

namespace MutualVisibility.Neighborhood

open Graph

theorem no_seven_neighbors {V : Type} (G : Graph V) (conn : G.Connected)
    (gp : G.GPAtMostThree conn) (r : V) (f : Fin 7 → V)
    (inj : ∀ i j, f i = f j → i = j) (nbr : ∀ i, G.Adj r (f i)) : False := by
  classical
  let entries (s : Fin 21) : Bool := if ∃ a b : Index, a < b ∧ slot a b = s ∧ G.Adj (f a) (f b)
    then true else false
  let m := pack 21 entries
  have edge {a b : Index} (hab : a < b) : bit m a b = true ↔ G.Adj (f a) (f b) := by
    unfold bit
    rw [testBit_pack]
    change (if ∃ c d : Index, c < d ∧ slot c d = slot a b ∧ G.Adj (f c) (f d)
      then true else false) = true ↔ G.Adj (f a) (f b)
    constructor
    · intro h
      split at h
      · rename_i existsWitness
        obtain ⟨c,d,hcd,hs,he⟩ := existsWitness
        obtain ⟨ac,bd⟩ := slot_injective_on_ordered c d a b hcd hab hs
        simpa [ac,bd] using he
      · contradiction
    · intro e
      rw [if_pos ⟨a,b,hab,rfl,e⟩]
  have distances {a b : Index} (order : a < b) :
      0 < G.dist conn (f a) (f b) ∧ G.dist conn (f a) (f b) ≤ 2 := by
    have ne : f a ≠ f b := fun eq => (Fin.ne_of_lt order) (inj a b eq)
    exact ⟨G.dist_pos conn ne, G.common_neighbor_dist_le_two conn (nbr a) (nbr b)⟩
  have noTriangle {a b c : Index} (hab : a < b) (hbc : b < c) :
      (!(bit m a b && bit m a c && bit m b c)) = true := by
    cases bad : (bit m a b && bit m a c && bit m b c)
    · rfl
    · exfalso
      have all : bit m a b = true ∧ bit m a c = true ∧ bit m b c = true := by
        simpa [Bool.and_assoc] using bad
      have ab := (G.dist_eq_one conn).mpr ((edge hab).mp all.1)
      have ac := (G.dist_eq_one conn).mpr ((edge (Fin.lt_trans hab hbc)).mp all.2.1)
      have bc := (G.dist_eq_one conn).mpr ((edge hbc).mp all.2.2)
      have ra := (G.dist_eq_one conn).mpr (nbr a)
      have rb := (G.dist_eq_one conn).mpr (nbr b)
      have rc := (G.dist_eq_one conn).mpr (nbr c)
      have nei (a : Index) : r ≠ f a := fun e => G.loopless (f a) (e ▸ nbr a)
      have sep {a b : Index} (h : a < b) : f a ≠ f b := fun e => Fin.ne_of_lt h (inj _ _ e)
      apply gp r (f a) (f b) (f c) ⟨nei a, nei b, nei c, sep hab, sep (Fin.lt_trans hab hbc), sep hbc⟩
      all_goals unfold StrictTriple <;> omega
  have witness {a b c : Index} (ab : a < b) (bc : b < c)
      (tight : TightTriple conn (f a) (f b) (f c)) : wedge m a b c = true := by
    have ac := Fin.lt_trans ab bc
    have l := distances ab
    have s := distances ac
    have t := distances bc
    unfold TightTriple at tight
    unfold wedge
    rcases tight with e | e | e
    · rw [(edge ab).mpr ((G.dist_eq_one conn).mp (by omega)),
        (edge bc).mpr ((G.dist_eq_one conn).mp (by omega))]
      simp
    · rw [(edge ab).mpr ((G.dist_eq_one conn).mp (by omega)),
        (edge ac).mpr ((G.dist_eq_one conn).mp (by omega))]
      simp
    · rw [(edge ac).mpr ((G.dist_eq_one conn).mp (by omega)),
        (edge bc).mpr ((G.dist_eq_one conn).mp (by omega))]
      simp
  have valid_m : valid m = true := by
    unfold valid
    simp only [Bool.and_eq_true]
    constructor
    · apply List.all_eq_true.mpr
      rintro ⟨a,b,c⟩ h
      simp only [triples, List.mem_flatMap, List.mem_map, List.mem_filter,
        decide_eq_true_eq, Prod.mk.injEq] at h
      obtain ⟨i, _, j, ⟨_, ij⟩, k, ⟨_, jk⟩, ei, ej, ek⟩ := h
      subst i j k
      exact noTriangle ij jk
    · apply List.all_eq_true.mpr
      rintro ⟨a,b,c,d⟩ h
      simp only [quadruples, List.mem_flatMap, List.mem_map, List.mem_filter,
        decide_eq_true_eq, Prod.mk.injEq] at h
      obtain ⟨i, _, j, ⟨_, ab⟩, k, ⟨_, bc⟩, l, ⟨_, cd⟩, ei, ej, ek, el⟩ := h
      subst i j k l
      have ac := Fin.lt_trans ab bc
      have bd := Fin.lt_trans bc cd
      have ad := Fin.lt_trans ab bd
      have sep {a b : Index} (h : a < b) : f a ≠ f b := fun e => Fin.ne_of_lt h (inj _ _ e)
      have tight := four_point_equality conn gp
        ⟨sep ab, sep ac, sep ad, sep bc, sep bd, sep cd⟩
      rcases tight with hh | hh | hh | hh
      · simp [witness ab bc hh]
      · simp [witness ab bd hh]
      · simp [witness ac cd hh]
      · simp [witness bc cd hh]
  have no := List.all_eq_true.mp masks_excluded m (List.mem_range.mpr (pack_bound 21 entries))
  simp [valid_m] at no

#print axioms no_seven_neighbors

end MutualVisibility.Neighborhood

