import Std.Tactic

namespace MutualVisibility

structure Graph (V : Type) where
  Adj : V → V → Prop
  symm : ∀ {x y}, Adj x y → Adj y x
  loopless : ∀ x, ¬ Adj x x

namespace Graph

variable {V : Type} (G : Graph V)

inductive Walk : V → V → Nat → Prop where
  | nil (x : V) : Walk x x 0
  | cons {x y z k} : G.Adj x y → Walk y z k → Walk x z (k + 1)

theorem Walk.append {a b c : V} {k l : Nat}
    (p : G.Walk a b k) (q : G.Walk b c l) : G.Walk a c (k + l) := by
  induction p with
  | nil => simpa using q
  | @cons x y z k edge tail ih =>
    have h := Walk.cons edge (ih q)
    rwa [show k + l + 1 = k + 1 + l by omega] at h

theorem Walk.reverse {a b : V} {k : Nat} (p : G.Walk a b k) :
    G.Walk b a k := by
  induction p with
  | nil => exact Walk.nil _
  | cons e _ ih =>
    exact Walk.append G ih (Walk.cons (G.symm e) (Walk.nil _))

theorem Walk.zero {a b : V} (p : G.Walk a b 0) : a = b := by cases p; rfl

theorem Walk.one {a b : V} (p : G.Walk a b 1) : G.Adj a b := by
  cases p with
  | cons h q => cases q; exact h

theorem walk_of_adj {a b : V} (h : G.Adj a b) : G.Walk a b 1 :=
  .cons h (.nil b)

def Connected : Prop := ∀ a b, ∃ k, G.Walk a b k

def IsDistance (a b : V) (d : Nat) : Prop :=
  G.Walk a b d ∧ ∀ k, G.Walk a b k → d ≤ k

theorem exists_min_nat (P : Nat → Prop) (existsP : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m, P m → n ≤ m := by
  classical
  obtain ⟨n, hn⟩ := existsP
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∃ m, m < n ∧ P m
    · obtain ⟨m, hmn, hm⟩ := h
      exact ih m hmn hm
    · exact ⟨n, hn, fun m hm => Nat.le_of_not_gt (fun hmn => h ⟨m, hmn, hm⟩)⟩

theorem exists_distance (conn : G.Connected) (a b : V) :
    ∃ k, G.IsDistance a b k :=
  exists_min_nat (G.Walk a b) (conn a b)

noncomputable def dist (conn : G.Connected) (a b : V) : Nat :=
  Classical.choose (G.exists_distance conn a b)

theorem isDistance_dist (conn : G.Connected) (a b : V) :
    G.IsDistance a b (G.dist conn a b) :=
  Classical.choose_spec (G.exists_distance conn a b)

theorem eq_dist (conn : G.Connected) {a b : V} {k : Nat}
    (hk : G.IsDistance a b k) : G.dist conn a b = k :=
  Nat.le_antisymm ((G.isDistance_dist conn a b).2 k hk.1)
    (hk.2 _ (G.isDistance_dist conn a b).1)

theorem dist_le (conn : G.Connected) {a b : V} {k : Nat} (p : G.Walk a b k) :
    G.dist conn a b ≤ k := (G.isDistance_dist conn a b).2 k p

theorem dist_symm (conn : G.Connected) (a b : V) : G.dist conn a b = G.dist conn b a :=
  Nat.le_antisymm (G.dist_le conn (Walk.reverse G (G.isDistance_dist conn b a).1))
    (G.dist_le conn (Walk.reverse G (G.isDistance_dist conn a b).1))

theorem dist_pos (conn : G.Connected) {a b : V} (h : a ≠ b) :
    0 < G.dist conn a b := by
  have p := (G.isDistance_dist conn a b).1
  apply Nat.pos_of_ne_zero
  intro hn
  have hz : G.dist conn a b = 0 := by omega
  rw [hz] at p
  exact h (Walk.zero G p)

theorem dist_triangle (conn : G.Connected) (a b c : V) :
    G.dist conn a c ≤ G.dist conn a b + G.dist conn b c :=
  G.dist_le conn ((G.isDistance_dist conn a b).1.append G (G.isDistance_dist conn b c).1)

theorem dist_eq_one (conn : G.Connected) {a b : V} : G.dist conn a b = 1 ↔ G.Adj a b := by
  constructor
  · intro h
    have p := (G.isDistance_dist conn a b).1
    rw [h] at p
    exact Walk.one G p
  · intro e
    have hle := G.dist_le conn (G.walk_of_adj e)
    have hn : a ≠ b := fun eq => G.loopless b (eq ▸ e)
    have hp := G.dist_pos conn hn
    omega

theorem common_neighbor_dist_le_two (conn : G.Connected) {r a b : V}
    (ha : G.Adj r a) (hb : G.Adj r b) : G.dist conn a b ≤ 2 :=
  G.dist_le conn (Walk.cons (G.symm ha) (G.walk_of_adj hb))

theorem common_neighbor_dist_eq_two (conn : G.Connected) {r a b : V}
    (ha : G.Adj r a) (hb : G.Adj r b) (ne : a ≠ b) (no : ¬ G.Adj a b) :
    G.dist conn a b = 2 := by
  have h1 := G.common_neighbor_dist_le_two conn ha hb
  have h2 := G.dist_pos conn ne
  have h3 : G.dist conn a b ≠ 1 := fun h => no ((G.dist_eq_one conn).mp h)
  omega

inductive AllowedWalk (P : V → Prop) : V → V → Nat → Prop where
  | nil {x} : P x → AllowedWalk P x x 0
  | cons {x y z k} : P x → G.Adj x y → AllowedWalk P y z k → AllowedWalk P x z (k + 1)

theorem AllowedWalk.map {P Q : V → Prop} (sub : ∀ x, P x → Q x)
    {a b : V} {k : Nat} (p : G.AllowedWalk P a b k) : G.AllowedWalk Q a b k := by
  induction p with
  | nil h => exact .nil (sub _ h)
  | cons h e _ ih => exact .cons (sub _ h) e ih

theorem AllowedWalk.toWalk {P : V → Prop} {a b : V} {k : Nat} (p : G.AllowedWalk P a b k) :
    G.Walk a b k := by
  induction p with
  | nil => exact .nil _
  | cons _ e _ ih => exact .cons e ih

def Sees (conn : G.Connected) (S : V → Prop) (a b : V) : Prop :=
  G.AllowedWalk (fun x => x = a ∨ x = b ∨ ¬ S x) a b (G.dist conn a b)

def MutuallyVisible (conn : G.Connected) (S : V → Prop) : Prop :=
  ∀ a b, S a → S b → a ≠ b → G.Sees conn S a b

theorem sees_antitone (conn : G.Connected) {S T : V → Prop}
    (h : ∀ x, S x → T x) {a b : V} (p : G.Sees conn T a b) : G.Sees conn S a b :=
  p.map G (fun _ hx => hx.imp_right (Or.imp_right (fun ht hs => ht (h _ hs))))

theorem visibility_subset (conn : G.Connected) {S T : V → Prop}
    (h : ∀ x, S x → T x) (hv : G.MutuallyVisible conn T) : G.MutuallyVisible conn S :=
  fun a b ha hb hn => G.sees_antitone conn h (hv a b (h a ha) (h b hb) hn)

def Range {ι : Type} (f : ι → V) : V → Prop := fun x => ∃ i, f i = x

def HasVisible (conn : G.Connected) (k : Nat) : Prop :=
  ∃ f : Fin k → V, (∀ a b, f a = f b → a = b) ∧ G.MutuallyVisible conn (Range f)

theorem visible_mono (conn : G.Connected) {k l : Nat} (h : k ≤ l)
    (hv : G.HasVisible conn l) : G.HasVisible conn k := by
  obtain ⟨f, hf, hvis⟩ := hv
  let incl : Fin k → Fin l := fun x => ⟨x.val, Nat.lt_of_lt_of_le x.isLt h⟩
  exact ⟨fun x => f (incl x), fun a b hab => Fin.ext (congrArg (fun x : Fin l => x.val) (hf _ _ hab)),
    G.visibility_subset conn (fun x ⟨i, hi⟩ => ⟨incl i, hi⟩) hvis⟩

def StrictTriple (conn : G.Connected) (a b c : V) : Prop :=
  G.dist conn a b + G.dist conn b c > G.dist conn a c ∧
  G.dist conn a b + G.dist conn a c > G.dist conn b c ∧
  G.dist conn a c + G.dist conn b c > G.dist conn a b

def FourDistinct (a b c d : V) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

def GPAtMostThree (conn : G.Connected) : Prop :=
  ∀ a b c d, FourDistinct a b c d →
    G.StrictTriple conn a b c → G.StrictTriple conn a b d →
    G.StrictTriple conn a c d → G.StrictTriple conn b c d → False

def Triangle (a b c : V) : Prop := G.Adj a b ∧ G.Adj a c ∧ G.Adj b c

def HasTriangle : Prop := ∃ a b c, G.Triangle a b c

/-- Any two triangles with the same first vertex have equal vertex sets. -/
def IsolatedTriangles : Prop :=
  ∀ a b c x y, G.Triangle a b c → G.Triangle a x y →
    (x = b ∨ x = c) ∧ (y = b ∨ y = c)

def Subcubic : Prop :=
  ∀ r a b c d, G.Adj r a → G.Adj r b → G.Adj r c → G.Adj r d →
    FourDistinct a b c d → False

theorem isolated_no_two_incident_neighbor_edges (isolated : G.IsolatedTriangles)
    {r a b c : V} (ha : G.Adj r a) (hb : G.Adj r b) (hc : G.Adj r c)
    (ab : G.Adj a b) (ac : G.Adj a c) (ne₁ : c ≠ a) (ne₂ : c ≠ b) : False :=
  (isolated r a b a c ⟨ha, hb, ab⟩ ⟨ha, hc, ac⟩).2.elim ne₁ ne₂

theorem strict_of_isolated_neighbors (conn : G.Connected) (isolated : G.IsolatedTriangles)
    {r a b c : V} (ha : G.Adj r a) (hb : G.Adj r b) (hc : G.Adj r c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : G.StrictTriple conn a b c := by
  have p := G.dist_pos conn hab
  have q := G.dist_pos conn hac
  have t := G.dist_pos conn hbc
  have u := G.common_neighbor_dist_le_two conn ha hb
  have v := G.common_neighbor_dist_le_two conn ha hc
  have w := G.common_neighbor_dist_le_two conn hb hc
  have bad₁ : ¬ (G.dist conn a b = 1 ∧ G.dist conn a c = 1) := by
    intro ⟨e, f⟩
    exact G.isolated_no_two_incident_neighbor_edges isolated ha hb hc
      ((G.dist_eq_one conn).mp e) ((G.dist_eq_one conn).mp f) (Ne.symm hac) (Ne.symm hbc)
  have bad₂ : ¬ (G.dist conn a b = 1 ∧ G.dist conn b c = 1) := by
    intro ⟨e, f⟩
    exact G.isolated_no_two_incident_neighbor_edges isolated hb ha hc
      (G.symm ((G.dist_eq_one conn).mp e)) ((G.dist_eq_one conn).mp f) (Ne.symm hbc) (Ne.symm hac)
  have bad₃ : ¬ (G.dist conn a c = 1 ∧ G.dist conn b c = 1) := by
    intro ⟨e, f⟩
    exact G.isolated_no_two_incident_neighbor_edges isolated hc ha hb
      (G.symm ((G.dist_eq_one conn).mp e)) (G.symm ((G.dist_eq_one conn).mp f)) hbc (Ne.symm hab)
  unfold StrictTriple
  omega

theorem subcubic_of_isolated_triangles (conn : G.Connected)
    (gp : G.GPAtMostThree conn) (isolated : G.IsolatedTriangles) : G.Subcubic := by
  intro r a b c d ha hb hc hd distinct
  obtain ⟨ab, ac, ad, bc, bd, cd⟩ := distinct
  exact gp a b c d ⟨ab, ac, ad, bc, bd, cd⟩
    (G.strict_of_isolated_neighbors conn isolated ha hb hc ab ac bc)
    (G.strict_of_isolated_neighbors conn isolated ha hb hd ab ad bd)
    (G.strict_of_isolated_neighbors conn isolated ha hc hd ac ad cd)
    (G.strict_of_isolated_neighbors conn isolated hb hc hd bc bd cd)

end Graph
end MutualVisibility

