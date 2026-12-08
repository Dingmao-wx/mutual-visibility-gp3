import ShortestRoutes

namespace MutualVisibility
namespace Graph

variable {V : Type} (G : Graph V)

theorem edge_lipschitz (conn : G.Connected) {x y : V} (e : G.Adj x y) (a : V) :
    G.dist conn x a ≤ G.dist conn y a + 1 := by
  have h := G.dist_triangle conn x y a
  rw [(G.dist_eq_one conn).mpr e] at h
  omega

theorem exists_predecessor (conn : G.Connected) {x a : V} (ne : x ≠ a) :
    ∃ y, G.Adj x y ∧ G.dist conn y a + 1 = G.dist conn x a := by
  have h := G.dist_pos conn ne
  obtain ⟨l, hl⟩ : ∃ l, G.dist conn x a = l+1 := ⟨G.dist conn x a - 1, by omega⟩
  have p := (G.isDistance_dist conn x a).1
  rw [hl] at p
  cases p with
  | cons e tail =>
    refine ⟨_, e, ?_⟩
    have ht := G.dist_le conn tail
    have he := G.edge_lipschitz conn e a
    omega

theorem triangle_no_equidistant_fourth (conn : G.Connected) (gp : G.GPAtMostThree conn)
    {a b c x : V} (triangle : G.Triangle a b c) (hne : x ≠ a)
    (hab : G.dist conn x a = G.dist conn x b)
    (hac : G.dist conn x a = G.dist conn x c) : False := by
  obtain ⟨ab, ac, bc⟩ := triangle
  have pa := G.dist_pos conn hne
  have eab := (G.dist_eq_one conn).mpr ab
  have eac := (G.dist_eq_one conn).mpr ac
  have ebc := (G.dist_eq_one conn).mpr bc
  have xnb : x ≠ b := by
    intro e
    subst x
    have h := G.dist_le conn (Walk.nil b)
    omega
  have xnc : x ≠ c := by
    intro e
    subst x
    have h := G.dist_le conn (Walk.nil c)
    omega
  have abne : a ≠ b := fun e => G.loopless b (e ▸ ab)
  have acne : a ≠ c := fun e => G.loopless c (e ▸ ac)
  have bcne : b ≠ c := fun e => G.loopless c (e ▸ bc)
  apply gp a b c x ⟨abne, acne, Ne.symm hne, bcne, Ne.symm xnb, Ne.symm xnc⟩
  all_goals
    unfold StrictTriple
    try rw [G.dist_symm conn a x, G.dist_symm conn b x]
    try rw [G.dist_symm conn a x, G.dist_symm conn c x]
    try rw [G.dist_symm conn b x, G.dist_symm conn c x]
    omega

theorem equal_anchor_pair (conn : G.Connected) (gp : G.GPAtMostThree conn)
    {b c x y : V} (bc : G.Adj b c) (ne : x ≠ y)
    {r s : Nat} (rp : 0 < r) (sp : 0 < s)
    (bx : G.dist conn b x = r) (cx : G.dist conn c x = r)
    (by' : G.dist conn b y = s) (cy : G.dist conn c y = s) :
    G.dist conn x y + r = s ∨ G.dist conn x y + s = r ∨ G.dist conn x y = r+s := by
  have ones := (G.dist_eq_one conn).mpr bc
  have pos := G.dist_pos conn ne
  have bne : b ≠ c := fun e => G.loopless c (e ▸ bc)
  have nz {a d : V} (h : 0 < G.dist conn a d) : a ≠ d := by
    intro e
    subst d
    have h := G.dist_le conn (Walk.nil a)
    omega
  have hxyb := G.dist_triangle conn b x y
  have hxby := G.dist_triangle conn x b y
  have hbyx := G.dist_triangle conn b y x
  rw [G.dist_symm conn x b] at hxby
  rw [G.dist_symm conn y x] at hbyx
  apply Classical.byContradiction
  intro no
  apply gp b c x y ⟨bne, nz (bx ▸ rp), nz (by' ▸ sp), nz (cx ▸ rp), nz (cy ▸ sp), ne⟩
  all_goals unfold StrictTriple <;> omega

/-- The uniquely nearest corner is a, including a itself at height zero. -/
def SingleAngle (conn : G.Connected) (a b c x : V) : Prop :=
  G.dist conn b x = G.dist conn a x + 1 ∧ G.dist conn c x = G.dist conn a x + 1

theorem single_angle_distance (conn : G.Connected) (gp : G.GPAtMostThree conn)
    {a b c x y : V} (e : G.Adj b c)
    (hx : G.SingleAngle conn a b c x) (hy : G.SingleAngle conn a b c y)
    (hxy : x ≠ y) : G.dist conn x y + G.dist conn a x = G.dist conn a y ∨
      G.dist conn x y + G.dist conn a y = G.dist conn a x := by
  obtain ⟨bx, cx⟩ := hx
  obtain ⟨by', cy⟩ := hy
  have h := G.equal_anchor_pair conn gp e hxy (by omega) (by omega) bx cx by' cy
  have tri := G.dist_triangle conn x a y
  rw [G.dist_symm conn x a] at tri
  omega

theorem single_angle_layer_injective (conn : G.Connected) (gp : G.GPAtMostThree conn)
    {a b c x y : V} (edge : G.Adj b c)
    (hx : G.SingleAngle conn a b c x) (hy : G.SingleAngle conn a b c y)
    (same : G.dist conn a x = G.dist conn a y) : x = y := by
  apply Classical.byContradiction
  intro hn
  have h := G.single_angle_distance conn gp edge hx hy hn
  have hp := G.dist_pos conn hn
  omega

theorem predecessor_stays_single_angle (conn : G.Connected) {a b c x y : V}
    (t : G.Triangle a b c) (s : G.SingleAngle conn a b c x)
    (e : G.Adj x y) (h : G.dist conn a y + 1 = G.dist conn a x) :
    G.SingleAngle conn a b c y := by
  have lb := G.edge_lipschitz conn e b
  have lc := G.edge_lipschitz conn e c
  rw [G.dist_symm conn x b, G.dist_symm conn y b] at lb
  rw [G.dist_symm conn x c, G.dist_symm conn y c] at lc
  have ub := G.dist_triangle conn b a y
  have uc := G.dist_triangle conn c a y
  rw [(G.dist_eq_one conn).mpr (G.symm t.1)] at ub
  rw [(G.dist_eq_one conn).mpr (G.symm t.2.1)] at uc
  unfold SingleAngle at *
  omega

theorem single_angle_routes_unique (conn : G.Connected) (gp : G.GPAtMostThree conn)
    {a b c : V} (t : G.Triangle a b c) {x y : V} (hx : G.SingleAngle conn a b c x)
    {l : Nat} (height : G.dist conn a x = G.dist conn a y + l)
    (p q : G.Route x y l) : p = q := by
  induction l generalizing x with
  | zero => cases p; cases q; rfl
  | succ l ih =>
    cases p with
    | cons ep pt =>
      cases q with
      | cons eq qt =>
        rename_i v w
        have vp : G.dist conn a v = G.dist conn a y + l := by
          have lo := G.edge_lipschitz conn ep a
          have hi := G.dist_triangle conn a y v
          have route := G.dist_le conn pt.toWalk
          rw [G.dist_symm conn x a, G.dist_symm conn v a] at lo
          rw [G.dist_symm conn y v] at hi
          omega
        have wp : G.dist conn a w = G.dist conn a y + l := by
          have lo := G.edge_lipschitz conn eq a
          have hi := G.dist_triangle conn a y w
          have route := G.dist_le conn qt.toWalk
          rw [G.dist_symm conn x a, G.dist_symm conn w a] at lo
          rw [G.dist_symm conn y w] at hi
          omega
        have sv := G.predecessor_stays_single_angle conn t hx ep (by omega)
        have sw := G.predecessor_stays_single_angle conn t hx eq (by omega)
        have vw := G.single_angle_layer_injective conn gp t.2.2 sv sw (by omega)
        subst w
        have pq := ih sv vp pt qt
        cases pq
        rfl

theorem single_angle_root_routes_unique (conn : G.Connected) (gp : G.GPAtMostThree conn)
    {a b c : V} (t : G.Triangle a b c) {x : V} (hx : G.SingleAngle conn a b c x)
    (p q : G.Route x a (G.dist conn x a)) : p = q := by
  have h := G.dist_le conn (Walk.nil a)
  have e := G.dist_symm conn a x
  exact G.single_angle_routes_unique conn gp t hx (by omega) p q

theorem single_angle_no_three_marked (conn : G.Connected) (gp : G.GPAtMostThree conn)
    {a b c : V} (t : G.Triangle a b c) {S : V → Prop} (vis : G.MutuallyVisible conn S)
    {x y z : V} (hx : G.SingleAngle conn a b c x) (hy : G.SingleAngle conn a b c y)
    (hz : G.SingleAngle conn a b c z)
    (hxy : G.dist conn a y < G.dist conn a x) (hyz : G.dist conn a z < G.dist conn a y)
    (mx : S x) (my : S y) (mz : S z) : False := by
  have nxy : x ≠ y := fun e => by rw [e] at hxy; omega
  have nyz : y ≠ z := fun e => by rw [e] at hyz; omega
  have nxz : x ≠ z := fun e => by rw [e] at hxy; omega
  have xyd := G.single_angle_distance conn gp t.2.2 hx hy nxy
  have yzd := G.single_angle_distance conn gp t.2.2 hy hz nyz
  have xzd := G.single_angle_distance conn gp t.2.2 hx hz nxz
  have length : G.dist conn y z + G.dist conn x y = G.dist conn x z := by omega
  have height : G.dist conn a x = G.dist conn a z + G.dist conn x z := by omega
  obtain ⟨left⟩ := (G.isDistance_dist conn x y).1.existsRoute
  obtain ⟨right⟩ := (G.isDistance_dist conn y z).1.existsRoute
  obtain ⟨avoid, ha⟩ := (vis x z mx mz nxz).existsRoute
  let joined : G.Route x z (G.dist conn x z) := length ▸ left.join right
  have hm : y ∈ joined.vertices := by
    change y ∈ (length ▸ left.join right : G.Route x z (G.dist conn x z)).vertices
    rw [Route.vertices_reindex]
    exact left.mem_join_right right right.start_mem
  have eq := G.single_angle_routes_unique conn gp t hx height joined avoid
  rw [eq] at hm
  exact (ha y hm).elim (fun e => nxy e.symm) (fun h => h.elim nyz (fun no => no my))

end Graph
end MutualVisibility
