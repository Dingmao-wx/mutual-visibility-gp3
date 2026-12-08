import TriangleAnchor

namespace MutualVisibility.Graph

variable {V : Type} (G : Graph V)

def Leaf (x : V) : Prop :=
  ∃ r, G.Adj x r ∧ ∀ y, G.Adj x y → y = r

theorem leaf_not_between (conn : G.Connected) {x a b : V} (leaf : G.Leaf x)
    (na : x ≠ a) (nb : x ≠ b) :
    G.dist conn a x + G.dist conn x b > G.dist conn a b := by
  obtain ⟨r, _, only⟩ := leaf
  obtain ⟨p, ep, dp⟩ := G.exists_predecessor conn na
  obtain ⟨q, eq, dq⟩ := G.exists_predecessor conn nb
  rw [only p ep] at dp
  rw [only q eq] at dq
  have tr := G.dist_triangle conn a r b
  rw [G.dist_symm conn a x]
  rw [G.dist_symm conn a r] at tr
  omega

theorem no_four_leaves (conn : G.Connected) (gp : G.GPAtMostThree conn)
    {a b c d : V} (distinct : FourDistinct a b c d)
    (ha : G.Leaf a) (hb : G.Leaf b) (hc : G.Leaf c) (hd : G.Leaf d) : False := by
  have aux {a b c : V} (ha : G.Leaf a) (hb : G.Leaf b) (hc : G.Leaf c)
      (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : G.StrictTriple conn a b c := by
    have h₁ := G.leaf_not_between conn hb ab.symm bc
    have h₂ := G.leaf_not_between conn ha ab ac
    have h₃ := G.leaf_not_between conn hc ac.symm bc.symm
    rw [G.dist_symm conn b a] at h₂
    rw [G.dist_symm conn c b] at h₃
    exact ⟨h₁, h₂, h₃⟩
  obtain ⟨ab,ac,ad,bc,bd,cd⟩ := distinct
  exact gp a b c d ⟨ab,ac,ad,bc,bd,cd⟩
    (aux ha hb hc ab ac bc) (aux ha hb hd ab ad bd)
    (aux ha hc hd ac ad cd) (aux hb hc hd bc bd cd)

#print axioms no_four_leaves

end MutualVisibility.Graph
