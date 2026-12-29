import MaskDiagonal
namespace Torque.Mask
open PairMoves
variable {D : List Site} {a : Site} {s : Bits} {b : Bool} {i j k r : ℕ}

theorem atMid (a : Site) (h : r=1 ∨ r=7 ∨ r=3 ∨ r=5) : ¬ far a (pos a r) := by
  rcases h with rfl|rfl|rfl|rfl <;> simp [far,pos]

theorem isolated (z : Clear D) (w : WindowAt D a) (f : fork i j k)
    (c : ∀ l, entry D a s b l → l=i ∨ l=j ∨ l=k)
    (y : entry D a s b r) (h : r=j ∨ r=k) :
    ¬WindowAt D (pos a r) ∧ WindowAt D (pos a i) := by
  obtain ⟨_,_,_,_,_,m,n⟩ := forkInfo f
  obtain ⟨e,t,u,rfl⟩ := y
  have p : ¬far a (pos a j) := atMid a (by tauto)
  have q : ¬far a (pos a k) := atMid a (by tauto)
  have no : ¬far a (dst e) := by
    rw [← onto u];rcases h with d|d
    · rw [d];exact p
    rw [d];exact q
  obtain ⟨l,r⟩ := toCorner u t.1.2 no
  have force (x : Hop) (g : src x = src e) (a1 : dst x ∉ nine a)
      (a2 : dst (across e x) ∈ nine a) (a3 : far a (dst (across e x))) (d : dst x ∈ D) :
      dst (across e x) = pos a i := by
    have v := advance (p:=x) (g.symm ▸ t) ⟨d,a1⟩
    have o := c _ ⟨across e x,v,a2,rfl⟩
    rw [← onto a2] at a3 ⊢
    rcases o with h1|h1|h1
    · rw [h1]
    · rw [h1] at a3;contradiction
    rw [h1] at a3;contradiction
  have L := force (leftArm e) rfl l.1 l.2.1 l.2.2
  have R := force (rightArm e) rfl r.1 r.2.1 r.2.2
  have nw : ¬WindowAt D (dst e) := by
    intro d
    obtain ⟨x,y,z⟩ := bothPorts e
    exact z ((L (nineSub d x)).trans (R (nineSub d y)).symm)
  rw [onto u]
  refine ⟨nw,?_⟩
  rcases (otherWindow z w u t.1 no).resolve_left nw with ⟨v,d⟩|⟨v,d⟩
  · rw [← L v];exact d
  rw [← R v];exact d

def NoDiagonalGap (D : List Site) :=
  ∀ a i j k, WindowAt D a → fork i j k → WindowAt D (pos a i) →
    WindowAt D (pos a j) ∨ WindowAt D (pos a k)

theorem noGapComplete (z : Clear D) (bal : Balanced D) (g : NoDiagonalGap D) : Complete z.nd := by
  apply complete z bal
  intro a s b w u d e h m
  obtain ⟨i,j,k,f,y,v,c⟩ := trapped z bal w u d h m
  obtain ⟨x,t⟩ := isolated z w f c y (.inl rfl)
  obtain ⟨r,_⟩ := isolated z w f c v (.inr rfl)
  exact False.elim (r ((g a i j k w f t).resolve_left x))
#print axioms noGapComplete
end Torque.Mask
