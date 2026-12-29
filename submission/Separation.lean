import Deleted
namespace Torque
variable {D : List Site} {o x y z : Site} {p q r : Hop}

theorem extraSite (a : Arm (disk D) o p) (nl : ¬ LeafAt D o (dst p)) :
    ∃ x ∈ D, x ≠ o ∧ color x = color o ∧ Joined D o (dst p) x := by
  by_contra bad
  apply nl
  intro f b
  by_contra n
  apply bad
  refine ⟨dst f,b.tip,n,by rw [b.col,a.col,Bool.not_not],?_⟩
  exact .next (f:=f) (by rw [b.root];exact .here) (by rw [b.root];exact a.tip)
    b.tip (by simp [hit,b.root,a.ne.symm,n])

theorem offTips (a : Arm (disk D) o p) (cz : color z = color o) : dst p ≠ z := by
  intro j
  have k := a.col
  rw [j,cz] at k
  cases h : color o <;> simp [h] at k

theorem twoLong (nd : D.Nodup) (bal : Balanced D) (conn : Connected (disk D))
    (h : Three D o p q r) (lp : ¬ LeafAt D o (dst p)) (lq : ¬ LeafAt D o (dst q)) :
    ¬Complete nd := by
  obtain ⟨x,mx,ex,cx,jx⟩ := extraSite h.a lp
  obtain ⟨y,my,ey,cy,jy⟩ := extraSite h.b lq
  have nx : ¬Joined D o (dst q) x := fun z => h.ab (jx.trans z.symm)
  have ne : x ≠ y := by rintro rfl; exact nx jy
  have bne : branchBit D o (dst q) x ≠ branchBit D o (dst q) y := by
    unfold branchBit
    rw [ite_eq_right (fun h => nx h.2), ite_eq_left ⟨ey,jy⟩]
    decide
  have v := h.branch.star
  have nd6 : [o,dst p,x,dst q,dst r,y].Nodup := by
    simp [ex.symm,ey.symm,h.a.ne,h.b.ne,h.c.ne,v.ab,v.bc,v.ca.symm,ne,
      offTips h.a cx,(offTips h.b cx).symm,(offTips h.c cx).symm,
      offTips h.a cy,offTips h.b cy,offTips h.c cy]
  have sub : [o,dst p,x,dst q,dst r,y] ⊆ D := by
    intro z i
    simp at i
    rcases i with rfl|rfl|rfl|rfl|rfl|rfl
    · exact h.a.start
    · exact h.a.tip
    · exact mx
    · exact h.b.tip
    · exact h.c.tip
    · exact my
  obtain ⟨W,k⟩ := pullList nd6 sub
  exact branchSites nd bal conn h.branch k bne

theorem Three.impossible (nd : D.Nodup) (bal : Balanced D) (conn : Connected (disk D))
    (h : Three D o p q r) : ¬Complete nd := by
  intro iso
  have forb {i j k} (g : Three D o i j k) (x : LeafAt D o (dst i)) (y : LeafAt D o (dst j)) :
      False := by
    obtain ⟨w,u,v,t,m,e⟩ := twoLeaves nd bal conn g.a g.b (separated g.ab) x y
    exact otherFork nd bal conn g.branch e m iso
  by_cases a : LeafAt D o (dst p)
  · exact twoLong nd bal conn h.rotate (forb h a) (fun z => forb h.rotate.rotate z a) iso
  by_cases b : LeafAt D o (dst q)
  · exact twoLong nd bal conn h.rotate.rotate (forb h.rotate b) a iso
  exact twoLong nd bal conn h a b iso

def ThreeComponents (D : List Site) (o : Site) :=
  o ∈ D ∧ ∃ x ∈ D, ∃ y ∈ D, ∃ z ∈ D, x ≠ o ∧ y ≠ o ∧ z ≠ o ∧
    ¬Joined D o x y ∧ ¬Joined D o y z ∧ ¬Joined D o z x

theorem forkObstruction (nd : D.Nodup) (bal : Balanced D) (conn : Connected (disk D))
    (h : ThreeComponents D o) : ¬Complete nd := by
  obtain ⟨m,x,i,y,j,z,k,a,b,c,u,v,w⟩ := h
  obtain ⟨p,d,l⟩ := firstArm conn m i a
  obtain ⟨q,e,s⟩ := firstArm conn m j b
  obtain ⟨r,f,t⟩ := firstArm conn m k c
  exact Three.impossible nd bal conn (o:=o) (p:=p) (q:=q) (r:=r)
    ⟨d,e,f,fun g => u (l.symm.trans (g.trans s)),fun g => v (s.symm.trans (g.trans t)),
      fun g => w (t.symm.trans (g.trans l))⟩
#print axioms forkObstruction
end Torque
