import SpineTrim
namespace Torque.Spine
open Prune
variable {D E F : List Site} {o w x y z : Site} {p q r t : Hop}

def Meets (D : List Site) (p : Hop) (x f : Site) :=
  ∃ v, vertexOf f v ∧ v ∈ componentOff D p x
def Centre (D : List Site) (f : Site) :=
  Full D f ∧ ∀ p x, Half D p x → Meets D p x f

theorem faceVertices (p : Hop) (v : Site) :
    (vertexOf (dualL p) v ↔ v=src p ∨ v=dst p ∨ v=portL p ∨ v=portR (rev p)) ∧
    (vertexOf (dualR p) v ↔ v=src p ∨ v=dst p ∨ v=portR p ∨ v=portL (rev p)) := by
  obtain ⟨a,b,d⟩ := p
  cases d <;> simp [vertexOf,dualL,dualR,portL,portR,rev,opp,src,dst,dx,dy,Prod.ext_iff] <;> omega

theorem fullIff : Full D x ↔ ∀ v, vertexOf x v → v ∈ D := by
  constructor
  · rintro ⟨a,b,c,d⟩ v (rfl|rfl|rfl|rfl) <;> assumption
  exact fun h => ⟨h _ (.inl rfl),h _ (.inr (.inl rfl)),h _ (.inr (.inr (.inl rfl))),
    h _ (.inr (.inr (.inr rfl)))⟩

theorem entryFace (i : src p ∈ D) (j : dst p ∈ D) (h : Entry D p x) :
    ∃ f, Full D f ∧ vertexOf f (src p) ∧ vertexOf f (dst p) ∧ vertexOf f x := by
  obtain ⟨r,t,q,g,rfl,a,b⟩ := h
  rcases PairMoves.otherSide g with ⟨e,k⟩|⟨e,k⟩
  · refine ⟨dualL p,fullIff.mpr ?_,(bothEnds p).1,(bothEnds p).2,
      (faceVertices _ _).1.mpr (.inr (.inr (.inl e)))⟩
    intro v m
    rcases (faceVertices _ _).1.mp m with rfl|rfl|rfl|rfl
    · exact i
    · exact j
    · rwa [← e]
    rwa [← k]
  refine ⟨dualR p,fullIff.mpr ?_,(sidesTouch p).1.2,(sidesTouch p).2.2,
    (faceVertices _ _).2.mpr (.inr (.inr (.inl e)))⟩
  intro v m
  rcases (faceVertices _ _).2.mp m with rfl|rfl|rfl|rfl
  · exact i
  · exact j
  · rwa [← e]
  rwa [← k]

theorem centreExists (d : Passed D) (nt : NontrivialBase (disk D)) :
    ∃ f, Centre D f := by
  obtain ⟨p,x,m⟩ := leastHalf d nt
  obtain ⟨f,h,i,j,k⟩ := entryFace m.1.a m.1.b m.1.side
  refine ⟨f,h,?_⟩
  intro q y a
  rcases touching d m a with r|r|r
  · exact ⟨_,i,r⟩
  · exact ⟨_,j,r⟩
  exact ⟨_,k,r⟩

theorem Meets.all (d : Passed D) (a : Half D p y) (h : Full D x) (m : Meets D p y x)
    (v : vertexOf x z) : hit p z ∨ z ∈ componentOff D p y := by
  have g := square h
  obtain ⟨w,l,t⟩ := m
  rcases v with rfl|rfl|rfl|rfl
  · apply fillRing d g a;rcases l with rfl|rfl|rfl|rfl <;> tauto
  · apply fillRing d g.rot a;rcases l with rfl|rfl|rfl|rfl <;> tauto
  · apply fillRing d g.rot.rot.rot a;rcases l with rfl|rfl|rfl|rfl <;> tauto
  apply fillRing d g.rot.rot a;rcases l with rfl|rfl|rfl|rfl <;> tauto

theorem Centre.site (d : Passed D) (c : Centre D x) (v : vertexOf x z) : CoreSite D z :=
  ⟨fullIff.mp c.1 _ v,fun p y a => Meets.all d a c.1 (c.2 p y a) v⟩
#print axioms centreExists
#print axioms Centre.site
end Torque.Spine
