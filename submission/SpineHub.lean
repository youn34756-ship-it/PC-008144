import SpineHeavy
namespace Torque.Spine
open Prune
variable {D E F : List Site} {o w x y z : Site} {p q r t : Hop}
variable {a b c f g : Site} {P : Site → Prop}
variable {base : Patch.Faces}
open PairMoves

def Hub (D : List Site) : Board := fun x => ∃ f, Centre D f ∧ vertexOf f x

theorem Hub.core (d : Passed D) (u : Hub D x) : CoreSite D x := by
  obtain ⟨_,v,w⟩ := u
  exact v.site d w

theorem inCluster (d : Passed D) (cn : Connected (disk D)) (w : CentralWindow D o)
    (i : Centre D f) : ∃ a, Mask.Chain D o a ∧ vertexOf f a := by
  let P := fun f => ∃ a, Mask.Chain D o a ∧ vertexOf f a
  have step : ∀ a b, Centre D a → Centre D b → Touch a b → P a → P b := by
    rintro a b t u g ⟨x,j,k⟩
    obtain ⟨v,l,m,n⟩ := sharedWindow d t u g
    exact ⟨_,.more j (l.main d) ⟨_,t.1,k,m⟩,n⟩
  exact centreConnected d cn step (w.2 o (.inl rfl)) i ⟨_,.start (w.main d),.inl rfl⟩

theorem hubEq (d : Passed D) (cn : Connected (disk D)) (w : CentralWindow D o) :
    Mask.cluster D o = Hub D := by
  funext x;apply propext
  constructor
  · rintro ⟨_,i,j⟩
    exact (w.along d i).site d j
  rintro ⟨f,i,j⟩
  obtain ⟨a,l,k⟩ := inCluster d cn w i
  exact ⟨a,l,nineExact.mpr (together k j)⟩

theorem centralHome (d : Passed D) (cn : Connected (disk D)) (w : CentralWindow D o)
    (i : Centre D f) : Won D (Mask.Home D o) f := by
  obtain ⟨a,l,k⟩ := inCluster d cn w i
  have m (x) (t : vertexOf f x) : x ∈ nine a := nineExact.mpr (together k t)
  obtain ⟨x,y⟩ := f
  have c := m _ (.inl rfl)
  have e := m _ (.inr (.inl rfl))
  have n := m _ (.inr (.inr (.inl rfl)))
  have t := m _ (.inr (.inr (.inr rfl)))
  have u := Mask.standard c t
  exact ⟨.here ⟨a,l,c,e,t,n,.inl u⟩,.here ⟨a,l,e,c,n,t,.inr u.next⟩⟩

theorem goodEdge (d : Passed D) (cn : Connected (disk D)) (i : Hub D (src p))
    (j : Hub D (dst p)) : ∃ x, Half D p x := by
  obtain ⟨a,m,u⟩ := i
  obtain ⟨b,n,v⟩ := j
  have t : Trim D D := ⟨d.nd,fun _ i => i,cn,d.solid,fun _ _ _ _ _ _ j => j⟩
  obtain ⟨F,q,h,k⟩ := reduce d t m.1
  have r := fullIff.mp (k _ m.1) _ u
  have s := fullIff.mp (k _ n.1) _ v
  exact occupiedSide d (q.sub r) (q.sub s)
    ((h.hasFace r s).imp (includeFace q.sub) (includeFace q.sub))

theorem sameSide (d : Passed D) (h : Half D p x) (k : Half D p y) :
    x ∈ componentOff D p y := by
  obtain ⟨z,r,t⟩ := h.meet k d.nd d.bal (fun i => (k.member d.nd i).2 (.inl rfl))
  apply h.connected d.nd (fun z => z ∈ componentOff D p y) _ z r t x (h.base d.nd)
  intro q _ j l
  exact k.step d.nd l (h.member d.nd j).1 (h.member d.nd j).2 ⟨q,rfl,rfl⟩

theorem holding (d : Passed D) (i : CoreSite D (src p)) (j : CoreSite D (dst p))
    (h : Half D p x) : ∃ f, Centre D f ∧ vertexOf f (src p) ∧ vertexOf f (dst p) ∧ vertexOf f x := by
  obtain ⟨f,m,a,b,c⟩ := entryFace h.a h.b h.side
  refine ⟨f,⟨m,?_⟩,a,b,c⟩
  intro q y k
  rcases (i.2 q y k) with u|u
  · rcases (j.2 q y k) with v|v
    · have l : ¬hit q x := by
        have t := (h.member d.nd (h.base d.nd)).2
        have n := ends p
        unfold hit at *;grind
      by_cases z : p=q
      · subst q;exact ⟨_,c,sameSide d h k⟩
      have eq : q=rev p := by
        have n := ends p
        have e : ¬(src p=src q ∧ dst p=dst q) := fun t => z (byEnds t.1 t.2)
        unfold hit at u v
        apply byEnds <;> simp only [revSrc,revDst] <;> grind
      subst q
      have r : src p ∉ componentOff D (rev p) y := fun t =>
        (k.member d.nd t).2 (.inr (revDst _))
      obtain ⟨z,t,w⟩ := h.meet k d.nd d.bal r
      refine ⟨_,c,?_⟩
      apply h.connected d.nd (fun z => z ∈ componentOff D (rev p) y) _ z t w x (h.base d.nd)
      intro q _ j l
      have g := h.member d.nd j
      exact k.step d.nd l g.1 (fun v => g.2 ((hitRev _ _).mp v)) ⟨q,rfl,rfl⟩
    exact ⟨_,b,v⟩
  exact ⟨_,a,u⟩

theorem edgeCover (d : Passed D) (cn : Connected (disk D)) (w : CentralWindow D o) :
    Mask.CoveredEdges D o := by
  intro p i j
  rw [hubEq d cn w] at i j
  obtain ⟨x,h⟩ := goodEdge d cn i j
  obtain ⟨f,k,u,v,_⟩ := holding d (i.core d) (j.core d) h
  obtain ⟨a,g,m⟩ := inCluster d cn w k
  exact ⟨_,g,nineExact.mpr (together m u),nineExact.mpr (together m v)⟩
#print axioms edgeCover
end Torque.Spine
