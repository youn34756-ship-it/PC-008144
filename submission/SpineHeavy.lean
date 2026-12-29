import SpineFan
namespace Torque.Spine
open Prune
variable {D E F : List Site} {o w x y z : Site} {p q r t : Hop}
variable {a b c f g : Site} {P : Site → Prop}
variable {base : Patch.Faces}
open PairMoves

theorem occupiedSide (d : Passed D) (i : src p ∈ D) (j : dst p ∈ D)
    (u : Full D (dualL p) ∨ Full D (dualR p)) : ∃ x, Half D p x := by
  obtain ⟨a,b,c,e,m,n⟩ := frontData p
  obtain ⟨l,r,_⟩ := perpendicular p
  rcases u with g|g
  · obtain ⟨_,_,v,w⟩ := front g
    exact existsHalf d i j (makesEntry _ _ v w ⟨leftArm p,rfl,rfl⟩ b (nearSwap a) l.symm c)
  obtain ⟨v,w⟩ := back g
  exact existsHalf d i j (makesEntry _ _ v w ⟨rightArm p,rfl,rfl⟩ m (nearSwap e) r.symm n)

theorem rebase (d : Passed D) (h : Half D p x) (i : y ∈ componentOff D p x) :
    (D.filter color).length ≤ (componentOff D p y).length := by
  apply h.big.trans
  apply List.Nodup.length_le_of_subset (h.nd d.nd)
  intro z j
  refine List.mem_filter.mpr ⟨(List.mem_filter.mp j).1,inPart_iff.mpr ?_⟩
  apply h.connected d.nd (Away D p y) _ y i .start z j
  intro q a b c
  obtain ⟨l,r⟩ := h.member d.nd a
  obtain ⟨m,n⟩ := h.member d.nd b
  refine .extend c l m ?_
  intro v k o
  rcases o with rfl|rfl <;> contradiction

theorem interiorEdge (i : src p ∈ nine o) (j : dst p ∈ nine o) :
    vertexOf (dualL p) o ∨ vertexOf (dualR p) o := by
  obtain ⟨x,y,d⟩ := p
  cases d <;> simp only [nineExact,InWindow,src,dst,dx,dy,dualL,dualR,rev,opp,vertexOf,Prod.ext_iff]
    at i j ⊢ <;> omega

def CentralWindow (D : List Site) (o : Site) :=
  WindowAt D o ∧ ∀ f, vertexOf f o → Centre D f

theorem CentralWindow.site (d : Passed D) (h : CentralWindow D o) (i : x ∈ nine o) :
    ∃ f, Centre D f ∧ vertexOf f x := by
  obtain ⟨f,a,b⟩ := localFace (nineExact.mp i)
  exact ⟨_,h.2 f a,b⟩

theorem CentralWindow.main (d : Passed D) (w : CentralWindow D o) : Mask.MainWindow D o := by
  refine ⟨w.1,?_⟩
  intro p i j
  have u := (interiorEdge i j).imp (fun a => (w.2 _ a).1) (fun b => (w.2 _ b).1)
  obtain ⟨x,h⟩ := occupiedSide d (w.1.includes (nineExact.mp i)) (w.1.includes (nineExact.mp j)) u
  obtain ⟨y,m,a,b,_⟩ := spare o (src p) (dst p) (src p)
  have g : ¬hit p y := fun k => k.elim a.symm b.symm
  obtain ⟨f,c,v⟩ := w.site d m
  exact ⟨_,m,g,rebase d h (((c.site d v).2 p x h).resolve_left g)⟩

theorem CentralWindow.along (d : Passed D) (w : CentralWindow D o)
    (c : Mask.Chain D o a) : CentralWindow D a := by
  induction c with
  | start _ => exact w
  | more _ k m ih =>
    obtain ⟨f,_,v,u⟩ := m
    exact ⟨k.1,fun _ t => centralFan d k.1 (ih.2 f v) u t⟩

theorem sharedWindow (d : Passed D) (i : Centre D a) (j : Centre D b) (m : Touch a b) :
    ∃ o, CentralWindow D o ∧ vertexOf a o ∧ vertexOf b o := by
  obtain ⟨q,rfl,rfl⟩ := m
  obtain ⟨⟨u,v⟩,g,h⟩ := sidesTouch q
  rcases mainPair d i j with k|k
  · exact ⟨_,⟨k,fun _ t => centralFan d k i u t⟩,u,v⟩
  exact ⟨_,⟨k,fun _ t => centralFan d k i g t⟩,g,h⟩
#print axioms sharedWindow
#print axioms CentralWindow.main
end Torque.Spine
