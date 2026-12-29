import SpineIsland
namespace Torque.Spine
open Prune
variable {D E F : List Site} {o w x y z : Site} {p q r t : Hop}
variable {a b c f g : Site} {P : Site → Prop}
variable {base : Patch.Faces}
open PairMoves
open Torque.Star
variable {n k : ℕ} {Z : Patch.Frame (disk D) n} {L U W : List Site}

theorem hubEdge (s : Single D a) (u : Hub D (src p)) (v : Hub D (dst p)) :
    dualL p=a ∨ dualR p=a := by
  by_contra h
  have l := (singleHub s).mp u
  have r := (singleHub s).mp v
  obtain ⟨m,n,b⟩ := p
  cases b <;> simp only [vertexOf,src,dst,dualR,dualL,rev,opp,dx,dy,Prod.ext_iff] at l r h <;> omega

theorem absentWindow (d : Passed D) (s : Single D a) {l : List Hop} (g : Ground D l)
    (k : Circulation l) (v : vertexOf a x) (u : ∀ q, src q=x → current l q=0) :
    winding l a=0 := by
  obtain ⟨p,rfl,rfl⟩ := vertexHop v
  by_contra no
  have h := (dualDiff k p).trans (u p rfl)
  have m := (dualDiff k (leftArm p)).trans (u _ rfl)
  have n := (dualDiff k (rightArm p)).trans (u _ rfl)
  rw [fanL] at m
  rw [fanR] at n
  have win := windowOfFan (p:=p) s.1.1 (filled d.solid g k (by omega))
    (filled d.solid g k (by omega)) (filled d.solid g k (by omega))
  have a := s.2 _ (centralFan d win s.1 v (sidesTouch p).1.2)
  obtain ⟨i,j,r⟩ := p
  cases r <;> simp [dualR,dualL,rev,opp,dx,dy] at a <;> omega

theorem thirdCorner (s : Single D a) (u : Hub D (src p)) (v : Hub D (dst p)) :
    ∃ x, vertexOf a x ∧ ¬hit p x := by
  rcases hubEdge s u v with rfl|rfl
  · refine ⟨dst (leftArm p),(faceVertices p _).1.mpr (.inr (.inr (.inl (leftSite p)))),?_⟩
    exact fun h => h.elim (ends (leftArm p)) (perpendicular p).1.symm
  refine ⟨dst (rightArm p),(faceVertices p _).2.mpr (.inr (.inr (.inl (rightSite p)))),?_⟩
  exact fun h => h.elim (ends (rightArm p)) (perpendicular p).2.1.symm

theorem twoShore (d : Passed D) (s : Single D a) (h : Island D E)
    (u : Hub D (src p)) (v : Hub D (dst p)) (i : Shore E (src p)) (j : Shore E (dst p)) :
    Full D (dualL p) ∧ Full D (dualR p) := by
  obtain ⟨y,m,q,b,e⟩ := i
  subst y
  have sub : dst p::E ⊆ D := List.cons_subset.mpr ⟨(v.core d).1,h.sub⟩
  obtain ⟨l,g,k,z⟩ := closeArms (a:=p) (b:=q) (h.add j) sub (u.core d).1 rfl b
    (List.mem_cons_self ..) (List.mem_cons_of_mem _ m)
  have ns : src p ∉ dst p::E := fun w =>
    (List.mem_cons.mp w).elim (ends p) (fun t => h.off _ t u)
  have f : dst q ≠ dst p := fun e => h.off _ m (e ▸ v)
  have r : dst q ≠ src p := fun e => h.off _ m (e ▸ u)
  have t := dualDiff k p
  rw [z p ns] at t
  simp [direction,b,f,r,ends] at t
  obtain ⟨x,o,n⟩ := thirdCorner s u v
  have no : winding l a=0 := by
    apply absentWindow d s g k o
    intro w t
    have a : src p ≠ x := fun e => n (.inl e)
    have b₁ : dst p ≠ x := fun e => n (.inr e)
    have c : dst q ≠ x := fun e => h.off _ m (e ▸ (singleHub s).mpr o)
    have e : x ∉ dst p::E := fun i =>
      (List.mem_cons.mp i).elim b₁.symm (fun v => h.off _ v ((singleHub s).mpr o))
    rw [z w (by rwa [t])]
    simp [direction,b,t,a,b₁,c]
  rcases hubEdge s u v with rfl|rfl
  · exact ⟨s.1.1,filled d.solid g k (by omega)⟩
  exact ⟨filled d.solid g k (by omega),s.1.1⟩
#print axioms twoShore
end Torque.Spine
