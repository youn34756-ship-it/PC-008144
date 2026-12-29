import Retreat
namespace Torque.Prune
variable {D E : List Site} {o x y z w : Site}

structure Trim (D E : List Site) : Prop where
  nd : E.Nodup
  sub : E ⊆ D
  conn : Connected (disk E)
  solid : Solid E
  trace : ∀ o ∈ E, ∀ x ∈ E, ∀ y ∈ E, Joined D o x y → Joined E o x y

structure Leaf (E : List Site) (x y : Site) : Prop where
  i : x ∈ E
  j : y ∈ E
  edge : adjacentTo x y
  only : ∀ t ∈ E, adjacentTo x t → t=y

theorem pickLeaf (conn : Connected (disk E)) (i : x ∈ E) (b : EndSite E x)
    (n : 2 ≤ E.length) (nd : E.Nodup) : ∃ y, Leaf E x y := by
  have e : ∃ v ∈ E, v ≠ x := by
    by_contra k
    have s : E ⊆ [x] := fun w j => by simp;by_contra t;exact k ⟨w,j,t⟩
    have z := List.Nodup.length_le_of_subset nd s
    simp at z;omega
  obtain ⟨v,j,k⟩ := e
  obtain ⟨p,a,_⟩ := firstArm conn i j k
  refine ⟨_,i,a.tip,⟨p,a.root,rfl⟩,?_⟩
  rintro _ m ⟨q,h,rfl⟩
  exact b (p:=q) ⟨h,i,m⟩ a

theorem Leaf.outside (a : Leaf E x y) : ∃ z, adjacentTo x z ∧ z ∉ E := by
  let p : Hop := ⟨x.1,x.2,.east⟩
  let q := leftArm p
  have i : adjacentTo x (dst p) := ⟨p,rfl,rfl⟩
  have j : adjacentTo x (dst q) := ⟨q,rfl,rfl⟩
  by_cases b : dst p ∈ E
  · exact ⟨_,j,fun k => (perpendicular p).1 ((a.only _ k j).trans (a.only _ b i).symm)⟩
  exact ⟨_,i,b⟩

theorem Leaf.squeeze (nd : E.Nodup) (a : Leaf E x y) (k : z ≠ x)
    (l : Joined E o z w) : Joined (E.erase x) o z (if w=x then y else w) := by
  induction l with
  | here => rw [ite_eq_right k];exact .here
  | @next f _ u v h ih =>
    by_cases m : src f=x
    · have e := a.only _ v (by rw [← m];exact ⟨f,rfl,rfl⟩)
      rw [ite_eq_left m] at ih
      rw [e,ite_eq_right (nearNe a.edge).symm]
      exact ih
    rw [ite_eq_right m] at ih
    by_cases n : dst f=x
    · have e := a.only _ u (by rw [← n];exact nearSwap ⟨f,rfl,rfl⟩)
      rw [ite_eq_left n,← e]
      exact ih
    rw [ite_eq_right n]
    exact .next ih ((eraseIff nd).mpr ⟨u,m⟩) ((eraseIff nd).mpr ⟨v,n⟩) h

theorem Trim.remove (t : Trim D E) (l : Leaf E x y) : Trim D (E.erase x) := by
  obtain ⟨z,i,j⟩ := l.outside
  have sub : E.erase x ⊆ E := fun _ a => List.mem_of_mem_erase a
  refine ⟨(List.nodup_cons.mp (t.nd.perm (List.perm_cons_erase l.i))).2,
    fun _ m => t.sub (sub m),?_,?_,?_⟩
  · rw [← cut_disk t.nd]
    apply drop t.conn
    intro _ _ v w m n a b
    rw [l.only _ m a,l.only _ n b]
  · have r := outerDrop (B:=disk E) t.solid i j
    rwa [cut_disk t.nd] at r
  intro o h v u w m g
  have r := l.squeeze t.nd ((eraseIff t.nd).mp u).2 (t.trace o (sub h) v (sub u) w (sub m) g)
  rwa [ite_eq_right ((eraseIff t.nd).mp m).2] at r

theorem viaJoined (k : ∀ x ∈ E, ∀ y ∈ E, x ≠ o → y ≠ o → Joined E o x y) :
    Connected (cut (disk E) o) := by
  intro P f x i r y j
  have h := k x i.1 y j.1 i.2 j.2
  clear j
  induction h with
  | here => exact r
  | @next e _ a b d ih =>
    exact f e ⟨a,fun m => d (.inl m)⟩ ⟨b,fun m => d (.inr m)⟩ ih

theorem Trim.firm (d : Passed D) (t : Trim D E) (reg : ∀ x ∈ E, ¬ EndSite E x) :
    Firm (disk E) := by
  refine ⟨t.conn,?_,t.solid⟩
  intro v
  by_cases m : v ∈ E
  · apply viaJoined
    exact fun _ u _ w r s => t.trace _ m _ u _ w (d.united t.sub reg t.conn m u w r s)
  rw [cut_disk t.nd,List.erase_of_not_mem m]
  exact t.conn
#print axioms Trim.firm
end Torque.Prune
