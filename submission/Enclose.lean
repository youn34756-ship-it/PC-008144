import Corridor
namespace Torque
variable {D : List Site} {p q : Hop} {v : Site}

structure Clear (D : List Site) : Prop where
  nd : D.Nodup
  conn : Connected (disk D)
  nt : NontrivialBase (disk D)
  solid : Solid D
  nn : NoNeck D

theorem Clear.noEnd (z : Clear D) (i : src p ∈ D) (j : dst p ∈ D) :
    ∃ q, src q = src p ∧ dst q ∈ D ∧ dst q ≠ dst p := by
  obtain ⟨v,h,a,b,_⟩ := z.nt.outside (src p) (dst p) (src p)
  have c := z.nn.deleteOne z.nd z.conn z.nt j
  have m := List.perm_cons_erase j
  have n := (List.nodup_cons.mp (z.nd.perm m)).1
  have k := (List.mem_cons.mp (m.mem_iff.mp i)).resolve_left (ends p)
  have l := (List.mem_cons.mp (m.mem_iff.mp h)).resolve_left b
  obtain ⟨q,r,_⟩ := firstArm c k l a
  refine ⟨q,r.root,List.mem_of_mem_erase r.tip,?_⟩
  intro e
  have t : dst q ∈ D.erase (dst p) := r.tip
  rw [e] at t; exact n t

theorem Clear.bend (z : Clear D) (i : src p ∈ D) (j : dst p ∈ D)
    (u : src q = src p) (v : dst q ∈ D) (w : dst q ≠ dst p) :
    ∃ l, Ground D l ∧ Circulation l ∧ current l p = 1 ∧
      ∀ r, src r = src p → dst r ≠ dst p → dst r ≠ dst q → current l r = 0 := by
  have c := z.nn.deleteOne z.nd z.conn z.nt i
  have m := List.perm_cons_erase i
  have n := (List.nodup_cons.mp (z.nd.perm m)).1
  have t : src p ≠ dst q := u ▸ ends q
  have a := (List.mem_cons.mp (m.mem_iff.mp j)).resolve_left (ends p).symm
  have b := (List.mem_cons.mp (m.mem_iff.mp v)).resolve_left t.symm
  obtain ⟨l,g,s,d⟩ := closeArms (a:=p) (b:=q) c (fun _ k => List.mem_of_mem_erase k) i rfl u a b
  refine ⟨l,g,s,?_,?_⟩
  · rw [d p n]
    simp [direction,w,t.symm,ends,u]
  intro r h e k
  rw [d r (by rwa [h])]
  simp [direction,h,e.symm,u,t.symm,(ends p).symm,k.symm]

theorem Clear.hasFace (z : Clear D) (i : src p ∈ D) (j : dst p ∈ D) :
    Full D (dualL p) ∨ Full D (dualR p) := by
  obtain ⟨q,u,v,w⟩ := z.noEnd i j
  obtain ⟨l,g,c,t,_⟩ := z.bend i j u v w
  have e := (dualDiff c p).trans t
  by_cases m : winding l (dualL p) = 0
  · exact Or.inr (filled z.solid g c (by omega))
  exact Or.inl (filled z.solid g c m)

def NeighbourFace (D : List Site) (v : Site) :=
  ∃ q, Full D (dualL q) ∧ Full D (dualR q) ∧ (dualL q = v ∨ dualR q = v)

theorem Clear.corner (z : Clear D) (h : Full D (dualL p)) (no : ¬NeighbourFace D (dualL p))
    (u : src q = src p) (v : dst q ∈ D) : dst q = dst p ∨ dst q = dst (leftArm p) := by
  by_cases w : dst q = dst p
  · exact Or.inl w
  right
  by_contra a
  obtain ⟨i,j,_⟩ := front h
  obtain ⟨l,g,c,t,r⟩ := z.bend i j u v w
  have e := (dualDiff c p).trans t
  have k := (dualDiff c (leftArm p)).trans (r _ rfl (perpendicular p).1 (Ne.symm a))
  rw [fanL] at k
  by_cases b : winding l (dualR p) = 0
  · exact no ⟨leftArm p,filled z.solid g c (by omega),by rwa [fanL],.inr (fanL p)⟩
  exact no ⟨p,h,filled z.solid g c b,.inl rfl⟩
#print axioms Clear.hasFace
#print axioms Clear.corner
end Torque
