import SpineFirm
namespace Torque.Spine
open Prune
variable {D E F : List Site} {o w x y z : Site} {p q r t : Hop}

theorem square (h : Full D x) :
    Patch.Ring (disk D) x (x.1+1,x.2) (x.1+1,x.2+1) (x.1,x.2+1) := by
  obtain ⟨a,b⟩ := x
  refine ⟨h.1,h.2.1,h.2.2.2,h.2.2.1,⟨⟨a,b,.east⟩,rfl,?_⟩,⟨⟨a+1,b,.north⟩,rfl,?_⟩,
    ⟨⟨a+1,b+1,.west⟩,rfl,?_⟩,⟨⟨a,b+1,.south⟩,rfl,?_⟩,?_,?_⟩ <;> simp [dst,dx,dy]

theorem enough (h : Full D x) : 3 ≤ D.length := by
  have n : [x,(x.1+1,x.2),(x.1,x.2+1)].Nodup := by cases x;simp
  exact List.Nodup.length_le_of_subset n
    (by simp [List.cons_subset,h.1,h.2.1,h.2.2.1] : [x,(x.1+1,x.2),(x.1,x.2+1)] ⊆ D)

theorem keep (h : Patch.Ring (disk E) x y z w) (e : EndSite E o) : x ≠ o := by
  intro v
  subst o
  obtain ⟨p,i,j⟩ := h.ab
  obtain ⟨q,k,l⟩ := nearSwap h.da
  exact h.bd (j.symm.trans ((e (p:=p) (q:=q) ⟨i,h.one,by rw [j];exact h.two⟩
    ⟨k,h.one,by rw [l];exact h.four⟩).trans l))

theorem reduce (d : Passed D) {E : List Site} (t : Trim D E) (u : Full E x) :
    ∃ F, Trim D F ∧ Block F ∧ ∀ y, Full E y → Full F y := by
  by_cases m : ∃ o ∈ E, EndSite E o
  · obtain ⟨o,i,a⟩ := m
    obtain ⟨b,e⟩ := pickLeaf t.conn i a (by have := enough u;omega) t.nd
    have step (y) (h : Full E y) : Full (E.erase o) y := by
      have g := square h
      exact ⟨(eraseIff t.nd).mpr ⟨g.one,keep g a⟩,(eraseIff t.nd).mpr ⟨g.two,keep g.rot a⟩,
        (eraseIff t.nd).mpr ⟨g.four,keep g.rot.rot.rot a⟩,
        (eraseIff t.nd).mpr ⟨g.three,keep g.rot.rot a⟩⟩
    have l := (List.perm_cons_erase i).length_eq
    rw [List.length_cons] at l
    obtain ⟨F,r,v,j⟩ := reduce d (t.remove e) (step _ u)
    exact ⟨F,r,v,fun _ h => j _ (step _ h)⟩
  exact ⟨E,t,⟨t.nd,t.firm d (fun v i e => m ⟨v,i,e⟩),enough u,t.solid⟩,fun _ i => i⟩
termination_by E.length
decreasing_by simp only [List.length_cons] at *;omega

theorem includeFace (j : E ⊆ D) (u : Full E x) : Full D x :=
  ⟨j u.1,j u.2.1,j u.2.2.1,j u.2.2.2⟩

theorem connected (d : Passed D) (c : Connected (disk D)) {P : Site → Prop} (k : FaceLinked D P)
    (a : Full D x) (b : Full D y) (i : P x) : P y := by
  have t : Trim D D := ⟨d.nd,fun _ i => i,c,d.solid,fun _ _ _ _ _ _ j => j⟩
  obtain ⟨F,u,h,v⟩ := reduce d t a
  exact h.faceConnected (fun q l r => k q (includeFace u.sub l) (includeFace u.sub r)) (v _ a) (v _ b) i
#print axioms connected
end Torque.Spine
