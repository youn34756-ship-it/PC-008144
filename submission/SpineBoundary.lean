import SpineCentre
namespace Torque.Spine
open Prune
variable {D E F : List Site} {o w x y z : Site} {p q r t : Hop}

variable {a b c f g : Site} {P : Site → Prop}
def Touch (f g : Site) := ∃ q, dualL q=f ∧ dualR q=g

theorem Touch.flip (h : Touch f g) : Touch g f := by
  obtain ⟨q,rfl,rfl⟩ := h
  exact ⟨rev q,rfl,by rw [dualR,revInvol]⟩

theorem exitEdge (d : Passed D) (h : Half D p x) (e : Full D (dualL q))
    (m : Meets D p x (dualL q)) (n : ¬Meets D p x (dualR q)) :
    q=p ∨ q=rev p := by
  have a := (m.all d h e (sidesTouch q).1.1).resolve_right
    (fun i => n ⟨_,(sidesTouch q).1.2,i⟩)
  have b := (m.all d h e (sidesTouch q).2.1).resolve_right
    (fun i => n ⟨_,(sidesTouch q).2.2,i⟩)
  rcases a with a|a <;> rcases b with b|b
  · exact False.elim (ends q (a.symm.trans b))
  · exact .inl (byEnds a.symm b.symm)
  · exact .inr (byEnds (by simpa using a.symm) (by simpa using b.symm))
  exact False.elim (ends q (a.symm.trans b))

theorem uniqueExit (d : Passed D) (h : Half D p x)
    (e : Full D a) (m : Meets D p x a) (n : ¬Meets D p x b) (u : Touch a b)
    (j : Full D f) (r : Meets D p x f) (s : ¬Meets D p x g) (v : Touch f g) :
    f=a ∧ g=b := by
  obtain ⟨q,rfl,rfl⟩ := u
  obtain ⟨t,rfl,rfl⟩ := v
  have i := exitEdge d h e m n
  have k := exitEdge d h j r s
  rcases i with i|i <;> rcases k with k|k <;> subst q <;> subst t <;>
    simp only [dualR,revInvol] at * <;> tauto

def Pocket (D : List Site) (P : Site → Prop) (f : Site) :=
  ∃ a b p x, Centre D a ∧ P a ∧ Full D b ∧ Touch a b ∧ Half D p x ∧
    ¬Meets D p x b ∧ ¬Meets D p x f

theorem spread (d : Passed D) (rel : ∀ a b, Centre D a → Centre D b → Touch a b → P a → P b)
    (_e : Full D f) (j : Full D g) (v : Touch f g) :
    (Centre D f ∧ P f) ∨ Pocket D P f → (Centre D g ∧ P g) ∨ Pocket D P g := by
  rintro (⟨a,t⟩|⟨a,b,p,x,u,i,k,o,h,n,l⟩)
  · by_cases c : Centre D g
    · exact .inl ⟨c,rel f g a c v t⟩
    right
    by_contra z
    exact c ⟨j,fun p x h => by by_contra y;exact z ⟨f,g,p,x,a,t,j,v,h,y,y⟩⟩
  by_cases m : Meets D p x g
  · have r := (uniqueExit d h u.1 (u.2 p x h) n o j m l v.flip).1
    subst g;exact .inl ⟨u,i⟩
  exact .inr ⟨a,b,p,x,u,i,k,o,h,n,m⟩

theorem centreConnected (d : Passed D) (cn : Connected (disk D))
    (rel : ∀ a b, Centre D a → Centre D b → Touch a b → P a → P b)
    (u : Centre D a) (v : Centre D b) (i : P a) : P b := by
  let Q := fun f => (Centre D f ∧ P f) ∨ Pocket D P f
  have link : FaceLinked D Q := fun q e j =>
    ⟨spread d rel e j ⟨q,rfl,rfl⟩,spread d rel j e (Touch.flip ⟨q,rfl,rfl⟩)⟩
  rcases connected d cn link u.1 v.1 (.inl ⟨u,i⟩) with k|⟨_,_,p,x,_,_,_,_,h,_,n⟩
  · exact k.2
  exact False.elim (n (v.2 p x h))
#print axioms centreConnected
end Torque.Spine
