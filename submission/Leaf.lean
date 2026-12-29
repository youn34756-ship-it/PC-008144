import Passage
namespace Torque
variable {A : Type} [AddGroup A] {B : Board} {s t : Bits} {D : List Site} {p q : Hop}
    {f : Bits → Hop → A} {g : Bits → A}

def OpenAt (B : Board) (D : List Site) (p : Hop) (s t : Bits) :=
  Within D s t ∧ Reach B t ∧ live B t p

open scoped Classical in
noncomputable def selectJump (p : Hop) (f : Bits → Hop → A) (g : Bits → A) (P : Bits → Prop) :=
  if h : ∃ t, P t then jump f g p h.choose else 0

noncomputable def adjust (B : Board) (D : List Site) (p : Hop) (f : Bits → Hop → A)
    (g : Bits → A) (s : Bits) :=
  selectJump p f g (OpenAt B D p s)

theorem adjustSame (r : Within D s t) : adjust B D p f g s = adjust B D p f g t := by
  have e : OpenAt B D p s = OpenAt B D p t := by
    funext u
    exact propext ⟨fun ⟨a,b⟩ => ⟨r.symm.trans a,b⟩,fun ⟨a,b⟩ => ⟨r.trans a,b⟩⟩
  unfold adjust
  simp only [e]

theorem adjustZero (n : dst p ∉ D) (a : live B s p) :
    adjust B D p f g (step s p) = 0 := by
  have no : ¬∃ t, OpenAt B D p (step s p) t := by
    rintro ⟨t,⟨l,r⟩,_,v⟩
    have e := r.outside _ n
    simp [step,hit,a.2.2.2,v.2.2.2] at e
  exact dite_eq_right no

theorem attach (w : TokenLaws B f) (h : ExactOn B f g (src p::D))
    (inside : ∀ v ∈ D, B v) (nd : (src p::D).Nodup)
    (y : dst p ∉ D) (c : Connected (disk D)) :
    ∃ G, ExactOn B f G (src p::D) ∧ ExactStep B f G p ∧ ExactStep B f G (rev p) := by
  let E := src p::D
  let G := fun s => adjust B E p f g s + g s
  have a : ExactStep B f G p := by
    intro s u v
    have k : ∃ t, OpenAt B E p s t := ⟨s,Within.self _ _,u,v⟩
    have z := k.choose_spec
    have e : adjust B E p f g s = jump f g p s := by
      rw [adjust,selectJump,dite_eq_left k]
      exact jumpConst w h u v z.2.2 inside nd y c z.1
    have n : dst p ∉ E := by simp [E,y,(ends p).symm]
    simp only [G,adjustZero n v,zero_add,e,jump,add_assoc,neg_add_cancel,add_zero]
  refine ⟨G,?_,a,a.reverse w⟩
  intro q x z s u v
  have r : Within E s (step s q) := ⟨_,.single (p:=q) ⟨x,z,v.2.2⟩⟩
  unfold G
  rw [adjustSame r,add_assoc,h q x z s u v]

#print axioms attach
end Torque
