import RimRing
namespace Torque.Patch
open Mask
variable {A B : Board} {G : Type} [AddGroup G] {f : Bits → Hop → G}
  {s t : Bits} {p : Hop} {x y z w : Site} {l : List Hop}

theorem exchangeArrow (r : Ring B x y z w) (m : special s x y z w)
    (a : live B s p) (b : ¬hit p x) (c : ¬hit p y)
    (h : TokenLaws B f) (t : Bits) (e : Mask.toggle (Mask.toggle s x) y = t) :
    arrow f s t + f t p = f s p + arrow f (step s p) (step t p) ∧ live B t p := by
  obtain ⟨q,i,j,_,n⟩ := r.next m
  have d : apart p q := by
    intro v k g
    rcases n v g with rfl|rfl <;> contradiction
  have u := j.trans e
  have l : step (step s p) q = step t p := (swapStep _ _ _).trans (by rw [u])
  rw [arrowEq f i u,arrowEq f (d.other i) l,← u]
  exact ⟨h.commute i a d.symm,d.symm.other a⟩

theorem shiftToggle (s : Bits) (m : ¬hit p x) :
    Mask.toggle (step s p) x = step (Mask.toggle s x) p := by
  funext v
  by_cases h : x=v
  · subst v;simp [step,Mask.toggle,m]
  simp [step,Mask.toggle,h]

theorem specialNext (r : Ring B x y z w) (m : special s x y z w) :
    special (Mask.toggle (Mask.toggle s x) y) y z w x := by
  obtain ⟨_,_,h,v,_⟩ := r.next m
  rw [← h];exact v

theorem tourShift (r : Ring B x y z w) (m : special s x y z w)
    (a : live B s p) (i : ¬hit p x) (j : ¬hit p y) (k : ¬hit p z) (n : ¬hit p w)
    (h : TokenLaws B f) :
    Core.Carries (f s p) (tour f s x y z w) (tour f (step s p) x y z w) := by
  let v := Mask.toggle s x
  have m1 := specialNext r m
  have m2 := specialNext r.rot m1
  simp only [twice] at m2
  have m3 := specialNext r.rot.rot m2
  simp only [twice] at m3
  obtain ⟨e1,a1⟩ := exchangeArrow r m a i j h (Mask.toggle v y) rfl
  obtain ⟨e2,a2⟩ := exchangeArrow r.rot m1 a1 j k h (Mask.toggle v z) (by rw [twice])
  obtain ⟨e3,a3⟩ := exchangeArrow r.rot.rot m2 a2 k n h (Mask.toggle v w) (by rw [twice])
  have e4 := (exchangeArrow r.rot.rot.rot m3 a3 n i h s (by rw [twice];exact twice s x)).1
  unfold Core.Carries tour
  simp only [shiftToggle _ i,shiftToggle _ j,shiftToggle _ k,shiftToggle _ n]
  have sweep {a b c d : G} (h : a + b = c + d) (e : G) : a + (b + e) = c + (d + e) := by
    rw [← add_assoc,h,add_assoc]
  rw [add_assoc,add_assoc,add_assoc,e4,sweep e3,sweep e2,sweep e1]

theorem remote (r : Ring B x y z w) (m : special s x y z w)
    (a : Outer.In A B) (v : Route A s t l)
    (i : ¬A x) (j : ¬A y) (k : ¬A z) (n : ¬A w) (h : TokenLaws B f) :
    Core.Carries (path f s l) (tour f s x y z w) (tour f t x y z w) := by
  induction l generalizing s with
  | nil => rw [show s=t from v.ends];simp [Core.Carries,path]
  | cons p l ih =>
    obtain ⟨b,c⟩ := cutRoute v
    have d (x) (t : ¬A x) : ¬hit p x := by
      rintro (rfl|rfl)
      · exact t b.1
      exact t b.2.1
    have e : special (step s p) x y z w := by
      simpa [step,special,d x i,d y j,d z k,d w n] using m
    exact Core.compose (tourShift r m (p:=p) ⟨a _ b.1,a _ b.2.1,b.2.2⟩
      (d x i) (d y j) (d z k) (d w n) h) (ih e c)
#print axioms remote
end Torque.Patch
