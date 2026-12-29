import Trees
namespace Window
variable {A : Type*} [AddGroup A]

structure Raw (f : Label A) : Prop where
  zero : f 0 0 = 0
  reverse : ∀ u v, f v u = -(f u v)
  tile : ∀ u v w z, cycleOK u v w z = true → circuit f u v w z = 0

def frame (f : Label A) (T : Nat) : Nat → Nat → A
  | 0,_ => 0
  | n+1,u => frame f T n (parent T u) + f (parent T u) u

def change (f : Label A) (a : Nat → A) : Label A :=
  fun u v => a u + (f u v + -a v)

theorem concat (a b c x y : A) :
    (a+(x + -b)) + (b+(y + -c)) = a+((x+y) + -c) := by
  simp only [add_assoc,neg_add_cancel_left]

theorem transform (f : Label A) (a : Nat → A) (u v w z : Nat) :
    circuit (change f a) u v w z = a u + (circuit f u v w z + -a u) := by
  unfold circuit change
  rw [concat,concat,concat]

theorem stable {T : Nat} (ok : shallow T) {f : Label A} (h : Raw f)
    {n u : Nat} (e : up T n u = 0) :
    frame f T (n+1) u = frame f T n u := by
  induction n generalizing u with
  | zero =>
    change u = 0 at e
    subst u; change (0 : A) + f (parent T 0) 0 = 0; rw [ok.2.1,h.zero,add_zero]
  | succ i ih =>
    change up T i (parent T u) = 0 at e
    rw [frame,ih e]
    rfl

theorem normalize {T : Nat} (ok : shallow T) {f : Label A} (h : Raw f) :
    Normal (change f (frame f T 20)) T := by
  constructor
  · rintro u v rfl
    have a := stable ok h (outside ok u)
    rw [frame] at a
    unfold change
    rw [← a,h.reverse u (parent T u)]
    simp only [add_assoc,neg_add_cancel_left,add_neg_cancel]
  · intro u v
    simp only [change,h.reverse u v,neg_add_rev,neg_neg,add_assoc]
  · intro u v w z e
    rw [transform,h.tile u v w z e,zero_add,add_neg_cancel]

#print axioms normalize
end Window
