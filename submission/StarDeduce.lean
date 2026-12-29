import StarShape
namespace Torque.Star
open Window
variable {A : Type} [AddGroup A] {f : Label A} {g : A} {S : Shape}
  {T u v w z k c : ℕ} {i j l : Int}

def parent (T u : ℕ) := (T >>> (12*u)) % 4096
def climb (T : ℕ) : ℕ → ℕ → ℕ
  | 0,u => u
  | n+1,u => climb T n (parent T u)
def frame (f : Label A) (T : ℕ) : ℕ → ℕ → A
  | 0,_ => 0
  | n+1,u => if parent T u = 0 then 0 else frame f T n (parent T u) + f (parent T u) u

theorem stable (f : Label A) {n : ℕ} (h : parent T 0 = 0) (e : climb T n u = 0) :
    frame f T (n+1) u = frame f T n u := by
  induction n generalizing u with
  | zero => change u=0 at e;rw [e];simp [frame,h]
  | succ n ih =>
    change climb T n (parent T u) = 0 at e
    rw [frame,ih e]
    rfl

structure Tree (S : Shape) (T : ℕ) (f : Label A) : Prop extends Rules S f where
  zero : ∀ u v, parent T u=v → v≠0 → climb T 24 u=0 → Patch.Step S.edges u v → f u v=0

theorem normalize (h : Rules S f) (t : parent T 0=0) :
    Tree S T (change f (frame f T 24)) := by
  refine ⟨changedRules h _,?_⟩
  rintro u v rfl n m e
  have a := stable f t m
  rw [frame,ite_eq_right n] at a
  unfold change
  rw [← a,h.reverse _ _ e]
  simp only [add_assoc,neg_add_cancel_left,add_neg_cancel]

theorem treeEdge (h : Tree S T f) (g : A) (u v : ℕ)
    (m : parent T u=v) (n : v≠0) (z : climb T 24 u=0) (e : Patch.Step S.edges u v) :
    Has g f u v 0 := by
  unfold Has
  rw [h.zero _ _ m n z e,zero_zsmul]

theorem back (h : Tree S T f) (a : Has g f u v i) (p : Patch.Step S.edges u v) :
    Has g f v u (-i) := by
  unfold Has at *
  rw [h.reverse _ _ p,a,neg_zsmul]

theorem solve (h : Tree S T f) (a : Has g f v w i) (b : Has g f w z j)
    (d : Has g f z u l) (p : Patch.Cycle S.edges u v w z) :
    Has g f u v (-(i+(j+l))) := by
  have r := h.tile _ _ _ _ p
  rw [h.reverse _ _ p.2.2.2.1,h.reverse _ _ p.2.2.1] at r
  unfold Has at *
  rw [neg_zsmul,add_zsmul,add_zsmul,← a,← b,← d]
  apply eq_neg_of_add_eq_zero_left
  rw [← add_assoc,r]
  simp only [add_assoc,neg_add_cancel_left,neg_add_cancel]

theorem fromTour (a : Has g f v w i) (b : Has g f w z j) (d : Has g f z u l)
    (p : circuit f u v w z = g) : Has g f u v (1+ -(i+(j+l))) := by
  unfold Has at *
  rw [add_zsmul,one_zsmul,neg_zsmul,add_zsmul,add_zsmul,← a,← b,← d]
  rw [← p]
  unfold circuit
  rw [add_neg_cancel_right]

theorem roll (a : Has g f u v i) (p : circuit f u v w z = g) :
    circuit f v w z u = g := by
  have c : f u v + g = g + f u v := by rw [a]; exact (AddCommute.refl g).zsmul_left i
  apply add_left_cancel (a:=f u v)
  rw [c,← p]
  simp only [circuit,add_assoc]

variable {b : ℕ → A}
theorem marked (h : Mark S k c f b) (u v w z : ℕ)
    (i : weight S u=k ∧ u<2^S.n ∧ (v,w,z) ∈ turns S u ∧ u.testBit c=false ∧
      Window.avoids (v,w,z) c) : circuit f u v w z = b u :=
  h.turn u i.1 i.2.1 _ i.2.2.1 i.2.2.2.1 i.2.2.2.2

theorem along (h : Mark S k c f b) (a : Has g f u v i) (e : b u=g)
    (p : weight S u=k ∧ u<2^S.n ∧ Patch.Step S.edges u v ∧
      u.testBit c=false ∧ v.testBit c=false) : b v=g := by
  have m := h.edge u v p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
  unfold Core.Carries at m
  rw [a,e] at m
  exact add_left_cancel (m.symm.trans (show g + i • g = i • g + g from
    (AddCommute.refl g).zsmul_right i))
#print axioms normalize
#print axioms solve
#print axioms along
end Torque.Star
