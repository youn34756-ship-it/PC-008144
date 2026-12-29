import FrameRead
namespace Torque.Patch
open Mask
open scoped Classical
variable {B : Board} {G : Type} [AddGroup G] {f : Bits → Hop → G}
  {n : ℕ} {E : Frame B n} {s : Bits} {b : Bool} {x : Site} {p q : Hop} {u v w z : ℕ}

noncomputable def lab (E : Frame B n) (f : Bits → Hop → G) (s : Bits) (b : Bool) :
    Window.Label G := fun u v => arrow f (get E s b u) (get E s b v)

theorem Act.mark (d : Act E s b u v p) (m : hit p x) :
    ∃ i, E.pt i=x ∧ (u ^^^ v).testBit i.val = true := by
  have a : get E s b u x ≠ get E s b v x := by
    rw [← d.eq];exact Ne.symm ((changed _ _ _).mpr m)
  by_cases h : ∃ i, E.pt i=x
  · obtain ⟨i,rfl⟩ := h
    refine ⟨i,rfl,(diff _ _ _).mpr ?_⟩
    rw [atNode,atNode] at a
    cases b <;> simpa using a
  rw [fixed h,fixed h] at a; contradiction

theorem Act.separate (d : Act E s b u v p) (e : Act E s b w z q)
    (k : (u ^^^ v) &&& (w ^^^ z) = 0) : apart p q := by
  intro x m n
  obtain ⟨i,r,l⟩ := d.mark m
  obtain ⟨j,t,h⟩ := e.mark n
  have eq := E.inj (t.trans r.symm)
  subst j
  have y := congrArg (fun a : ℕ => a.testBit i.val) k
  simp [Nat.testBit_and,l,h] at y

theorem Act.before (m : Act E s b u v p) (h : Act E s b v w q) (d : apart p q) :
    live B (get E s b u) q := by
  have t := h.ok
  rw [← m.eq] at t
  have y := d.other t
  rw [← stepReverse _ p,undoStep] at y
  exact y

def Walk (E : Frame B n) (s : Bits) (b : Bool) (u v : ℕ) := ∃ p, Act E s b u v p

theorem inverse (h : TokenLaws B f) (d : Walk E s b u v) :
    lab E f s b v u = -lab E f s b u v := by
  obtain ⟨_,m⟩ := d
  unfold lab
  rw [m.weight,m.reverse.weight,← m.eq,h.undo m.ok]

theorem pairs (h : TokenLaws B f) (l : Walk E s b u v) (m : Walk E s b v w)
    (n : Walk E s b w z) (o : Walk E s b z u)
    (j : (u ^^^ v) &&& (v ^^^ w) = 0) (k : (w ^^^ z) &&& (z ^^^ u) = 0) :
    lab E f s b u v + lab E f s b v w = lab E f s b u z + lab E f s b z w := by
  obtain ⟨p,e⟩ := l
  obtain ⟨q,g⟩ := m
  obtain ⟨r,c⟩ := n
  obtain ⟨t,y⟩ := o
  have d := e.separate g j
  have x := y.reverse.separate c.reverse (by rw [Nat.xor_comm u,Nat.xor_comm z w,Nat.and_comm,k])
  unfold lab
  rw [e.weight,g.weight,y.reverse.weight,c.reverse.weight,← e.eq,← y.reverse.eq]
  exact Mask.diamond h e.ok (e.before g d) y.reverse.ok (y.reverse.before c.reverse x) d x
    (by rw [e.eq,g.eq,y.reverse.eq,c.reverse.eq])

def Step (sides : List ℕ) (u v : ℕ) := u ^^^ v ∈ sides ∧ Window.hop u (u ^^^ v) = true
instance (e : List ℕ) (u v : ℕ) : Decidable (Step e u v) := by unfold Step;infer_instance

def Cycle (sides : List ℕ) (u v w z : ℕ) :=
  Step sides u v ∧ Step sides v w ∧ Step sides w z ∧ Step sides z u ∧
    (((u ^^^ v) &&& (v ^^^ w) = 0 ∧ (w ^^^ z) &&& (z ^^^ u) = 0) ∨
     ((v ^^^ w) &&& (w ^^^ z) = 0 ∧ (z ^^^ u) &&& (u ^^^ v) = 0))
instance (e : List ℕ) (u v w z : ℕ) : Decidable (Cycle e u v w z) := by
  unfold Cycle;infer_instance

def Embeds (E : Frame B n) (edges : List ℕ) :=
  ∀ a ∈ edges, ∃ i j, adjacentTo (E.pt i) (E.pt j) ∧ a=Mask.edge i.val j.val

variable {edges : List ℕ}
theorem Embeds.move (e : Embeds E edges) (s : Bits) (b : Bool) (h : Step edges u v) :
    Walk E s b u v := by
  obtain ⟨i,j,d,l⟩ := e _ h.1
  exact chooseHop s b i j d l h.2

theorem Embeds.swap (e : Embeds E edges) (s : Bits) (b : Bool) (h : TokenLaws B f)
    (m : Cycle edges u v w z) :
    lab E f s b u v + lab E f s b v w = lab E f s b u z + lab E f s b z w := by
  obtain ⟨i,j,k,l,d⟩ := m
  have a := e.move s b i
  have c := e.move s b j
  have y := e.move s b k
  have r := e.move s b l
  rcases d with ⟨d1,d2⟩|⟨d1,d2⟩
  · exact pairs h a c y r d1 d2
  have g := pairs h c y r a d1 d2
  rw [inverse h a] at g
  apply add_right_cancel (b:=lab E f s b w z)
  rw [add_assoc,g,← add_assoc,add_neg_cancel,zero_add,inverse h y]
  simp
#print axioms Embeds.swap
end Torque.Patch
