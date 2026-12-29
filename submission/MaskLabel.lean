import MaskMove
namespace Torque.Mask
open scoped Classical
variable {a : Site} {s : Bits} {b : Bool} {u v w z : ℕ} {p q : Hop}
    {G : Type} [AddGroup G] {B : Board} {f : Bits → Hop → G}

noncomputable def label (f : Bits → Hop → G) (a : Site) (s : Bits) (b : Bool) : Window.Label G :=
  fun u v => if h : ∃ p, Act a s b u v p then f (read a s b u) h.choose else 0

theorem Act.value (f : Bits → Hop → G) (m : Act a s b u v p) :
    label f a s b u v = f (read a s b u) p := by
  have i : ∃ q, Act a s b u v q := ⟨p,m⟩
  rw [label,dite_eq_left i,singleUnique i.choose_spec.ok m.ok (i.choose_spec.eq.trans m.eq.symm)]

theorem idle (f : Bits → Hop → G) (a : Site) (s : Bits) (b : Bool) (u : ℕ) :
    label f a s b u u = 0 := by
  have i : ¬ ∃ p, Act a s b u u p := by
    rintro ⟨p,d⟩
    exact (changed _ _ (src p)).mpr (.inl rfl) (congrFun d.eq _)
  rw [label,dite_eq_right i]

def Covers (B : Board) (a : Site) := ∀ x ∈ nine a, B x

theorem Act.valid (d : Act a s b u v p) (i : Covers B a) : live B (read a s b u) p :=
  ⟨i _ d.ok.1,i _ d.ok.2.1,d.ok.2.2⟩

theorem reversed (h : TokenLaws B f) (i : Covers B a) (s : Bits) (b : Bool) (u v : ℕ) :
    label f a s b v u = -label f a s b u v := by
  by_cases t : ∃ p, Act a s b u v p
  · obtain ⟨p,m⟩ := t
    rw [m.value,m.reverse.value,← m.eq,h.undo (m.valid i)]
  have j : ¬ ∃ q, Act a s b v u q := by
    rintro ⟨q,e⟩;exact t ⟨_,e.reverse⟩
  simp [label,t,j]

theorem before (m : Act a s b u v p) (n : Act a s b v w q)
    (i : Covers B a) (d : apart p q) : live B (read a s b u) q := by
  have y := n.valid i
  rw [← m.eq] at y
  have j := d.other y
  rw [← stepReverse _ p,undoStep] at j
  exact j

theorem pairs (h : TokenLaws B f) (i : Covers B a) (s : Bits) (b : Bool)
    (l : Link u v) (m : Link v w) (n : Link w z) (o : Link z u)
    (j : (u ^^^ v) &&& (v ^^^ w) = 0) (k : (w ^^^ z) &&& (z ^^^ u) = 0) :
    label f a s b u v + label f a s b v w = label f a s b u z + label f a s b z w := by
  obtain ⟨p,e⟩ := realize a s b l
  obtain ⟨q,g⟩ := realize a s b m
  obtain ⟨r,c⟩ := realize a s b n
  obtain ⟨t,y⟩ := realize a s b o
  have d := e.separate g j
  have x := y.reverse.separate c.reverse (by rw [Nat.xor_comm u,Nat.xor_comm z w,Nat.and_comm,k])
  rw [e.value,g.value,y.reverse.value,c.reverse.value,← e.eq,← y.reverse.eq]
  exact diamond h (e.valid i) (before e g i d) (y.reverse.valid i)
    (before y.reverse c.reverse i x) d x (by rw [e.eq,g.eq,y.reverse.eq,c.reverse.eq])
#print axioms pairs
end Torque.Mask
