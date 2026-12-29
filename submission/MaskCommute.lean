import MaskSheet
namespace Torque.Mask
open PairMoves
variable {D : List Site} {a x : Site} {b : Bool} {s w : Bits} {e p : Hop}
    {u v i j : ℕ} {G : Type} [AddGroup G] {f : Bits → Hop → G} {B : Board}

theorem slideHop (law : TokenLaws B f) (c : Covers B a) (m : Act a s b u v p)
    (h : live B (read a s b u) e) (d : apart p e)
    (y : step (read a s b u) e = read a w b i) (z : step (read a s b v) e = read a w b j) :
    label f a s b u v + f (read a s b v) e =
      f (read a s b u) e + label f a w b i j := by
  have n : Act a w b i j p := by
    exact ⟨by rw [← y];exact d.symm.other m.ok,by rw [← y,swapStep _ e p,m.eq,z]⟩
  rw [m.value,n.value,← m.eq,← y,law.commute (m.valid c) h d]

theorem outside (b : Bool) (u : ℕ) (t : x ∉ nine a) (s : Bits) :
    read a (blank a s) b u x = s x := by simp [read,t,blank]

theorem extStep (b : Bool) (u : ℕ) (h : live (PairMoves.beyond D a) s e) :
    step (read a (blank a s) b u) e = read a (blank a (step s e)) b u := by
  funext x
  by_cases m : x ∈ nine a
  · have i : ¬hit e x := by
      rintro (rfl|rfl)
      · exact h.1.2 m
      exact h.2.1.2 m
    simp [step,read,i,m]
  simp [step,blank,read,m]

theorem extSlide (law : TokenLaws (disk D) f) (c : Covers (disk D) a) (b : Bool)
    (h : live (PairMoves.beyond D a) s e) (l : v ∈ Window.moves u) :
    label f a (blank a s) b u v + f (read a (blank a s) b v) e =
      f (read a (blank a s) b u) e + label f a (blank a (step s e)) b u v := by
  obtain ⟨p,m⟩ := realize a (blank a s) b ((moveIff _ _).mp l)
  have d : apart p e := by
    refine (PairMoves.separate (e:=e) (A:=disk (nine a)) ?_ m.ok).symm
    intro x t
    rintro (rfl|rfl)
    · exact h.1.2 t
    exact h.2.1.2 t
  have i : live (disk D) (read a (blank a s) b u) e := by
    rw [live,outside b u h.1.2,outside b u h.2.1.2]
    exact ⟨h.1.1,h.2.1.1,h.2.2⟩
  exact slideHop law c m i d (extStep b u h) (extStep b v h)
#print axioms extSlide
end Torque.Mask
