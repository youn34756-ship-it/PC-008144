import MaskJump
namespace Torque.Mask
open PairMoves
variable {a x y z w : Site} {s : Bits} {p q r t : Hop}
    {G : Type} [AddGroup G] {f : Bits → Hop → G} {B : Board}

theorem fourSteps (f : Bits → Hop → G) (b : Bool)
    (h : Route (disk (nine a)) s s [p,q,r,t]) :
    path f s [p,q,r,t] = Window.circuit (label f a (blank a s) b)
      (index a s b) (index a (step s p) b) (index a (step (step s p) q) b)
      (index a (step (step (step s p) q) r) b) := by
  obtain ⟨m,h⟩ := cutRoute h
  obtain ⟨n,h⟩ := cutRoute h
  obtain ⟨o,h⟩ := cutRoute h
  obtain ⟨v,h⟩ := cutRoute h
  have e : step (step (step (step s p) q) r) t = s := h.ends
  have l := hopLabel f b n
  have i := hopLabel f b o
  have j := hopLabel f b v
  rw [same m] at l
  rw [same n,same m] at i
  rw [same o,same n,same m,e] at j
  rw [Window.circuit,hopLabel f b m,l,i,j]
  simp [path]

theorem oppositeTurn (h : TokenLaws B f) (d : Covers B a) (s : Bits) (b : Bool) (i j k l : ℕ) :
    Window.circuit (label f a s b) i j k l = -Window.circuit (label f a s b) i l k j := by
  rw [Window.circuit,Window.circuit,reversed h d s b j i,reversed h d s b k j,
    reversed h d s b l k,reversed h d s b i l]
  simp only [neg_add_rev,add_assoc]

def special (s : Bits) (x y z w : Site) := s x ≠ s y ∧ s y = s z ∧ s z = s w

noncomputable def circle (f : Bits → Hop → G) (a : Site) (s : Bits) (x y z w : Site) :=
  let b := inverted (num (nine a) s)
  let u := index a s b
  let i := idx a x
  Window.circuit (label f a (blank a s) b) u (jump u i (idx a y))
    (jump u i (idx a z)) (jump u i (idx a w))

theorem ccwValue (j : Ready f s a) (d : 0 < num (nine a) s)
    (m : x ∈ nine a) (n : y ∈ nine a) (o : z ∈ nine a) (p : w ∈ nine a)
    (h : special s x y z w) (r : positive a x y z w) :
    circle f a s x y z w = value f s a := by
  let b := inverted (num (nine a) s)
  have l : lone (index a s b) (idx a x) (idx a y) (idx a z) (idx a w) := by
    rw [lone,indexBit _ _ m,indexBit _ _ n,indexBit _ _ o,indexBit _ _ p]
    cases b <;> simpa [special] using h
  exact (genSpec j).turn _ (state a s _ rfl d) _ (isTurn r l)

theorem cwValue (law : TokenLaws B f) (c : Covers B a) (j : Ready f s a)
    (d : 0 < num (nine a) s)
    (m : x ∈ nine a) (n : y ∈ nine a) (o : z ∈ nine a) (p : w ∈ nine a)
    (h : special s x y z w) (r : positive a x w z y) :
    circle f a s x y z w = -value f s a := by
  have e : special s x w z y := by
    obtain ⟨u,v,t⟩ := h
    exact ⟨by rw [← t,← v]; exact u,t.symm,v.symm⟩
  rw [← ccwValue j d m p o n e r]
  exact oppositeTurn law c _ _ _ _ _ _
#print axioms ccwValue
end Torque.Mask
