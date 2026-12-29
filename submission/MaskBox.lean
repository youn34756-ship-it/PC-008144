import MaskCircuit
namespace Torque.Mask
open PairMoves
variable {a : Site} {s : Bits} {p q r t : Hop}
    {G : Type} [AddGroup G] {f : Bits → Hop → G} {B : Board}

theorem tokenCase (f : Bits → Hop → G) (h : Box q r t p)
    (e : Route (disk (nine a)) s s [r,t,p,rev q]) :
    src q ∈ nine a ∧ dst q ∈ nine a ∧ src t ∈ nine a ∧ dst t ∈ nine a ∧
    0 < num (nine a) s ∧ special s (src q) (src t) (dst t) (dst q) ∧
    path f s [r,t,p,rev q] = circle f a s (src q) (src t) (dst t) (dst q) := by
  obtain ⟨m,k⟩ := cutRoute e
  obtain ⟨n,k⟩ := cutRoute k
  obtain ⟨o,_⟩ := cutRoute k
  have d := (mixedIff.mp (mixedEdge (P:=disk (nine a)) m m.1 m.2.1).1).1
  refine ⟨h.start ▸ m.1,h.finish ▸ o.2.1,n.1,n.2.1,d,?_,?_⟩
  · have x : ¬hit r (dst t) := by rw [h.right]; exact h.across.symm _ (.inl rfl)
    have y : ¬hit r (dst p) := h.across.symm _ (.inr rfl)
    have z : ¬hit t (dst p) := by rw [h.finish];exact h.opposite _ (.inr rfl)
    have u := n.2.2.2
    have v := o.2.2.2
    simp only [step,x,y,z,↓reduceIte] at u v
    simp [special,← h.start,← h.left,← h.finish,m.2.2.1,m.2.2.2,u,v]
  unfold circle
  rw [fourSteps f (inverted (num (nine a) s)) e,follow _ o,follow _ n,follow _ m,
    h.start,h.left,← h.right,h.finish,jumpChain,jumpChain]

theorem holeCase (f : Bits → Hop → G) (h : Box q r t p)
    (e : Route (disk (nine a)) s s [p,t,r,rev q]) :
    src q ∈ nine a ∧ dst q ∈ nine a ∧ src t ∈ nine a ∧ dst t ∈ nine a ∧
    0 < num (nine a) s ∧ special s (dst q) (dst t) (src t) (src q) ∧
    path f s [p,t,r,rev q] = circle f a s (dst q) (dst t) (src t) (src q) := by
  obtain ⟨m,k⟩ := cutRoute e
  obtain ⟨n,k⟩ := cutRoute k
  obtain ⟨o,_⟩ := cutRoute k
  have d := (mixedIff.mp (mixedEdge (P:=disk (nine a)) m m.1 m.2.1).1).1
  refine ⟨h.start ▸ o.1,h.finish ▸ m.2.1,n.1,n.2.1,d,?_,?_⟩
  · have x : ¬hit p (src t) := by rw [← h.left]; exact h.across _ (.inr rfl)
    have y : ¬hit p (src r) := h.across _ (.inl rfl)
    have z : ¬hit t (src r) := by rw [h.start];exact h.opposite _ (.inl rfl)
    have u := n.2.2.1
    have v := o.2.2.1
    simp only [step,x,y,z,↓reduceIte] at u v
    simp [special,← h.start,h.right,← h.finish,m.2.2.1,m.2.2.2,u,v]
  unfold circle
  rw [fourSteps f (inverted (num (nine a) s)) e,follow _ o,follow _ n,follow _ m,
    h.start,h.left,← h.right,h.finish,jumpSymm _ (idx a (dst t)) (idx a (dst q)),
    jumpSymm _ (idx a (src t)) (idx a (dst t)),jumpSymm _ (idx a (src q)) (idx a (src t)),
    jumpChain,jumpChain]
#print axioms holeCase
end Torque.Mask
