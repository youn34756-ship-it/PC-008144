import SpineSplit
namespace Torque.Spine
open Prune
variable {D E F : List Site} {o w x y z : Site} {p q r t : Hop}
variable {a b c f g : Site} {P : Site → Prop}
variable {base : Patch.Faces}
open PairMoves
open Torque.Star
variable {n k : ℕ} {Z : Patch.Frame (disk D) n} {L U W : List Site}

variable {e f u v : Hop}

theorem otherPair (d : Passed D) (g : Guard D e x) (b : Box e r q t)
    (i : src q ∈ D) (j : dst q ∈ D) :
    (Hub D (src q) ∧ Hub D (dst q)) ∨
      (src q ∈ bag D e x ∧ dst q ∈ bag D e x) := by
  have h := g.2.2
  have a : ¬hit e (src q) := fun u => b.opposite _ u (.inl rfl)
  have c : ¬hit e (dst q) := fun u => b.opposite _ u (.inr rfl)
  by_cases k : src q ∈ componentOff D e x
  · left
    have both {a} (s : Full D a) (u : vertexOf a (src e)) (v : vertexOf a (dst e))
        (w : vertexOf a (src q)) (z : vertexOf a (dst q)) :
        Hub D (src q) ∧ Hub D (dst q) := by
      have l : Centre D a := by
        refine ⟨s,?_⟩
        intro p y t
        rcases (g.1.core d).2 p y t with m|m
        · rcases (g.2.1.core d).2 p y t with n|n
          · have atEnd (o) (r : hit p o) : hit e o := by
              have y := ends e
              unfold hit at *;grind
            obtain ⟨o,a₁,a₂⟩ := h.meet t d.nd d.bal (fun r => (t.member d.nd r).2 m)
            refine ⟨_,w,?_⟩
            apply h.connected d.nd (fun z => z ∈ componentOff D p y) _ o a₁ a₂ _ k
            intro q _ j l
            have b := h.member d.nd j
            exact t.step d.nd l b.1 (fun c => b.2 (atEnd _ c)) ⟨q,rfl,rfl⟩
          exact ⟨_,v,n⟩
        exact ⟨_,u,m⟩
      exact ⟨⟨_,l,w⟩,⟨_,l,z⟩⟩
    rcases otherSide b with ⟨e₁,e₂⟩|⟨e₁,e₂⟩
    · apply both (a:=dualL e) _ (bothEnds e).1 (bothEnds e).2
        ((faceVertices e _).1.mpr (.inr (.inr (.inl e₁)))) ((faceVertices e _).1.mpr (.inr (.inr (.inr e₂))))
      apply fullIff.mpr
      intro y v
      rcases (faceVertices _ _).1.mp v with rfl|rfl|rfl|rfl
      · exact h.a
      · exact h.b
      · rwa [e₁] at i
      rwa [e₂] at j
    apply both (a:=dualR e) _ (sidesTouch e).1.2 (sidesTouch e).2.2
      ((faceVertices e _).2.mpr (.inr (.inr (.inl e₁)))) ((faceVertices e _).2.mpr (.inr (.inr (.inr e₂))))
    apply fullIff.mpr
    intro y v
    rcases (faceVertices _ _).2.mp v with rfl|rfl|rfl|rfl
    · exact h.a
    · exact h.b
    · rwa [e₁] at i
    rwa [e₂] at j
  exact .inr ⟨(inBag d h).mpr ⟨⟨i,a⟩,k⟩,
    (inBag d h).mpr ⟨⟨j,c⟩,fun n => k (h.step d.nd n i a (nearSwap ⟨q,rfl,rfl⟩))⟩⟩

theorem pay (d : Passed D) (g : Guard D e x) (i : src q ∈ D) (j : dst q ∈ D)
    (m : apart p q) (k : rewired p q u v) (a : Uses e p) :
    Central D p q ∨ (src q ∈ bag D e x ∧ dst q ∈ bag D e x) := by
  have b : Hub D (src p) ∧ Hub D (dst p) := by
    rcases a with ⟨l,r⟩|⟨l,r⟩ <;> rw [l,r]
    · exact ⟨g.1,g.2.1⟩
    exact ⟨g.2.1,g.1⟩
  rcases asBox k m a with y|y
  · have w := otherPair d g y j (by simpa)
    simp only [revSrc,revDst] at w
    exact w.imp (fun h => ⟨b.1,b.2,h.2,h.1⟩) And.symm
  exact (otherPair d g y i j).imp_left (fun h => ⟨b.1,b.2,h⟩)

theorem hush (d : Passed D) (g : Guard D e x) (a : src p ∈ D) (b : dst p ∈ D)
    (i : src q ∈ D) (j : dst q ∈ D) (m : apart p q) (k : rewired p q u v)
    (n : ¬Central D p q) : Silent (bag D e x) e p q u v := by
  have away {r} (w : ¬Uses e r) : direction e r=0 := by
    rw [Uses,not_or] at w
    simp [direction,w.1,w.2]
  by_cases h : Uses e p
  · have l := (pay d g i j m k h).resolve_left n
    exact .inr ⟨.inr l.1,.inr l.2⟩
  by_cases t : Uses e q
  · have z : rewired q p v u := ⟨k.2.1,k.1,k.2.2.2,k.2.2.1⟩
    have l := (pay d g a b m.symm z t).resolve_left (fun r => n ⟨r.2.2.1,r.2.2.2,r.1,r.2.1⟩)
    exact .inr ⟨.inl l.1,.inl l.2⟩
  have r := k.apartOther m
  have z : rewired u v p q := ⟨k.1.symm,k.2.1.symm,k.2.2.2.symm,k.2.2.1.symm⟩
  by_cases w : Uses e u
  · have l := pay d g (k.2.1 ▸ i : src v ∈ D) (k.2.2.1 ▸ b : dst v ∈ D) r z w
    rw [Central,← k.1,← k.2.1,← k.2.2.1,← k.2.2.2] at l
    exact .inr ⟨.inr (l.resolve_left (fun e => n ⟨e.1,e.2.2.2,e.2.2.1,e.2.1⟩)).1,
      .inl (l.resolve_left (fun e => n ⟨e.1,e.2.2.2,e.2.2.1,e.2.1⟩)).2⟩
  by_cases y : Uses e v
  · have z' : rewired v u q p := ⟨z.2.1,z.1,z.2.2.2,z.2.2.1⟩
    have l := pay d g (k.1 ▸ a : src u ∈ D) (k.2.2.2 ▸ j : dst u ∈ D) r.symm z' y
    rw [Central,← k.1,← k.2.1,← k.2.2.1,← k.2.2.2] at l
    have o := l.resolve_left (fun e => n ⟨e.2.2.1,e.2.1,e.1,e.2.2.2⟩)
    exact .inr ⟨.inl o.1,.inr o.2⟩
  exact .inl (by simp [curl,away h,away t,away w,away y])
#print axioms hush
end Torque.Spine
