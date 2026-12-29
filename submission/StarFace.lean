import StarField
namespace Torque.Star
open PairMoves
variable {B : Board} {S : Shape} {A : Type} [AddGroup A] {f : Bits → Hop → A}
  {n u v i j k : ℕ} {s t w : Bits} {b : Bool} {p e : Hop} {l : List Hop}
  {E : Patch.Frame B n} {c : Fin n}
variable {L : List Site} {H : ℕ} {P : ℕ → Prop} {E' : Patch.Frame B S.n}
variable {D : List Site} {x y z w : Site}

def Face (S : Shape) (E : Patch.Frame B S.n) : Patch.Faces := fun x y z w =>
  ∃ i j k l, E.pt i=x ∧ E.pt j=y ∧ E.pt k=z ∧ E.pt l=w ∧ orient S i.val j.val k.val l.val

theorem Face.next (m : Face S E' x y z w) : Face S E' y z w x := by
  obtain ⟨i,j,k,l,rfl,rfl,rfl,rfl,o⟩ := m
  refine ⟨_,_,_,_,rfl,rfl,rfl,rfl,?_⟩
  unfold orient at *
  tauto

theorem Face.mixed (m : Face S E' x y z w) (h : Mask.special s x y z w) :
    Mixed (disk (sites E')) s := by
  obtain ⟨i,j,k,l,rfl,rfl,rfl,rfl,_⟩ := m
  exact Mask.diffMixed ((mem E' _).mpr ⟨i,rfl⟩) ((mem E' _).mpr ⟨j,rfl⟩) h.1

theorem physical (E : Patch.Frame B n) (s : Bits) (b : Bool) (f : Bits → Hop → A)
    (i j k l : Fin n) :
    Mask.tour f s (E.pt i) (E.pt j) (E.pt k) (E.pt l) =
      Window.circuit (Patch.lab E f s b) (index E s b)
        (Mask.jump (index E s b) i.val j.val) (Mask.jump (index E s b) i.val k.val)
        (Mask.jump (index E s b) i.val l.val) := by
  have h (j : Fin n) : Mask.toggle (Mask.toggle s (E.pt i)) (E.pt j) =
      Patch.get E s b (Mask.jump (index E s b) i.val j.val) := by
    conv => lhs;rw [← readBack E s b]
    rw [Patch.toggleAt,Patch.toggleAt];rfl
  simp only [Mask.tour,Window.circuit,Patch.lab,h,readBack]

theorem alone (E : Patch.Frame B n) (b : Bool) (i j k l : Fin n)
    (h : Mask.special s (E.pt i) (E.pt j) (E.pt k) (E.pt l)) :
    Mask.lone (index E s b) i.val j.val k.val l.val := by
  cases b <;> simpa [Mask.lone,Mask.special,bit] using h

theorem turn (r : Ready S E' f s) (m : Face S E' x y z w) (h : Mask.special s x y z w) :
    Mask.tour f s x y z w = value S E' f s := by
  obtain ⟨i,j,k,l,rfl,rfl,rfl,rfl,o⟩ := m
  let b := invert S.n (num (sites E') s)
  rw [physical E' s b f i j k l]
  exact (spec r).1 _ (state E' s) _ (turned o (alone E' b i j k l h))

theorem reverseTurn (law : TokenLaws B f) (emb : Patch.Embeds E' S.edges) (p : Proper S)
    (r : Ready S E' f s) (m : Face S E' x w z y) (h : Mask.special s x y z w) :
    Mask.tour f s x y z w = -value S E' f s := by
  obtain ⟨a,c,d⟩ := h
  have q : Mask.special s x w z y := ⟨by rw [← d,← c];exact a,d.symm,c.symm⟩
  rw [← turn r m q]
  obtain ⟨i,j,k,l,rfl,rfl,rfl,rfl,o⟩ := m
  have g := physicalRules law emb s false
  have t := turned o (alone E' false i j k l q)
  obtain ⟨x1,x2,x3,x4⟩ := tourEdges p t
  simp only [tourCode] at x1 x2 x3 x4
  rw [physical E' s false f i l k j,physical E' s false f i j k l]
  unfold Window.circuit
  rw [g.reverse _ _ x4,g.reverse _ _ x3,g.reverse _ _ x2,g.reverse _ _ x1]
  simp only [neg_add_rev,add_assoc]
#print axioms turn
#print axioms reverseTurn
end Torque.Star
