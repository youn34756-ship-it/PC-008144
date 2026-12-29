import RimReserve
namespace Torque.Patch
open Mask PairMoves
variable {D L : List Site} {x y z w : Site} {E : Frame (disk D) 6}
    {g : Motion (disk D)} {p q r t : Hop}

theorem redirect (nd : D.Nodup) (bal : Balanced D) (c : Central g)
    (h : Embeds E grid) (k : Ring (disk D) (E.pt 1) (E.pt 4) (E.pt 3) (E.pt 0))
    (z : Reserve D E L) (o : Sound (disk D) g (E.pt 5) (E.pt 4) (E.pt 1) (E.pt 2)) :
    Sound (disk D) g (E.pt 1) (E.pt 4) (E.pt 3) (E.pt 0) := by
  intro s u m
  obtain ⟨t,l,r,i,j,n⟩ := z.place nd bal u m
  have a := remote k m z.zone.sub r z.a z.b z.c z.d (detectorLaws _)
  obtain ⟨p,f,e,v⟩ := h.physical (detectorLaws _) i j n
  have y := ((subroute r z.zone.sub).app (Route.single f)).reach.mp u
  exact carryBack c (Core.compose a v) (o y e)

abbrev Faces := Site → Site → Site → Site → Prop

inductive RimSpan (D : List Site) (base : Faces) : Site → Site → Site → Site → Prop where
  | here {x y z w : Site} : base x y z w → RimSpan D base x y z w
  | turn {x y z w : Site} : Ring (disk D) x y z w → RimSpan D base y z w x → RimSpan D base x y z w
  | across {E : Frame (disk D) 6} {L : List Site} :
      Embeds E grid → Ring (disk D) (E.pt 1) (E.pt 4) (E.pt 3) (E.pt 0) →
      Reserve D E L → RimSpan D base (E.pt 5) (E.pt 4) (E.pt 1) (E.pt 2) →
      RimSpan D base (E.pt 1) (E.pt 4) (E.pt 3) (E.pt 0)

def Exhausts (D : List Site) (base : Faces) :=
  ∀ {q r t p}, Box q r t p → src q ∈ D → dst q ∈ D → src t ∈ D → dst t ∈ D →
    RimSpan D base (src q) (src t) (dst t) (dst q) ∧
    RimSpan D base (dst q) (dst t) (src t) (src q)

variable {base : Faces}
theorem RimSpan.valid (nd : D.Nodup) (bal : Balanced D) (c : Central g)
    (h : ∀ {i j k l}, base i j k l → Sound (disk D) g i j k l)
    (r : RimSpan D base x y z w) : Sound (disk D) g x y z w := by
  induction r with
  | here v => exact h v
  | turn f _ ih => exact rotate c f ih
  | across i j k _ ih => exact redirect nd bal c i j k ih

theorem squareWindow (b : Box q r t p) :
    src q ∈ nine (src q) ∧ dst q ∈ nine (src q) ∧
    src t ∈ nine (src q) ∧ dst t ∈ nine (src q) := by
  rcases otherSide b with ⟨i,j⟩|⟨i,j⟩ <;> rw [i,j] <;>
    obtain ⟨x,y,d⟩ := q <;> cases d <;>
    simp [nineExact,InWindow,src,dst,portL,portR,dx,dy,rev,opp] <;> omega

theorem everyRim (nd : D.Nodup) (bal : Balanced D) (c : Central g)
    (h : ∀ {i j k l}, base i j k l → Sound (disk D) g i j k l) (cover : Exhausts D base) :
    RimCyclic (disk D) (detector (disk D)) g := by
  intro s q r t p u b v
  obtain ⟨x,y,z,w⟩ := squareWindow b
  have f := boxSites (P:=disk (nine (src q))) b x y z w
  constructor
  · intro m
    obtain ⟨l,k⟩ := boxInside b (Or.inl m)
    have a := (cover b v.1 v.2.1 l k).1
    obtain ⟨_,_,_,_,_,j,e⟩ := tokenCase (detector (disk D)) b (localize (rimRoute s b v m) f.1)
    rw [e,physicalCircle _ _ x z w y]
    exact a.valid nd bal c h u j
  intro m
  obtain ⟨l,k⟩ := boxInside b (Or.inr m)
  have a := (cover b v.1 v.2.1 l k).2
  obtain ⟨_,_,_,_,_,j,e⟩ := holeCase (detector (disk D)) b (localize (holeRoute s b v m) f.2)
  rw [e,physicalCircle _ _ y w z x]
  exact a.valid nd bal c h u j
#print axioms everyRim
end Torque.Patch
