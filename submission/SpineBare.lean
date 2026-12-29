import SpineSolve
namespace Torque.Spine
open Prune
variable {D E F : List Site} {o w x y z : Site} {p q r t : Hop}
variable {a b c f g : Site} {P : Site → Prop}
variable {base : Patch.Faces}
open PairMoves
open Torque.Star
variable {n k : ℕ} {Z : Patch.Frame (disk D) n} {L U W : List Site}

def Bare (D : List Site) (x y : Site) :=
  ∀ p, src p=x → dst p=y → Full D (dualL p) → Full D (dualR p) → False

theorem Bare.swap (b : Bare D x y) : Bare D y x := by
  intro p i j g h
  exact b (rev p) (by simpa) (by simpa) h (by simpa [dualR,revInvol])

theorem vertexHop (v : vertexOf a x) : ∃ p, src p=x ∧ dualL p=a := by
  obtain ⟨u,w⟩ := a
  rcases v with rfl|rfl|rfl|rfl
  · exact ⟨⟨u,w,.east⟩,rfl,rfl⟩
  · exact ⟨⟨u+1,w,.north⟩,rfl,by simp [dualL]⟩
  · exact ⟨⟨u,w+1,.south⟩,rfl,by simp [dualL]⟩
  exact ⟨⟨u+1,w+1,.west⟩,rfl,by simp [dualL]⟩

theorem noBranch (d : Passed D) (cn : Connected (disk D)) (s : Single D a)
    (v : vertexOf a x) (r : ∀ y, vertexOf a y → adjacentTo x y → Bare D x y)
    (i : y ∈ D) (j : z ∈ D) (n : ¬vertexOf a y) (e : adjacentTo x y)
    (f : adjacentTo x z) (u : y ≠ z) : ¬Joined D x y z := by
  intro h
  obtain ⟨p,rfl,rfl⟩ := vertexHop v
  obtain ⟨q,g,rfl⟩ := e
  obtain ⟨t,k,rfl⟩ := f
  have m := fullIff.mp s.1.1 _ v
  have e : src q ∈ D := g ▸ m
  obtain ⟨o,b⟩ := armEntry d.solid e i (k.trans g.symm)
    (inWing.mpr ⟨j,by rw [← k.trans g.symm];exact (ends t).symm,by rw [g];exact h⟩) u.symm
  obtain ⟨f,l,_,w,_⟩ := entryFace e i b
  have tr : Trim D D := ⟨d.nd,fun _ i => i,cn,d.solid,fun _ _ _ _ _ _ j => j⟩
  obtain ⟨F,z,bl,c⟩ := reduce d tr s.1.1
  have a := c _ s.1.1
  have y₁ : vertexOf (dualL p) (dst p) := (bothEnds p).2
  have y₂ : vertexOf (dualL p) (dst (leftArm p)) :=
    (faceVertices _ _).1.mpr (.inr (.inr (.inl (leftSite p))))
  obtain ⟨l,G,C,H,R⟩ := bl.bend (p:=p) (fullIff.mp a _ v) (fullIff.mp a _ y₁)
    g (fullIff.mp (c _ l) _ w) (fun u => n (u ▸ y₁))
  have a₁ := (dualDiff C p).trans H
  have a₂ := (dualDiff C (leftArm p)).trans
    (R _ rfl (perpendicular p).1 (fun u => n (u ▸ y₂)))
  rw [fanL] at a₂
  by_cases m : winding l (dualR p)=0
  · exact r _ y₂ ⟨leftArm p,rfl,rfl⟩ (leftArm p) rfl rfl
      (includeFace z.sub (filled bl.solid G C (by omega))) (by rw [fanL];exact s.1.1)
  exact r _ y₁ ⟨p,rfl,rfl⟩ p rfl rfl s.1.1 (includeFace z.sub (filled bl.solid G C m))

namespace Chart
variable (c : Chart D a)
theorem under (h : Patch.Ring (disk D) (c.atPt (0,0)) (c.atPt (1,0)) x y) :
    (x=c.atPt (1,1) ∧ y=c.atPt (0,1)) ∨ (x=c.atPt (1,-1) ∧ y=c.atPt (0,-1)) := by
  obtain ⟨⟨u,v⟩,rfl⟩ := c.onto x
  obtain ⟨⟨r,t⟩,rfl⟩ := c.onto y
  have b := (c.near _ _).mp h.bc
  have g := (c.near _ _).mp h.cd
  have d := (c.near _ _).mp h.da
  have i := h.ac
  have j := h.bd
  simp only [radius,ne_eq,c.inj.eq_iff,Prod.mk.injEq] at b g d i j ⊢
  omega

theorem bare (n : ¬c.Down) : Bare D (c.atPt (0,0)) (c.atPt (1,0)) := by
  intro p i j g h
  have l := leftRing g
  have r := rightRing h
  rw [i,j] at l r
  have u : portL p ≠ portR p := by rw [← leftSite,← rightSite];exact (perpendicular p).2.2
  have step {x y} (m : Patch.Ring (disk D) (c.atPt (0,0)) (c.atPt (1,0)) x y) :
      y=c.atPt (0,1) := by
    rcases c.under m with e|⟨rfl,rfl⟩
    · exact e.2
    exact False.elim (n ⟨m.four,m.three⟩)
  exact u ((step l).trans (step r).symm)
end Chart
#print axioms noBranch
end Torque.Spine
