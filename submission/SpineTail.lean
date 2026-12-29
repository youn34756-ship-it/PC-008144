import SpineChart
namespace Torque.Spine
open Prune
variable {D E F : List Site} {o w x y z : Site} {p q r t : Hop}
variable {a b c f g : Site} {P : Site → Prop}
variable {base : Patch.Faces}
open PairMoves
open Torque.Star
variable {n k : ℕ} {Z : Patch.Frame (disk D) n} {L U W : List Site}

namespace Chart
variable (c : Chart D a)
def Present (x : Site) := c.atPt x ∈ D

theorem west (d : Passed D) (s : Single D a)
    (l : c.Present (-1,1)) (b : ¬c.Present (-1,0)) (t : ¬c.Present (0,2)) :
    ¬Joined D (c.atPt (0,1)) (c.atPt (1,1)) (c.atPt (-1,1)) := by
  intro h
  obtain ⟨p,i,j⟩ := (c.near (0,1) (-1,1)).mpr (by decide)
  obtain ⟨q,u,v⟩ := (c.ring s).rot.rot.rot.da |> nearSwap
  have m := (c.ring s).four
  have n := (c.ring s).three
  unfold Present at l
  rw [← i] at m h
  rw [← j] at l h
  rw [← v] at n h
  obtain ⟨_,r,y,z,g,rfl,f,k⟩ := armEntry d.solid m l (u.trans i.symm)
    (inWing.mpr ⟨n,by rw [i,v];exact c.inj.ne (by decide),h.symm⟩)
    (by rw [v,j];exact c.inj.ne (by decide))
  obtain ⟨x,hx⟩ := c.onto (src y)
  obtain ⟨w,hw⟩ := c.onto (dst y)
  have e := (c.near (0,1) x).mp ⟨r,g.start.trans i,g.left.trans hx.symm⟩
  have a := (c.near x w).mp ⟨y,hx.symm,hw.symm⟩
  have o := (c.near w (-1,1)).mp ⟨z, g.right.symm.trans hw.symm,g.finish.trans j⟩
  have r₁ : x ≠ (-1,1) := fun e => g.opposite _ (.inr rfl) (.inl (by rw [j,← hx,e]))
  have r₂ : w ≠ (0,1) := fun e => g.opposite _ (.inl rfl) (.inr (by rw [i,← hw,e]))
  have alt : x=(0,2) ∨ w=(-1,0) := by
    cases x;cases w
    simp only [radius,ne_eq,Prod.mk.injEq] at e a o r₁ r₂ ⊢
    omega
  rcases alt with rfl|rfl
  · exact t (hx.symm ▸ f : c.atPt _ ∈ D)
  exact b (hw.symm ▸ k : c.atPt _ ∈ D)

theorem tail (d : Passed D) (cn : Connected (disk D)) (s : Single D a)
    (l : c.Present (-1,1)) (b : ¬c.Present (-1,0)) (t : ¬c.Present (0,2)) {Z : Patch.Frame (disk D) 9}
    (o : Z.pt 3 = c.atPt (0,1)) (e : Z.pt 6 = c.atPt (1,1)) (w : Z.pt 0 = c.atPt (-1,1)) :
    Wall Z [3,6,0] := by
  obtain ⟨p,i,j⟩ := nearSwap (c.ring s).cd
  obtain ⟨x,h⟩ := goodEdge (p:=p) d cn
    (by rw [i,c.hub s];exact .inr (.inr (.inr rfl)))
    (by rw [j,c.hub s];exact .inr (.inr (.inl rfl)))
  refine ⟨p,x,⟨by rw [i,c.hub s];exact .inr (.inr (.inr rfl)),
    by rw [j,c.hub s];exact .inr (.inr (.inl rfl)),h⟩,?_⟩
  intro y m r
  simp at m
  rcases m with rfl|rfl|rfl
  · exact (h.member d.nd r).2 (.inl (i.trans o.symm))
  · exact (h.member d.nd r).2 (.inr (j.trans e.symm))
  apply c.west d s l b t
  rw [← i,← j,← w]
  exact toward d h r
#print axioms tail
end Chart
end Torque.Spine
