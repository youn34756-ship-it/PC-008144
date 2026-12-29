import SpineBare
namespace Torque.Spine
open Prune
variable {D E F : List Site} {o w x y z : Site} {p q r t : Hop}
variable {a b c f g : Site} {P : Site → Prop}
variable {base : Patch.Faces}
open PairMoves
open Torque.Star
variable {n k : ℕ} {Z : Patch.Frame (disk D) n} {L U W : List Site}

namespace Chart
variable (c : Chart D a) (s : Single D a)

theorem downRot : (c.rot s).Down ↔ c.East := by simp [Present,Down,East,rot]
theorem eastRot : (c.rot s).East ↔ c.Up := by simp [Present,East,Up,rot,and_comm]
theorem upRot : (c.rot s).Up ↔ c.West := by simp [Present,Up,West,rot]
theorem westRot : (c.rot s).West ↔ c.Down := by simp [Present,West,Down,rot,and_comm]

theorem bareUp (s : Single D a) (m : ¬c.Up) : Bare D (c.atPt (0,1)) (c.atPt (1,1)) := by
  have h := ((c.rot s).rot s).bare (by rw [downRot,eastRot];exact m)
  simpa [rot] using h.swap
theorem bareWest (s : Single D a) (m : ¬c.West) : Bare D (c.atPt (0,1)) (c.atPt (0,0)) := by
  have h := (((c.rot s).rot s).rot s).bare (by rw [downRot,eastRot,upRot];exact m)
  simpa [rot] using h
theorem bareEast (s : Single D a) (m : ¬c.East) : Bare D (c.atPt (1,0)) (c.atPt (1,1)) := by
  simpa [rot] using (c.rot s).bare (by rw [downRot];exact m)

theorem lone (d : Passed D) (cn : Connected (disk D)) (s : Single D a)
    (u : ¬c.Up) (v : ¬c.West) (l : c.Present (-1,1)) (t : c.Present (0,2)) : False := by
  have h : vertexOf a (c.atPt (0,1)) := (c.four _).mpr (.inr (.inr (.inr rfl)))
  have b (y) (i : vertexOf a y) (j : adjacentTo (c.atPt (0,1)) y) :
      Bare D (c.atPt (0,1)) y := by
    rcases (c.four _).mp i with rfl|rfl|rfl|rfl
    · exact c.bareWest s v
    · rw [c.near] at j;exact False.elim ((by decide : radius (0,1) (1,0) ≠ 1) j)
    · exact c.bareUp s u
    exact False.elim (nearNe j rfl)
  have e := (c.near (0,1) (-1,1)).mpr (by decide)
  have f := (c.near (0,1) (0,2)).mpr (by decide)
  have g := nearSwap (c.ring s).cd
  have n : ¬vertexOf a (c.atPt (-1,1)) := by rw [c.four];simp [Corners,c.inj.eq_iff]
  have o : ¬vertexOf a (c.atPt (0,2)) := by rw [c.four];simp [Corners,c.inj.eq_iff]
  have j := (c.ring s).three
  apply d.no
  exact .fork ⟨(c.ring s).four,_,l,_,t,_,j,(nearNe e).symm,(nearNe f).symm,(nearNe g).symm,
    noBranch d cn s h b l t n e f (c.inj.ne (by decide)),
    noBranch d cn s h b t j o f g (c.inj.ne (by decide)),
    fun w => noBranch d cn s h b l j n e g (c.inj.ne (by decide)) w.symm⟩

theorem adj (d : Passed D) (cn : Connected (disk D)) (nt : NontrivialBase (disk D)) (s : Single D a)
    (p : c.Down) (q : c.East) (u : ¬c.Up) (v : ¬c.West)
    (h : c.Present (-1,1) ∨ c.Present (0,2)) : Physical D := by
  rcases h with l|t
  · exact c.solve9 d cn nt s p q l (fun m => v ⟨m,l⟩) (c.lone d cn s u v l)
  let r := ((c.flip.rot s).rot s).rot s
  apply r.solve9 d cn nt s
  · simpa [Present,r,Down,rot,flip,East,and_comm] using q
  · simpa [Present,r,East,rot,flip,Down,and_comm] using p
  · simpa [Present,r,rot,flip] using t
  · simpa [Present,r,rot,flip] using (show ¬c.Present (1,2) from fun b => u ⟨t,b⟩)
  simpa [Present,r,rot,flip] using (show ¬c.Present (-1,1) from fun b => c.lone d cn s u v b t)
#print axioms adj
end Chart
end Torque.Spine
