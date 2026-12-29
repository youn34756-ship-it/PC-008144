import SpineTurn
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
def Parallel := ¬c.East ∧ ¬c.West
def Elbow := c.Down ∧ c.East ∧ ¬c.Up ∧ ¬c.West ∧ ¬c.Present (-1,1) ∧ ¬c.Present (0,2)

theorem double (d : Passed D) (cn : Connected (disk D)) (nt : NontrivialBase (disk D))
    (s : Single D a) (bad : ¬Physical D) (p : c.Down) (q : c.East) : c.Elbow := by
  have m : ¬c.Up := by
    intro i
    by_cases j : c.West
    · exact bad (c.solve12 d cn nt s p q i j)
    exact bad (c.solve10 d cn nt s p q i)
  have n : ¬c.West := by
    intro i
    let r := ((c.rot s).rot s).rot s
    apply bad
    exact r.solve10 d cn nt s (by simp only [r,downRot,eastRot,upRot,i])
       (by simp only [r,eastRot,upRot,westRot,p]) (by simp only [r,upRot,westRot,downRot,q])
  exact ⟨p,q,m,n,fun i => bad (c.adj d cn nt s p q m n (.inl i)),
      fun i => bad (c.adj d cn nt s p q m n (.inr i))⟩

theorem choose (d : Passed D) (cn : Connected (disk D)) (nt : NontrivialBase (disk D))
    (s : Single D a) (bad : ¬Physical D) : ∃ z : Chart D a, z.Parallel ∨ z.Elbow := by
  let r := start D a
  by_cases m : ¬r.East ∧ ¬r.West
  · exact ⟨r,.inl m⟩
  by_cases n : ¬r.Up ∧ ¬r.Down
  · exact ⟨r.rot s,.inl (by rw [Parallel,eastRot,westRot];exact n)⟩
  push Not at m n
  by_cases u : r.East
  · by_cases v : r.Up
    · exact ⟨r.rot s,.inr ((r.rot s).double d cn nt s bad ((r.downRot s).mpr u)
        ((r.eastRot s).mpr v))⟩
    exact ⟨r,.inr (r.double d cn nt s bad (n v) u)⟩
  have w := m u
  by_cases v : r.Up
  · refine ⟨(r.rot s).rot s,.inr (double _ d cn nt s bad ?_ ?_)⟩
    · rwa [downRot,eastRot]
    rwa [eastRot,upRot]
  refine ⟨((r.rot s).rot s).rot s,.inr (double _ d cn nt s bad ?_ ?_)⟩
  · rwa [downRot,eastRot,upRot]
  rw [eastRot,upRot,westRot];exact n v
end Chart

theorem finalCases (d : Passed D) (cn : Connected (disk D)) (nt : NontrivialBase (disk D))
    (bad : ¬Physical D) :
    ∃ a, Single D a ∧ ∃ c : Chart D a, c.Parallel ∨ c.Elbow := by
  obtain ⟨a,s,_⟩ := remaining d cn nt bad
  exact ⟨a,s,Chart.choose d cn nt s bad⟩
#print axioms finalCases
end Torque.Spine
