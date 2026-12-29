import Separation
import TwoEdges
namespace Torque
variable {D : List Site}

/-- Three tests phrased only in terms of sites, grid adjacency and cardinalities. -/
inductive Obstructed (D : List Site) : Prop where
  | fork {o} : ThreeComponents D o → Obstructed D
  | neck {q} : NeckFailure D q → Obstructed D
  | twin {e f r t p A C} : Box e r t p → OuterSplit D A C e t → Side (disk D) e A →
      Side (disk D) f C → Paired D A C e f → A.length + 2 = (D.filter color).length →
      C.length + 2 = (D.filter color).length → 2 ≤ C.length → Obstructed D

theorem Obstructed.fails (h : Obstructed D) (nd : D.Nodup) (bal : Balanced D)
    (conn : Connected (disk D)) : ¬ Complete nd := by
  cases h with
  | fork j => exact forkObstruction nd bal conn j
  | neck j => exact neckObstruction j nd bal conn
  | twin b sp l k m x y sz => exact twinObstruction nd bal conn b sp l k m x y sz

theorem Obstructed.tilings (h : Obstructed D) (nd : D.Nodup) (bal : Balanced D)
    (conn : Connected (disk D)) (nt : NontrivialBase (disk D)) :
    ∃ L R, Cylinder (disk D) L ∧ Cylinder (disk D) R ∧
      L.length = heightTest D ∧ R.length = heightTest D ∧ twist L = twist R ∧
      ¬Linked (disk D) L R :=
  witness nd bal conn nt (h.fails nd bal conn)
#print axioms Obstructed.fails
#print axioms Obstructed.tilings
end Torque
