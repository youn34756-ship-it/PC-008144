import StarCriterion
import StarLayers9
import StarLayers10
import StarLayers12
namespace Torque.Star
variable {D : List Site}

inductive Witness (D : List Site) : Prop where
  | tail {Z L} : LayoutData D S9 Z L → Tests9 Z L (D.filter color).length → Witness D
  | three {Z L} : LayoutData D S10 Z L → Tests10 Z L (D.filter color).length → Witness D
  | four {Z L} : LayoutData D S12 Z L → Tests12 Z L (D.filter color).length → Witness D

theorem starPhysical (h : Witness D) (nd : D.Nodup) (cn : Connected (disk D))
    (bal : Balanced D) (solid : Solid D) (nt : NontrivialBase (disk D)) :
    Physical D ↔ ¬Obstructed D := by
  apply (physicalTest nd).symm.trans
  cases h with
  | tail a m => exact complete a nd cn bal solid nt m.embed proper9 (small9 m (detectorLaws _))
  | three a m => exact complete a nd cn bal solid nt m.embed proper10 (small10 m (detectorLaws _))
  | four a m => exact complete a nd cn bal solid nt m.embed proper12 (small12 m (detectorLaws _))

def Covered (D : List Site) :=
  ¬NontrivialBase (disk D) ∨ Obstructed D ∨ NoNeck D ∨ Witness D ∨
    ∃ a, Nonempty (Mask.ClusterData D a) ∧ Patch.Exhausts D (Mask.Home D a)

theorem coveredPhysical (nd : D.Nodup) (inh : ∃ v, v ∈ D) (cn : Connected (disk D))
    (bal : Balanced D) (solid : Solid D) (h : Covered D) :
    Physical D ↔ NontrivialBase (disk D) ∧ ¬Obstructed D := by
  constructor
  · intro y
    have m := (physicalTest nd).mpr y
    obtain ⟨v,k⟩ := inh
    exact ⟨(solid.required k nd bal cn m).1,fun z => z.fails nd bal cn m⟩
  rintro ⟨nt,no⟩
  rcases h with n|o|w|r|⟨a,⟨c⟩,g⟩
  · contradiction
  · contradiction
  · exact (noNeckPhysical nd inh bal cn solid w).mpr nt
  · exact (starPhysical r nd cn bal solid nt).mpr no
  exact (Mask.clusterPhysical c nd cn bal solid nt g).mpr no

theorem remaining (nd : D.Nodup) (inh : ∃ v, v ∈ D) (cn : Connected (disk D))
    (bal : Balanced D) (solid : Solid D) (nt : NontrivialBase (disk D))
    (o : ¬Obstructed D) (bad : ¬Physical D) : ¬Covered D :=
  fun h => bad ((coveredPhysical nd inh cn bal solid h).mpr ⟨nt,o⟩)
#print axioms starPhysical
#print axioms coveredPhysical
end Torque.Star
