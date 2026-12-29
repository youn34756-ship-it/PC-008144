import RimReach
namespace Torque.Mask
open PairMoves Patch
variable {D : List Site} {a x y z w : Site}

def Home (D : List Site) (a : Site) : Faces := fun x y z w =>
  ∃ v, Chain D a v ∧ x ∈ nine v ∧ y ∈ nine v ∧ z ∈ nine v ∧ w ∈ nine v ∧
    (positive v x y z w ∨ positive v x w z y)

theorem ClusterData.home (c : ClusterData D a) (nd : D.Nodup)
    (cn : Connected (disk D)) (bal : Balanced D) (o : Home D a x y z w) :
    Sound (disk D) (c.field color) x y z w := by
  obtain ⟨v,j,l,m,n,k,t⟩ := o
  intro s u f
  have d := diffMixed (K:=disk (nine v)) l m f.1
  have d' : Mixed (cluster D a) s := diffMixed (x:=x) (y:=y) ⟨v,j,l⟩ ⟨v,j,m⟩ f.1
  have eq := (commonEq nd cn bal u j d).symm.trans (c.constant nd cn bal u d')
  have r := heavyReady nd cn bal j.last.1 j.last.2 u d
  have p : 0 < num (nine v) s := (mixedIff.mp d).1
  rcases t with h|h
  · rw [tourValue r p l m n k f h,eq]
    exact ⟨1,by simp⟩
  rw [← physicalCircle _ _ l m n k,cwValue (detectorLaws _)
    (fun _ i => nineSub j.last.1 i) r p l m n k f h,eq]
  exact ⟨-1,by simp⟩

theorem ClusterData.extended (c : ClusterData D a) (nd : D.Nodup)
    (cn : Connected (disk D)) (bal : Balanced D) (solid : Solid D)
    (nt : NontrivialBase (disk D)) (h : Exhausts D (Home D a)) :
    Complete nd ↔ ¬ Obstructed D := by
  refine ⟨fun v o => o.fails nd bal cn v,?_⟩
  intro no
  have d : Prune.Passed D := ⟨nd,solid,bal,no⟩
  have b := d.buildAll cn ⟨_,nineSub c.root.1 (mem a (by decide : 0<9))⟩
  have r := center_of_transport (c.carry nd cn bal)
  exact b.cyclic nd bal cn nt _ r (everyRim nd bal r (fun m => c.home nd cn bal m) h)

theorem clusterPhysical (c : ClusterData D a) (nd : D.Nodup)
    (cn : Connected (disk D)) (bal : Balanced D) (solid : Solid D)
    (nt : NontrivialBase (disk D)) (h : Exhausts D (Home D a)) :
    ((∀ L R, Cylinder (disk D) L → Cylinder (disk D) R → twist L = twist R →
      Linked (disk D) L R) ∧ (∀ z : Int, ∃ L, Cylinder (disk D) L ∧ twist L = z)) ↔
      ¬ Obstructed D :=
  (physicalTest nd).symm.trans (c.extended nd cn bal solid nt h)
#print axioms clusterPhysical
end Torque.Mask
