import GridInside
import GridFrame
import AllHeights
namespace Torque.Geometry
open Metric
variable {D : List Site} {a b : ℤ} {U : Site → Prop}

theorem sameColumn (box : boxed D a b) (st : Stable D U) (j k : ℤ) :
    marker U (b,j) = marker U (b,k) := by
  have out (x : ℤ) : (b,x) ∉ D := by
    intro h
    have e := box (b,x) h
    simp at e
  have step (y : ℤ) : marker U (b,y) = marker U (b,y+1) := by
    have m := markEq (p:=⟨b,y,.north⟩) st (out y)
      (by simpa [dst,dx,dy] using out (y+1))
    simpa [src,dst,dx,dy] using m
  induction k using Int.inductionOn' (b:=j) with
  | zero => rfl
  | succ y _ ih => exact ih.trans (step y)
  | pred y _ ih => exact ih.trans (by simpa using (step (y-1)).symm)

theorem missing (h : Disk D) : Solid D := by
  intro U st o i u v j
  obtain ⟨a,b,c⟩ := enclose (o::v::D)
  have box : boxed D a b := fun s k => c s (by simp [k])
  have f (s : Site) (k : s ∈ o::v::D) (n : s ∉ D) : marker U (b,s.2) = marker U s := by
    have d := c s k
    exact rowToEast h st n box (by omega) (by omega)
  have eq := (f o (by simp) i).symm.trans ((sameColumn box st o.2 v.2).trans
    (f v (by simp) j))
  by_contra z
  simp [marker,u,z] at eq

theorem populated (h : Disk D) : ∃ s, s ∈ D := by
  obtain ⟨e⟩ := h
  have m := (e ⟨0,mem_closedBall_self zero_le_one⟩).property
  obtain ⟨s,f⟩ := Set.mem_iUnion.mp m
  obtain ⟨i,_⟩ := Set.mem_iUnion.mp f
  exact ⟨s,i⟩

/-- Classification starting with an actual closed topological disk of unit squares. -/
theorem diskClassification (nd : D.Nodup) (h : Disk D) (bal : Balanced D) :
    Function.Bijective (twistHom nd) ↔ NontrivialBase (disk D) ∧ ¬ Obstructed D :=
  classification nd (populated h) bal (occupied h) (missing h)

theorem diskPhysical (nd : D.Nodup) (h : Disk D) (bal : Balanced D) :
    ((∀ L R, Cylinder (disk D) L → Cylinder (disk D) R → twist L = twist R →
       Linked (disk D) L R) ∧ (∀ z : Int, ∃ L, Cylinder (disk D) L ∧ twist L = z))
      ↔ NontrivialBase (disk D) ∧ ¬ Obstructed D :=
  classificationPhysical nd (populated h) bal (occupied h) (missing h)

theorem diskAllHeights (nd : D.Nodup) (h : Disk D) (bal : Balanced D)
    (nt : NontrivialBase (disk D)) :
    (∀ L R, Tiled (disk D) L → Tiled (disk D) R → L.length = R.length →
       (quarters L = quarters R ↔ AfterPadding (disk D) L R)) ↔ ¬ Obstructed D :=
  allHeights nd bal (occupied h) (missing h) nt

theorem diskNoNeck (nd : D.Nodup) (h : Disk D) (bal : Balanced D) (nn : NoNeck D) :
    Function.Bijective (twistHom nd) ↔ NontrivialBase (disk D) :=
  noNeckIff nd (populated h) bal (occupied h) (missing h) nn

theorem diskNoNeckHeight (nd : D.Nodup) (h : Disk D) (bal : Balanced D)
    (nt : NontrivialBase (disk D)) (nn : NoNeck D)
    {L R : Levels} (i : Tiled (disk D) L) (j : Tiled (disk D) R)
    (m : L.length=R.length) :
    quarters L = quarters R ↔ AfterPadding (disk D) L R :=
  noNeckEveryHeight nd bal (occupied h) (missing h) nt nn i j m

#print axioms missing
#print axioms diskClassification
#print axioms diskPhysical
#print axioms diskAllHeights
#print axioms diskNoNeck
#print axioms diskNoNeckHeight
end Torque.Geometry
