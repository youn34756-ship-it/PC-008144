import Four
namespace Torque
variable {D L : List Site} {x : Site}

def adjacentTo (x y : Site) := ∃ f, src f = x ∧ dst f = y
open scoped Classical in
noncomputable def neighbours (D : List Site) (x : Site) :=
  D.filter fun y => decide (adjacentTo x y)

def SquareCorner (D : List Site) (x : Site) :=
  (x.1 + 1,x.2) ∈ D ∧ (x.1,x.2+1) ∈ D ∧ (x.1+1,x.2+1) ∈ D
open scoped Classical in
noncomputable def corners (D : List Site) := D.filter fun x => decide (SquareCorner D x)

/-- Twice the Euler formula on the complex of centres, edges and filled unit faces. -/
def EulerDisk (D : List Site) :=
  (D.map fun x => (neighbours D x).length).sum + 2 = 2 * (D.length + (corners D).length)

theorem noEndDegree (n : ¬EndSite D x) : 2 ≤ (neighbours D x).length := by
  by_contra k
  apply n
  intro p q a b
  by_contra h
  have inc {r} (c : Arm (disk D) x r) : dst r ∈ neighbours D x := by
    classical
    exact List.mem_filter.mpr ⟨c.tip,decide_eq_true ⟨r,c.root,rfl⟩⟩
  exact k (pairExists (inc a) (inc b) h)

theorem minDegreeSum (n : ∀ x ∈ L, ¬EndSite D x) :
    2 * L.length ≤ (L.map fun x => (neighbours D x).length).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    have g := noEndDegree (n x (List.mem_cons_self ..))
    have h := ih (fun y i => n y (List.mem_cons_of_mem _ i))
    rw [List.length_cons,List.map_cons,List.sum_cons]
    omega

theorem EulerDisk.feature (h : EulerDisk D) :
    (∃ x ∈ D, EndSite D x) ∨ ∃ x ∈ D, SquareCorner D x := by
  classical
  by_cases m : ∃ x ∈ D, EndSite D x
  · exact Or.inl m
  right
  have k := minDegreeSum (D:=D) (L:=D) (fun x i j => m ⟨x,i,j⟩)
  unfold EulerDisk at h
  obtain ⟨x,i⟩ := List.exists_mem_of_length_pos (show 0 < (corners D).length by omega)
  obtain ⟨j,a⟩ := List.mem_filter.mp i
  exact ⟨x,j,of_decide_eq_true a⟩

theorem EulerDisk.nontrivial (eu : EulerDisk D) (nd : D.Nodup) (bal : Balanced D)
    (conn : Connected (disk D)) (c : Complete nd) : NontrivialBase (disk D) := by
  by_contra thin
  rcases eu.feature with ⟨x,i,e⟩|⟨⟨x,y⟩,i,j,k,l⟩
  · exact pathFails nd bal conn thin i e c
  have box : Box ⟨x,y,.east⟩ ⟨x,y,.north⟩ ⟨x,y+1,.east⟩ ⟨x+1,y+1,.south⟩ := by
    constructor <;> simp [apart,hit,src,dst,dx,dy] <;> grind
  exact squareFails nd bal conn thin box i (by simpa [dst,dx,dy] using j) k
    (by simpa [dst,dx,dy] using l) c

theorem requiredGeometry (eu : EulerDisk D) (nd : D.Nodup) (bal : Balanced D)
    (conn : Connected (disk D)) (c : Complete nd) :
    NontrivialBase (disk D) ∧ ¬ Obstructed D :=
  ⟨eu.nontrivial nd bal conn c,fun o => o.fails nd bal conn c⟩

#print axioms requiredGeometry
end Torque
