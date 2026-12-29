import GridLift
namespace Torque.Geometry
noncomputable section
open Set
variable {D : List Site} {o s : Site}

theorem patch {f : Plane → Loop} (g : ∀ x ∈ D, ContinuousOn f (tile x)) :
    ContinuousOn f (region D) := by
  induction D with
  | nil => simp [region]
  | cons x l ih =>
    have a : region (x::l) = tile x ∪ region l := by simp [region]
    rw [a,continuousOn_union_iff_of_isClosed (tileClosed _) (closed _)]
    exact ⟨g x (by simp),ih fun y i => g y (by simp [i])⟩

def phase (D : List Site) (o : Site) (x : Plane) : Loop := by
  classical
  exact if h : ∃ s ∈ D, x ∈ tile s then project (ramp o h.choose x) else 0

theorem localPhase (no : o ∉ D) (i : s ∈ D) {x : Plane} (j : x ∈ tile s) :
    phase D o x = project (ramp o s x) := by
  classical
  have h : ∃ t ∈ D, x ∈ tile t := ⟨s,i,j⟩
  rw [phase,dite_eq_left h]
  exact across (o:=o) (s:=h.choose) (t:=s) (fun e => no (e ▸ h.choose_spec.1))
    (fun e => no (e ▸ i)) h.choose_spec.2 j

def Potential (D : List Site) (o : Site) (F : Site → ℝ) :=
  (∀ q, vertex q ∉ region D → F q=0) ∧
  ∀ x y : ℤ, (x,y) ∈ D →
    F (x+1,y) = F (x,y) ∧ F (x+1,y+1) = F (x,y+1) ∧
    F (x,y+1) - F (x,y) = cut o (x,y) ∧
    F (x+1,y+1) - F (x+1,y) = cut o (x+1,y)

theorem potential (h : Disk D) (no : o ∉ D) : ∃ F, Potential D o F := by
  classical
  have c : ContinuousOn (phase D o) (region D) := by
    apply patch
    intro s i
    exact (cov.continuous.comp (rampCont o s)).continuousOn.congr
      (fun _ hx => localPhase no i hx)
  obtain ⟨g,a,b⟩ := lift h c
  let F (q : Site) := if vertex q ∈ region D then g (vertex q) else 0
  refine ⟨F,fun q e => ite_eq_right e,?_⟩
  intro x y i
  have eq {p q : Site} (hp : vertex p ∈ tile (x,y)) (hq : vertex q ∈ tile (x,y)) :
      F q - F p = ramp o (x,y) (vertex q) - ramp o (x,y) (vertex p) := by
    unfold F
    rw [ite_eq_left (cells i hq),ite_eq_left (cells i hp)]
    exact sameChange (a.mono (cells i)) (rampCont _ _)
      (fun z hz => (b z (cells i hz)).trans (localPhase no i hz)) hp hq
  have sw : vertex (x,y) ∈ tile (x,y) := by simp [vertex,tile]
  have se : vertex (x+1,y) ∈ tile (x,y) := by simp [vertex,tile]
  have nw : vertex (x,y+1) ∈ tile (x,y) := by simp [vertex,tile]
  have ne : vertex (x+1,y+1) ∈ tile (x,y) := by simp [vertex,tile]
  have south := eq sw se
  have north := eq nw ne
  have west := eq sw nw
  have east := eq se ne
  simp [ramp,vertex] at south north west east
  have m : x ≠ o.1 ∨ y ≠ o.2 := by
    by_contra! k
    exact no ((Prod.ext k.1 k.2 : (x,y)=o) ▸ i)
  refine ⟨sub_eq_zero.mp south,sub_eq_zero.mp north,west,east.trans ?_⟩
  simp only [cut]
  split_ifs <;> first | rfl | omega
#print axioms potential
end
end Torque.Geometry
