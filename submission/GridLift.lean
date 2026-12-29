import GridGeometry
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
namespace Torque.Geometry
noncomputable section
open Set Metric
abbrev Loop := AddCircle (1:ℝ)
def project (x : ℝ) : Loop := x
theorem cov : IsCoveringMap project := AddCircle.isCoveringMap_coe (1:ℝ)

variable {D : List Site} {o s t : Site}
theorem lift (h : Disk D) {f : Plane → Loop} (c : ContinuousOn f (region D)) :
    ∃ g : Plane → ℝ, ContinuousOn g (region D) ∧
      ∀ z ∈ region D, project (g z) = f z := by
  classical
  obtain ⟨e⟩ := h
  let z : Ball := ⟨0,mem_closedBall_self zero_le_one⟩
  let _ := (convex_closedBall (0:ℂ) 1).contractibleSpace ⟨0,z.property⟩
  let _ := Convex.locallyPathConnectedSpace ℂ (convex_closedBall (0:ℂ) 1)
  let F : C(Ball,Loop) := ⟨fun x => f (e x),
    (continuousOn_iff_continuous_domRestrict.mp c).comp e.continuous⟩
  obtain ⟨r,hr⟩ := (show Function.Surjective project from QuotientAddGroup.mk_surjective) (F z)
  obtain ⟨G,⟨_,HG⟩,_⟩ := cov.existsUnique_continuousMap_lifts F z r hr
  let g (x : Plane) := if m : x ∈ region D then G (e.symm ⟨x,m⟩) else 0
  have gg (x : region D) : g x = G (e.symm x) := by simp [g]
  refine ⟨g,continuousOn_iff_continuous_domRestrict.mpr ?_,?_⟩
  · exact (G.continuous.comp e.symm.continuous).congr (fun x => (gg x).symm)
  · intro x hx
    rw [gg (⟨x,hx⟩ : region D)]
    have k := congrFun HG (e.symm ⟨x,hx⟩)
    change project (G _) = f (e (e.symm _)) at k
    rwa [e.apply_symm_apply] at k

theorem sameChange {g b : Plane → ℝ} (cg : ContinuousOn g (tile s))
    (cb : Continuous b) (h : ∀ z ∈ tile s, project (g z) = project (b z))
    {z w : Plane} (i : z ∈ tile s) (j : w ∈ tile s) :
    g w - g z = b w - b z := by
  have cv : Convex ℝ (tile s) := (convex_Icc _ _).prod (convex_Icc _ _)
  let _ := isPreconnected_iff_preconnectedSpace.mp cv.isPreconnected
  let u : tile s → ℝ := fun x => g x - g z
  let v : tile s → ℝ := fun x => b x - b z
  have e : project ∘ u = project ∘ v := by
    funext x
    change project (g x - g z) = project (b x - b z)
    simpa only [project,AddCircle.coe_sub] using congrArg₂ (· - ·) (h x x.property) (h z i)
  have a : Continuous u := (continuousOn_iff_continuous_domRestrict.mp cg).sub continuous_const
  have d : Continuous v := (cb.comp continuous_subtype_val).sub continuous_const
  have m := cov.eq_of_comp_eq a d e ⟨z,i⟩ (by simp [u,v])
  exact congrFun m ⟨w,j⟩

def cut (o s : Site) : ℝ := if o.1 < s.1 ∧ s.2=o.2 then 1 else 0
def ramp (o s : Site) (z : Plane) : ℝ := cut o s * (z.2 - s.2)
theorem rampCont (o s : Site) : Continuous (ramp o s) :=
  continuous_const.mul (continuous_snd.sub continuous_const)

theorem across (ns : s ≠ o) (nt : t ≠ o) {z : Plane}
    (hs : z ∈ tile s) (ht : z ∈ tile t) :
    project (ramp o s z) = project (ramp o t z) := by
  rcases near hs.2 ht.2 with eq|⟨eq,k⟩|⟨eq,k⟩
  · have a : s.2=o.2 → s.1 ≠ o.1 := fun e b => ns (Prod.ext b e)
    have b : t.2=o.2 → t.1 ≠ o.1 := fun e x => nt (Prod.ext x e)
    have d : o.1 < s.1 ∧ s.2=o.2 ↔ o.1 < t.1 ∧ t.2=o.2 := by
      rcases near hs.1 ht.1 with r|⟨r,_⟩|⟨r,_⟩ <;> omega
    rw [eq] at d
    simp only [ramp,cut,d,eq]
  · unfold ramp cut
    split_ifs <;> simp [k,eq,project,AddCircle.coe_period]
  · unfold ramp cut
    split_ifs <;> simp [k,eq,project,AddCircle.coe_period]

#print axioms lift
#print axioms sameChange
#print axioms across
end
end Torque.Geometry
