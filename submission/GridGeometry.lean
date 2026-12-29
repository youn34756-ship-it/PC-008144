import PC8144
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
namespace Torque.Geometry
noncomputable section
open Set Metric
abbrev Plane := ℝ × ℝ
abbrev Ball := ↥(closedBall (0:ℂ) 1)

def tile (s : Site) : Set Plane :=
  Icc (s.1:ℝ) (s.1+1) ×ˢ Icc (s.2:ℝ) (s.2+1)

def region (D : List Site) : Set Plane := ⋃ s ∈ D, tile s
def Disk (D : List Site) := Nonempty (Ball ≃ₜ ↥(region D))

def vertex (s : Site) : Plane := (s.1,s.2)
def mid (s : Site) : Plane := ((s.1 : ℝ)+1/2,(s.2 : ℝ)+1/2)

theorem tileClosed (s : Site) : IsClosed (tile s) := isClosed_Icc.prod isClosed_Icc
theorem closed (D : List Site) : IsClosed (region D) :=
  (List.finite_toSet D).isClosed_biUnion (fun _ _ => tileClosed _)
theorem cells {D : List Site} {s : Site} (h : s ∈ D) : tile s ⊆ region D :=
  subset_iUnion₂_of_subset s h Subset.rfl
theorem atMid (s : Site) : mid s ∈ tile s := by
  simp only [mid,tile,mem_prod,mem_Icc]
  constructor <;> constructor <;> linarith

theorem near {a b : ℤ} {x : ℝ} (p : x ∈ Icc (a:ℝ) (a+1))
    (q : x ∈ Icc (b:ℝ) (b+1)) :
    a=b ∨ (a=b+1 ∧ x=a) ∨ (b=a+1 ∧ x=b) := by
  have h : a ≤ b+1 := by exact_mod_cast p.1.trans q.2
  have g : b ≤ a+1 := by exact_mod_cast q.1.trans p.2
  rcases (show a=b ∨ a=b+1 ∨ b=a+1 by omega) with e|e|e
  · exact .inl e
  · exact .inr (.inl ⟨e,le_antisymm (by rw [e,Int.cast_add,Int.cast_one];exact q.2) p.1⟩)
  · exact .inr (.inr ⟨e,le_antisymm (by rw [e,Int.cast_add,Int.cast_one];exact p.2) q.1⟩)

theorem atMidUnique {s t : Site} (h : mid s ∈ tile t) : s=t := by
  have f {a b : ℤ} (e : (a:ℝ)+1/2 ∈ Icc (b:ℝ) (b+1)) : a=b := by
    have u : a < b+1 := by exact_mod_cast (show (a:ℝ) < b+1 by linarith [e.2])
    have v : b < a+1 := by exact_mod_cast (show (b:ℝ) < a+1 by linarith [e.1])
    omega
  exact Prod.ext (f h.1) (f h.2)

theorem propagate {D : List Site} {U : Site → Prop}
    (step : ∀ p, disk D (src p) → disk D (dst p) → U (src p) → U (dst p))
    {s t : Site} (a : s ∈ D) (b : t ∈ D) (u : U s) (v : ¬ U t)
    {z : Plane} (hs : z ∈ tile s) (ht : z ∈ tile t) : z ∈ range vertex := by
  have f (d : Dir) (x : t.1=s.1+dx d) (y : t.2=s.2+dy d) : False := by
    have e : dst ⟨s.1,s.2,d⟩ = t := Prod.ext x.symm y.symm
    have k := step ⟨s.1,s.2,d⟩ a
    rw [e] at k
    exact v (k b u)
  have p : s.1 ≠ t.1 := by
    intro e
    rcases near hs.2 ht.2 with g|⟨g,_⟩|⟨g,_⟩
    · exact v ((Prod.ext e g : s = t) ▸ u)
    · exact f .south (by simp [dx,e]) (by simp [dy];omega)
    · exact f .north (by simp [dx,e]) g
  have q : s.2 ≠ t.2 := by
    intro e
    rcases near hs.1 ht.1 with g|⟨g,_⟩|⟨g,_⟩
    · exact p g
    · exact f .west (by simp [dx];omega) (by simp [dy,e])
    · exact f .east g (by simp [dy,e])
  rcases (near hs.1 ht.1).resolve_left p with ⟨_,i⟩|⟨_,i⟩ <;>
    rcases (near hs.2 ht.2).resolve_left q with ⟨_,j⟩|⟨_,j⟩
  · exact ⟨(s.1,s.2),Prod.ext i.symm j.symm⟩
  · exact ⟨(s.1,t.2),Prod.ext i.symm j.symm⟩
  · exact ⟨(t.1,s.2),Prod.ext i.symm j.symm⟩
  · exact ⟨(t.1,t.2),Prod.ext i.symm j.symm⟩
#print axioms propagate
end
end Torque.Geometry
