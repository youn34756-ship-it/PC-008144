import GridPhase
namespace Torque.Geometry
noncomputable section
open Finset
open scoped Classical
variable {D : List Site} {o : Site} {F : Site → ℝ} {U : Site → Prop}
def marker (U : Site → Prop) (q : Site) : ℝ := if U q then 1 else 0

def Stable (D : List Site) (U : Site → Prop) :=
  ∀ p, src p ∉ D → dst p ∉ D → U (src p) → U (dst p)

theorem markEq (st : Stable D U) {p : Hop} (a : src p ∉ D) (b : dst p ∉ D) :
    marker U (src p) = marker U (dst p) := by
  have k := st (rev p)
  rw [revSrc,revDst] at k
  simp only [marker,show U (src p) ↔ U (dst p) from ⟨st p a b,k b a⟩]

def hor (U : Site → Prop) (F : Site → ℝ) (x y : ℤ) :=
  marker U (x,y) * (F (x+1,y) - F (x,y))
def ver (U : Site → Prop) (F : Site → ℝ) (o : Site) (x y : ℤ) :=
  marker U (x,y) * (F (x,y+1) - F (x,y) - cut o (x,y))

theorem curl (st : Stable D U) (p : Potential D o F) (x y : ℤ) :
    ver U F o (x+1) y - ver U F o x y =
    (hor U F x (y+1) - hor U F x y) -
    marker U o * (cut o (x+1,y)-cut o (x,y)) := by
  have north : hor U F x (y+1) = marker U (x,y) * (F (x+1,y+1) - F (x,y+1)) := by
    unfold hor
    by_cases i : (x,y) ∈ D
    · rw [(p.2 x y i).2.1];simp
    by_cases j : (x,y+1) ∈ D
    · rw [(p.2 x (y+1) j).1];simp
    rw [show marker U (x,y) = marker U (x,y+1) by
      have m := markEq (p:=⟨x,y,.north⟩) st i (by simpa [dst,dx,dy] using j)
      simpa [src,dst,dx,dy] using m]
  have east : ver U F o (x+1) y =
      marker U (x,y) * (F (x+1,y+1) - F (x+1,y) - cut o (x+1,y)) := by
    unfold ver
    by_cases i : (x,y) ∈ D
    · rw [(p.2 x y i).2.2.2];simp
    by_cases j : (x+1,y) ∈ D
    · rw [(p.2 (x+1) y j).2.2.1];simp
    rw [show marker U (x,y) = marker U (x+1,y) by
      have m := markEq (p:=⟨x,y,.east⟩) st i (by simpa [dst,dx,dy] using j)
      simpa [src,dst,dx,dy] using m]
  have atCut : marker U o * (cut o (x+1,y)-cut o (x,y)) =
      marker U (x,y) * (cut o (x+1,y)-cut o (x,y)) := by
    by_cases e : (x,y)=o
    · rw [e]
    have v : x ≠ o.1 ∨ y ≠ o.2 := by
      by_contra! h
      exact e (Prod.ext h.1 h.2)
    have u : cut o (x+1,y)=cut o (x,y) := by
      simp only [cut]
      split_ifs <;> first | rfl | omega
    rw [u,sub_self,mul_zero,mul_zero]
  rw [north,east,atCut]
  unfold ver hor
  ring

theorem telescopeZ (g : ℤ → ℝ) {a b : ℤ} (le : a ≤ b) :
    ∑ k ∈ Ico a b, (g (k+1)-g k) = g b-g a := by
  induction b using Int.inductionOn' (b:=a) with
  | zero => simp
  | succ k l ih =>
    rw [← insert_Ico_right_eq_Ico_add_one l,sum_insert (by simp),ih l]
    ring
  | pred k l ih => omega
#print axioms curl
#print axioms telescopeZ
end
end Torque.Geometry
