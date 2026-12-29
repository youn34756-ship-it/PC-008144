import MaskSupply
namespace Torque.Mask
open PairMoves
variable {D : List Site} {a x : Site} {s : Bits} {b : Bool} {e : Hop}

def far (a x : Site) := x.1 ≠ a.1 ∧ x.2 ≠ a.2
theorem cornerOf (h : x ∈ nine a) (k : far a x) : Corner a x := by
  simp only [nineExact,InWindow,far,Corner,idx] at *
  omega

def across (e v : Hop) : Hop := ⟨(dst v).1,(dst v).2,e.d⟩
theorem toCorner (m : dst e ∈ nine a) (n : src e ∉ nine a) (k : ¬ far a (dst e)) :
    (dst (leftArm e) ∉ nine a ∧ dst (across e (leftArm e)) ∈ nine a ∧
      far a (dst (across e (leftArm e)))) ∧
    (dst (rightArm e) ∉ nine a ∧ dst (across e (rightArm e)) ∈ nine a ∧
      far a (dst (across e (rightArm e)))) := by
  obtain ⟨x,y,d⟩ := e
  cases d <;> simp only [nineExact,InWindow,far,src,dst,leftArm,rightArm,opp,across,dx,dy] at * <;>
    omega

theorem cornerSupply (z : Clear D) (a1 : WindowAt D a)
    (h : Available D a s b (src e)) (m : dst e ∈ nine a) :
    ∃ p, Available D a s b (src p) ∧ dst p ∈ nine a ∧ Corner a (dst p) := by
  by_cases k : far a (dst e)
  · exact ⟨e,h,m,cornerOf m k⟩
  obtain ⟨l,r⟩ := toCorner m h.1.2 k
  rcases z.hasFace h.1.1 (nineSub a1 m) with j|j
  · have t := (front j).2.2.1
    exact ⟨across e (leftArm e),advance (p:=leftArm e) h ⟨t,l.1⟩,l.2.1,cornerOf l.2.1 l.2.2⟩
  have t := (Torque.back j).1
  exact ⟨across e (rightArm e),advance (p:=rightArm e) h ⟨t,r.1⟩,r.2.1,cornerOf r.2.1 r.2.2⟩
#print axioms cornerSupply
end Torque.Mask
