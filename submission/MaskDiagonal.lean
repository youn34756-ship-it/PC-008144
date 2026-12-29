import MaskStuck
namespace Torque.Mask
open PairMoves
variable {D : List Site} {a : Site} {e : Hop}

theorem midpoint (h : dst e ∈ nine a) (k : src e ∉ nine a) (n : ¬far a (dst e)) :
    dualL (rightArm (rev e)) = dualL e ∧ vertexOf (dualR (rightArm (rev e))) a ∧
    dst (rightArm (rev e)) = dst (across e (leftArm e)) ∧
    dualR (leftArm (rev e)) = dualR e ∧ vertexOf (dualL (leftArm (rev e))) a ∧
    dst (leftArm (rev e)) = dst (across e (rightArm e)) := by
  obtain ⟨x,y,d⟩ := e
  cases d <;> simp only [nineExact,InWindow,far,src,dst,leftArm,rightArm,opp,across,dx,dy,
    rev,dualL,dualR,vertexOf,Prod.ext_iff] at * <;> omega

theorem otherWindow (z : Clear D) (w : WindowAt D a) (h : dst e ∈ nine a)
    (k : PairMoves.beyond D a (src e)) (n : ¬far a (dst e)) :
    WindowAt D (dst e) ∨
    (dst (leftArm e) ∈ D ∧ WindowAt D (dst (across e (leftArm e)))) ∨
    (dst (rightArm e) ∈ D ∧ WindowAt D (dst (across e (rightArm e)))) := by
  obtain ⟨l,i,g,r,j,f⟩ := midpoint h k.2 n
  rcases z.hasFace k.1 (nineSub w h) with u|u
  · have t := z.nn.adjacentFaces z.nd z.solid (p:=rightArm (rev e)) (l.symm ▸ u) (w.insideFace i)
    rw [g] at t
    exact t.imp_right (fun v => .inl ⟨(front u).2.2.1,v⟩)
  have t := z.nn.adjacentFaces z.nd z.solid (p:=leftArm (rev e)) (w.insideFace j) (r.symm ▸ u)
  rw [f] at t
  exact t.imp_right (fun v => .inr ⟨(Torque.back u).1,v⟩)

theorem bothPorts (e : Hop) :
    dst (leftArm e) ∈ nine (dst e) ∧ dst (rightArm e) ∈ nine (dst e) ∧
    dst (across e (leftArm e)) ≠ dst (across e (rightArm e)) := by
  obtain ⟨x,y,d⟩ := e
  cases d <;> simp only [nineExact,InWindow,dst,leftArm,rightArm,opp,across,dx,dy,ne_eq,Prod.ext_iff] <;>
    omega
#print axioms otherWindow
end Torque.Mask
