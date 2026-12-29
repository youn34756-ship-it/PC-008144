import Exterior
namespace Torque
variable {D : List Site} {v : Site} {p : Hop}

def leftArm (p : Hop) : Hop := ⟨p.x,p.y,match p.d with
  | .east => .north
  | .north => .west
  | .west => .south
  | .south => .east⟩
def rightArm (p : Hop) : Hop := ⟨p.x,p.y,opp (leftArm p).d⟩

theorem fanL (p : Hop) : dualR (leftArm p) = dualL p := by
  obtain ⟨x,y,d⟩ := p
  cases d <;> simp [dualL,dualR,leftArm,rev,opp,dx,dy] <;> omega
theorem fanR (p : Hop) : dualL (rightArm p) = dualR p := by
  obtain ⟨x,y,d⟩ := p
  cases d <;> simp [dualL,dualR,leftArm,rightArm,rev,opp,dx,dy] <;> omega
theorem leftSite (p : Hop) : dst (leftArm p) = portL p := by
  obtain ⟨x,y,d⟩ := p
  cases d <;> simp [leftArm,dst,portL,dx,dy]; omega
theorem rightSite (p : Hop) : dst (rightArm p) = portR p := by
  obtain ⟨x,y,d⟩ := p
  cases d <;> simp [leftArm,rightArm,dst,portR,opp,dx,dy]; omega

theorem perpendicular (p : Hop) : dst (leftArm p) ≠ dst p ∧
    dst (rightArm p) ≠ dst p ∧ dst (leftArm p) ≠ dst (rightArm p) := by
  obtain ⟨x,y,d⟩ := p
  cases d <;> simp [leftArm,rightArm,dst,opp,dx,dy]

theorem front (h : Full D (dualL p)) :
    src p ∈ D ∧ dst p ∈ D ∧ dst (leftArm p) ∈ D ∧ dst (rightArm (rev p)) ∈ D := by
  obtain ⟨x,y,d⟩ := p
  cases d <;> simp [Full,SquareCorner,dualL,src,dst,leftArm,rightArm,rev,opp,dx,dy,
    ← sub_eq_add_neg] at * <;> grind

theorem back (h : Full D (dualR p)) :
    dst (rightArm p) ∈ D ∧ dst (leftArm (rev p)) ∈ D := by
  have k := front (p:=rev p) h
  rw [revInvol] at k
  exact ⟨k.2.2.2,k.2.2.1⟩

def WindowAt (D : List Site) (v : Site) :=
  Full D v ∧ Full D (v.1-1,v.2) ∧ Full D (v.1,v.2-1) ∧ Full D (v.1-1,v.2-1)

theorem windowOfFan (u : Full D (dualL p)) (v : Full D (dualR p))
    (a : Full D (dualL (leftArm p))) (b : Full D (dualR (rightArm p))) :
    WindowAt D (src p) := by
  obtain ⟨x,y,d⟩ := p
  cases d <;> simp [WindowAt,dualL,dualR,src,leftArm,rightArm,rev,opp,dx,dy,← sub_eq_add_neg]
    at * <;> grind

theorem WindowAt.covers (h : WindowAt D v) {x y : ℤ}
    (a : v.1-1 ≤ x) (b : x ≤ v.1+1) (c : v.2-1 ≤ y) (e : y ≤ v.2+1) : (x,y) ∈ D := by
  obtain ⟨i,j⟩ := v
  simp [WindowAt,Full,SquareCorner] at *
  obtain h1|h1|h1 : x=i-1 ∨ x=i ∨ x=i+1 := by omega
  all_goals
    obtain h2|h2|h2 : y=j-1 ∨ y=j ∨ y=j+1 := by omega
    all_goals subst x; subst y; grind
#print axioms windowOfFan
#print axioms WindowAt.covers
end Torque
