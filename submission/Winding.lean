import NoNeck
namespace Torque
variable {D : List Site} {l : List Hop}

def crossRay (v : Site) (p : Hop) : ℤ :=
  if v.1 < p.x then
    (if p.y = v.2 ∧ dy p.d = 1 then 1 else 0) -
    (if p.y = v.2+1 ∧ dy p.d = -1 then 1 else 0)
  else 0

def winding (l : List Hop) (v : Site) := (l.map (crossRay v)).sum
def current (l : List Hop) (p : Hop) := (l.map (direction p)).sum
def rowTail (x y : ℤ) (v : Site) : ℤ := if x < v.1 ∧ y = v.2 then 1 else 0

theorem rayDiffX (x y : ℤ) (p : Hop) :
    crossRay (x-1,y) p - crossRay (x,y) p = direction ⟨x,y,.north⟩ p := by
  obtain ⟨u,v,d⟩ := p
  cases d <;> simp [crossRay,direction,src,dst,dx,dy] <;> split_ifs <;> omega

theorem rayDiffY (x y : ℤ) (p : Hop) :
    crossRay (x,y) p - crossRay (x,y-1) p =
    direction ⟨x,y,.east⟩ p - (rowTail x y (dst p) - rowTail x y (src p)) := by
  obtain ⟨u,v,d⟩ := p
  cases d <;> simp [crossRay,direction,rowTail,src,dst,dx,dy] <;> split_ifs <;> omega

theorem differenceX (x y : ℤ) (l : List Hop) :
    winding l (x-1,y) - winding l (x,y) = current l ⟨x,y,.north⟩ := by
  induction l with
  | nil => simp [winding,current]
  | cons p l ih =>
    simp only [winding,current,List.map_cons,List.sum_cons] at *
    have := rayDiffX x y p
    omega

theorem differenceY (x y : ℤ) (l : List Hop) :
    winding l (x,y) - winding l (x,y-1) = current l ⟨x,y,.east⟩ - flux (rowTail x y) l := by
  induction l with
  | nil => simp [winding,current,flux]
  | cons p l ih =>
    simp only [winding,current,List.map_cons,List.sum_cons,flux] at *
    have := rayDiffY x y p
    omega

def dualL (p : Hop) : Site :=
  match p.d with
  | .east => (p.x,p.y)
  | .north => (p.x-1,p.y)
  | .west => (p.x-1,p.y-1)
  | .south => (p.x,p.y-1)

def dualR (p : Hop) : Site := dualL (rev p)

theorem currentRev (l : List Hop) (p : Hop) : current l (rev p) = -current l p := by
  induction l with
  | nil => simp [current]
  | cons q l ih =>
    simp only [current,List.map_cons,List.sum_cons] at *
    rw [ih]
    simp [direction]
    omega

def Circulation (l : List Hop) := ∀ f, flux f l = 0
theorem dualDiff (z : Circulation l) (p : Hop) :
    winding l (dualL p) - winding l (dualR p) = current l p := by
  have E (x y : ℤ) := differenceY x y l
  simp only [show ∀ f, flux f l = 0 from z,sub_zero] at E
  obtain ⟨x,y,d⟩ := p
  cases d
  · simpa [dualL,dualR,rev,dx,dy,opp] using E x y
  · simpa [dualL,dualR,rev,dx,dy,opp] using differenceX x y l
  · have a := currentRev l ⟨x-1,y,.east⟩
    simp [rev,opp,dx,dy] at a
    simp [dualL,dualR,rev,dx,dy,opp,← sub_eq_add_neg,a,← E]
  · have a := currentRev l ⟨x,y-1,.north⟩
    simp [rev,opp,dx,dy] at a
    simp [dualL,dualR,rev,dx,dy,opp,← sub_eq_add_neg,a,← differenceX]
#print axioms dualDiff
end Torque
