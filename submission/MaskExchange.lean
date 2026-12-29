import MaskLoose
namespace Torque.Mask
open PairMoves
variable {B : Board} {s t : Bits} {x y z : Site} {l : List Hop} {b : Bool} {p : Hop}

def access (B : Board) (x y : Site) := (∃ n, Can B x y n) ∧ (∃ n, Can B y x n)
theorem access.id (B x) : access B x x := ⟨⟨0,.self _ _ _⟩,⟨0,.self _ _ _⟩⟩
theorem access.flip (h : access B x y) : access B y x := h.symm
theorem access.edge (i : B (src p)) (j : B (dst p)) : access B (src p) (dst p) := by
  refine ⟨⟨_,canHop i j⟩,⟨1,?_⟩⟩
  simpa using (canHop (B:=B) (p:=rev p) (by simpa using j) (by simpa using i))

theorem access.trans (h : access B x y) (k : access B y z) : access B x z := by
  by_cases e : x=y
  · exact e.symm ▸ k
  by_cases f : y=z
  · exact f ▸ h
  obtain ⟨⟨_,a⟩,⟨_,c⟩⟩ := h
  obtain ⟨⟨_,d⟩,⟨_,g⟩⟩ := k
  exact ⟨⟨_,a.join d e f⟩,⟨_,g.join c (Ne.symm f) (Ne.symm e)⟩⟩

theorem traceBack (r : Route B s t l) (m : B y) (v : t y = b) :
    ∃ x, B x ∧ s x = b ∧ access B x y := by
  induction l generalizing s with
  | nil => exact ⟨_,m,(congrFun r.ends y).trans v,.id _ _⟩
  | cons p l ih =>
    obtain ⟨⟨i,j,a,d⟩,r'⟩ := cutRoute r
    obtain ⟨x,n,k,h⟩ := ih r'
    by_cases e : src p = x
    · subst x
      simp [step,hit,a] at k
      exact ⟨_,j,d.trans k.symm,(access.edge i j).flip.trans h⟩
    by_cases f : dst p = x
    · subst x
      simp only [step,hit,or_true,↓reduceIte,d,Bool.not_false] at k
      exact ⟨_,i,a.trans k,(access.edge i j).trans h⟩
    exact ⟨x,n,by simpa [step,hit,e,f] using k,h⟩

theorem access.bring (h : access B x y) (i : s x = b) (j : s z = b)
    (u : x ≠ z) (v : y ≠ z) : ∃ t l, Route B s t l ∧ t y = b ∧ t z = b := by
  by_cases k : s y = b
  · exact ⟨s,[],.nil _ _,k,j⟩
  cases b
  · obtain ⟨_,c⟩ := h.2
    obtain ⟨_,_,r,_,a,_,d⟩ := c s (by simpa using k) i
    exact ⟨_,_,r,a,(d _ v.symm u.symm).trans j⟩
  obtain ⟨_,c⟩ := h.1
  obtain ⟨_,_,r,_,_,a,d⟩ := c s i (by simpa using k)
  exact ⟨_,_,r,a,(d _ u.symm v.symm).trans j⟩
#print axioms access.bring
#print axioms traceBack
end Torque.Mask
