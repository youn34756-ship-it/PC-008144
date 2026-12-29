import PairMoves
namespace Torque.PairMoves
variable {m t p q : ℕ}

/-- Put exactly three tokens in the intersection. One can put all three
on the four sites of any specified shared face. -/
theorem shared (a : Valid 2 7 m t p q) (l : 4 ≤ m) (r : m ≤ 6)
    (lo : 4 ≤ t) (hi : t+m ≤ 14) :
    ∃ x y, Walk 2 7 m t p q x y ∧ x+3+y=t := by
  refine ⟨(t-3)/2,(t-2)/2,connected (by omega) a ?_,by omega⟩
  unfold Valid
  omega

/-- At least two tokens can be placed on a chosen face of the first
window having c sites in the second. -/
theorem bridge (a : Valid 2 7 m t p q) (l : 0 < m) (r : m ≤ 3)
    (lo : 4 ≤ t) (hi : t+m ≤ 14) (c : ℕ) (hc : c ≤ m) :
    ∃ x y i, Walk 2 7 m t p q x y ∧ x+i+y=t ∧ 2 ≤ min i c + min x (4-c) := by
  by_cases h : c ≤ 2
  · refine ⟨t/2,(t+1)/2,0,connected l a ?_,by omega⟩
    unfold Valid
    omega
  refine ⟨(t-2)/2,(t-1)/2,2,connected l a ?_,by omega⟩
  unfold Valid
  omega

theorem complement (a : Valid 2 7 m t p q) :
    Valid 2 7 m (18-m-t) (9-m-p) (9-m-q) := by
  unfold Valid at *
  omega

theorem addLeft (a : Valid 2 7 m t p q) (r : m ≤ 6) (small : t < 4) :
    p+m < 9 ∧ Valid 2 7 m (t+1) (p+1) q := by
  unfold Valid at *
  omega

theorem addRight (a : Valid 2 7 m t p q) (r : m ≤ 6) (small : t < 4) :
    q+m < 9 ∧ Valid 2 7 m (t+1) p (q+1) := by
  unfold Valid at *
  omega

/-- An entry from outside into the common region can occur only if m≥3.
If that region is full, one transfer to the left suffices. -/
theorem addMiddle (a : Valid 2 7 m t p q) (l : 3 ≤ m) (r : m ≤ 6) (small : t < 4) :
    ∃ x y, Walk 2 7 m t p q x y ∧ t < x+y+m ∧ Valid 2 7 m (t+1) x y := by
  by_cases h : t < p+q+m
  · refine ⟨p,q,.stay a,h,?_⟩
    unfold Valid at *
    omega
  refine ⟨p+1,q,.go a ?_ (.stay ?_),?_⟩
  · unfold distance gap
    omega
  · unfold Valid at *
    omega
  unfold Valid at *
  omega

#print axioms shared
#print axioms bridge
#print axioms addMiddle
end Torque.PairMoves
