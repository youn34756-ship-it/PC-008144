import PairSize
namespace Torque.PairMoves
variable {low high : ℕ}
variable {a b : Site} {e : Hop} {t p q m x y : ℕ}

theorem exposed (ha : ¬InWindow a (src e)) (hb : ¬InWindow b (src e))
    (i : InWindow a (dst e)) (j : InWindow b (dst e)) :
    3 ≤ (region a b).length := by
  have k : (a.1 = b.1 ∧ a.2-2 ≤ b.2 ∧ b.2 ≤ a.2+2) ∨
      (a.2 = b.2 ∧ a.1-2 ≤ b.1 ∧ b.1 ≤ a.1+2) := by
    obtain ⟨u,v,d⟩ := e
    cases d <;> simp only [InWindow,src,dst,dx,dy] at * <;> omega
  rw [size,lineWidth,lineWidth]
  split_ifs <;> simp <;> omega

theorem middleEntry (h : a ≠ b) (ha : ¬InWindow a (src e)) (hb : ¬InWindow b (src e))
    (i : InWindow a (dst e)) (j : InWindow b (dst e))
    (v : Valid 2 7 (region a b).length t p q) (small : t < 4) :
    let n := (region a b).length
    ∃ x y, Walk 2 7 n t p q x y ∧ t < x+y+n ∧ Valid 2 7 n (t+1) x y :=
  addMiddle v (exposed ha hb i j) (by have := possible h;dsimp at this;omega) small

theorem validStart (w : Walk low high m t p q x y) : Valid low high m t p q := by
  cases w with
  | stay h => exact h
  | go h _ _ => exact h

theorem unitShift (v : Valid low high m t p q) (u : Valid low high m t x y) (d : distance p q x y = 1) :
    Core.Shift p (t-p-q) q x (t-x-y) y := by
  unfold Valid at v u
  unfold distance gap at d
  rcases lt_trichotomy p x with e|e|e
  · exact Or.inr (Or.inr (Or.inl (by omega)))
  · by_cases f : q < y
    · exact Or.inr (Or.inr (Or.inr (Or.inr (by omega))))
    exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
  exact Or.inr (Or.inl (by omega))

theorem preserve {P : ℕ → ℕ → ℕ → Prop}
    (link : ∀ r s z w, Valid low high m t r s → Valid low high m t z w →
      Core.Shift r (t-r-s) s z (t-z-w) w → P z (t-z-w) w → P r (t-r-s) s)
    (path : Walk low high m t p q x y) (h : P x (t-x-y) y) : P p (t-p-q) q := by
  induction path with
  | stay => exact h
  | go v d r ih =>
    exact link _ _ _ _ v (validStart r) (unitShift v (validStart r) d) (ih h)

#print axioms middleEntry
#print axioms preserve
end Torque.PairMoves
