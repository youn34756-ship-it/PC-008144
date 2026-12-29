import Dozen
namespace Torque.PairMoves
/-- The union contains t tokens. Its two exclusive regions contain p and q.
The intersection has m sites and t-p-q tokens. -/
def Valid (low high m t p q : ℕ) : Prop :=
  p+m ≤ 9 ∧ q+m ≤ 9 ∧ p+q ≤ t ∧ t ≤ p+q+m ∧
    p+low ≤ t ∧ t ≤ p+high ∧ q+low ≤ t ∧ t ≤ q+high

theorem counts {low high m t p q i : ℕ} (e : t = p+i+q) :
    Valid low high m t p q ↔ p+m ≤ 9 ∧ q+m ≤ 9 ∧ i ≤ m ∧
      low ≤ p+i ∧ p+i ≤ high ∧ low ≤ q+i ∧ q+i ≤ high := by
  unfold Valid
  omega

def gap (a b : ℕ) := a-b+(b-a)
def distance (p q x y : ℕ) := gap p x + gap q y

inductive Walk (low high m t : ℕ) : ℕ → ℕ → ℕ → ℕ → Prop where
  | stay {p q} : Valid low high m t p q → Walk low high m t p q p q
  | go {p q r s x y} : Valid low high m t p q → distance p q r s = 1 →
      Walk low high m t r s x y → Walk low high m t p q x y

variable {low high m t p q x y : ℕ}
theorem closer (pos : 0 < m) (a : Valid low high m t p q) (b : Valid low high m t x y)
    (e : p ≠ x ∨ q ≠ y) :
    ∃ r s, Valid low high m t r s ∧ distance p q r s = 1 ∧
      distance r s x y < distance p q x y := by
  unfold Valid at *
  unfold distance gap
  by_cases u : p+q < t ∧ p < x
  · exact ⟨p+1,q,by omega⟩
  by_cases v : p+q < t ∧ q < y
  · exact ⟨p,q+1,by omega⟩
  by_cases w : t < p+q+m ∧ x < p
  · exact ⟨p-1,q,by omega⟩
  exact ⟨p,q-1,by omega⟩

theorem connected {p q : ℕ} (pos : 0 < m) (a : Valid low high m t p q) (b : Valid low high m t x y) :
    Walk low high m t p q x y := by
  by_cases e : p = x ∧ q = y
  · obtain ⟨rfl,rfl⟩ := e
    exact .stay a
  obtain ⟨r,s,h,d,l⟩ := closer pos a b (by omega)
  exact .go a d (connected pos h b)
termination_by distance p q x y

#print axioms connected
end Torque.PairMoves
