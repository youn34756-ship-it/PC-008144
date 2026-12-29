import MaskSquare
namespace Torque.Mask
def edge (i j : ℕ) := 2^i ||| 2^j

theorem bit (i j k : ℕ) : (edge i j).testBit k = true ↔ i=k ∨ j=k := by
  simp [edge,Nat.testBit_or,Nat.testBit_two_pow]

theorem pairHop (u i j : ℕ) : Window.hop u (edge i j) = true ↔ u.testBit i ≠ u.testBit j := by
  have low : (u &&& edge i j) = 0 ↔ u.testBit i = false ∧ u.testBit j = false := by
    constructor
    · intro e
      have a := congrArg (fun t : ℕ => t.testBit i) e
      have b := congrArg (fun t : ℕ => t.testBit j) e
      simp [Nat.testBit_and,(bit i j i).mpr (.inl rfl),(bit i j j).mpr (.inr rfl)] at a b
      exact ⟨a,b⟩
    rintro ⟨a,b⟩
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and]
    by_cases c : (edge i j).testBit k = true
    · rcases (bit i j k).mp c with rfl|rfl <;> simp [a,b]
    simp [c]
  have high : (u &&& edge i j) = edge i j ↔ u.testBit i = true ∧ u.testBit j = true := by
    constructor
    · intro e
      have a := congrArg (fun t : ℕ => t.testBit i) e
      have b := congrArg (fun t : ℕ => t.testBit j) e
      simp [Nat.testBit_and,(bit i j i).mpr (.inl rfl),(bit i j j).mpr (.inr rfl)] at a b
      exact ⟨a,b⟩
    rintro ⟨a,b⟩
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and]
    by_cases c : (edge i j).testBit k = true
    · rcases (bit i j k).mp c with rfl|rfl <;> simp [a,b]
    simp [c]
  simp only [Window.hop,Bool.and_eq_true,bne_iff_ne,ne_eq,low,high]
  cases u.testBit i <;> cases u.testBit j <;> decide

theorem diff (u v k : ℕ) : (u ^^^ v).testBit k = true ↔ u.testBit k ≠ v.testBit k := by
  simp [Nat.testBit_xor]

theorem high (u : ℕ) (b : u < 512) (i : ℕ) (n : 9 ≤ i) : u.testBit i = false := by
  have m : u%2^9 = u := Nat.mod_eq_of_lt b
  rw [← m,Nat.testBit_mod_two_pow]
  simp [Nat.not_lt.mpr n]

def Link (u v : ℕ) := u ^^^ v ∈ Window.sides ∧ Window.hop u (u ^^^ v) = true
theorem moveIff (u v : ℕ) : v ∈ Window.moves u ↔ Link u v := by
  rw [Window.moves,List.mem_map]
  constructor
  · rintro ⟨e,j,rfl⟩
    have eq : u ^^^ (u ^^^ e) = e := by
      apply Nat.eq_of_testBit_eq
      intro k
      simp [Nat.testBit_xor]
    rw [Link,eq]
    exact List.mem_filter.mp j
  intro m
  refine ⟨u ^^^ v,List.mem_filter.mpr m,?_⟩
  apply Nat.eq_of_testBit_eq
  intro k
  simp [Nat.testBit_xor]

theorem splitEdge (e : ℕ) (m : e ∈ Window.sides) :
    ∃ i j, i < 9 ∧ j < 9 ∧ e = edge i j := by
  simp [Window.sides] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨0,1,by decide⟩
  · exact ⟨1,2,by decide⟩
  · exact ⟨3,4,by decide⟩
  · exact ⟨4,5,by decide⟩
  · exact ⟨6,7,by decide⟩
  · exact ⟨7,8,by decide⟩
  · exact ⟨0,3,by decide⟩
  · exact ⟨1,4,by decide⟩
  · exact ⟨2,5,by decide⟩
  · exact ⟨3,6,by decide⟩
  · exact ⟨4,7,by decide⟩
  exact ⟨5,8,by decide⟩
#print axioms pairHop
end Torque.Mask
