import Gate
namespace Torque
variable {D A C : List Site} {B : Board} {e p q u v : Hop} {s : Bits} {i : Bool}

def Uniform (A : List Site) (i : Bool) (s : Bits) := ∀ x ∈ A, s x = i

/-- A union of components after the two ends of the marked edge are removed. -/
structure Side (B : Board) (e : Hop) (A : List Site) : Prop where
  off : ∀ x ∈ A, ¬hit e x
  closed : ∀ q, B (src q) → B (dst q) → apart e q → (src q ∈ A ↔ dst q ∈ A)

theorem Uniform.unchanged (a : ∀ x ∈ A, ¬hit q x) :
    Uniform A i (step s q) ↔ Uniform A i s := by
  unfold Uniform
  simp only [step]
  exact forall_congr' fun x => forall_congr' fun m => by rw [ite_eq_right (a x m)]

theorem Side.across (h : Side B e A) (m : Uses e p) :
    Uniform A i (step s p) ↔ Uniform A i s :=
  Uniform.unchanged (fun x a u => h.off x a ((m.hitEq x).mp u))

theorem Uniform.impossible (a : live B s q) (x : src q ∈ A) (y : dst q ∈ A) :
    ¬Uniform A i s := by
  intro h
  have z := (h _ x).trans (h _ y).symm
  rw [a.2.2.1,a.2.2.2] at z
  contradiction

theorem Side.other (h : Side B e A) (a : live B s q) (d : apart e q) :
    Uniform A i (step s q) ↔ Uniform A i s := by
  have t := h.closed q a.1 a.2.1 d
  by_cases j : src q ∈ A
  · exact iff_of_false (Uniform.impossible (reverseLive a) (t.mp j) (by rwa [revDst]))
      (Uniform.impossible a j (t.mp j))
  apply Uniform.unchanged
  intro x k
  rintro (r|r) <;> subst x
  · exact j k
  · exact j (t.mpr k)

def Mark (A C : List Site) (i : Bool) (s : Bits) :=
  Uniform A i s ∧ Uniform C (!i) s

/-- A matching using the marked edge meets one of the two selected
regions at its opposite edge. -/
def Visible (B : Board) (e : Hop) (A C : List Site) :=
  ∀ p q u v, B (src q) → B (dst q) → apart p q → rewired p q u v →
    Uses e p → src q ∈ A ∨ src q ∈ C

theorem neckGate (ha : Side B e A) (hc : Side B e C) (m : Visible B e A C) (i : Bool) :
    Gate B e (Mark A C i) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro s p _ k
    exact and_congr (ha.across k) (hc.across k)
  · intro s q h d
    exact and_congr (ha.other h d) (hc.other h d)
  · intro s p q u v _ k d l h z
    have a : apart e q := fun x b => d _ ((h.hitEq _).mpr b)
    rcases m p q u v k.1 k.2.1 d l h with y|y
    · exact Uniform.impossible k y ((ha.closed _ k.1 k.2.1 a).mp y) z.1
    · exact Uniform.impossible k y ((hc.closed _ k.1 k.2.1 a).mp y) z.2
#print axioms neckGate
end Torque
