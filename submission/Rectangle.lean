import Token
import Transport

namespace Window

variable {A : Type*} [AddGroup A] (f : Label A)

structure MovesOnly (f : Label A) : Prop where
  undo : ∀ u v, f u v + f v u = 0
  replace : ∀ u v t w, cycleOK u v t w = true →
    f u v + f v t = f u w + f w t

theorem reroute (h : MovesOnly f) (u v t w : Nat) (e : cycleOK u v t w = true) (l : A) :
    f u v + (f v t + l) = f u w + (f w t + l) := by
  rw [← add_assoc, h.replace _ _ _ _ e, add_assoc]

/-- Bottom row masks 1,2,4 and top row 8,16,32. At {2,32} a turn on the
left is transported by moving from 2 to 1 to a turn on the right at {1,32}.
The argument uses no choice of spanning tree and no commutativity of A. -/
theorem across (h : MovesOnly f) :
    Core.Carries (f 34 33) (circuit f 34 48 40 33) (circuit f 33 17 3 5) := by
  have r := reroute f h
  have eq : circuit f 34 48 40 33 =
      f 34 33 + (circuit f 33 17 3 5 + f 33 34) := by
    calc
      _ = f 34 18 + (f 18 34 + circuit f 34 48 40 33) := by
        rw [← add_assoc, h.undo, zero_add]
      _ = _ := by
        unfold circuit
        simp only [add_assoc]
        rw [r 18 34 48 20 rfl, r 20 48 40 12 rfl,
            r 18 20 12 10 rfl, r 12 40 33 5 rfl,
            r 10 12 5 3 rfl, r 18 10 3 17 rfl, r 34 18 17 33 rfl]
  unfold Core.Carries
  rw [eq, add_assoc, add_assoc, h.undo, add_zero]

/-- Complement all six local bits to move holes instead of particles. -/
theorem acrossHoles (h : MovesOnly f) :
    Core.Carries (f 29 30) (circuit f 29 15 23 30) (circuit f 30 46 60 58) := by
  have r := reroute f h
  have eq : circuit f 29 15 23 30 =
      f 29 30 + (circuit f 30 46 60 58 + f 30 29) := by
    calc
      _ = f 29 45 + (f 45 29 + circuit f 29 15 23 30) := by
        rw [← add_assoc, h.undo, zero_add]
      _ = _ := by
        unfold circuit
        simp only [add_assoc]
        rw [r 45 29 15 43 rfl, r 43 15 23 51 rfl,
            r 45 43 51 53 rfl, r 51 23 30 58 rfl,
            r 53 51 58 60 rfl, r 45 53 60 46 rfl, r 29 45 46 30 rfl]
  unfold Core.Carries
  rw [eq, add_assoc, add_assoc, h.undo, add_zero]

#print axioms across
#print axioms acrossHoles
end Window
