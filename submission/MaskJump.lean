import MaskOrient
namespace Torque.Mask
variable {a x y : Site} {s : Bits} {b : Bool} {p : Hop}
    {G : Type} [AddGroup G]

theorem indexBit (s : Bits) (b : Bool) (h : x ∈ nine a) :
    (index a s b).testBit (idx a x) = (s x ^^ b) := by
  have t := congrFun (decode a s b) x
  rw [inside _ _ _ h] at t
  rw [← t];simp

theorem jumpBit (u i j k : ℕ) :
    (jump u i j).testBit k = ((u.testBit k ^^ decide (i=k)) ^^ decide (j=k)) := by
  simp [jump,Nat.testBit_xor,Nat.testBit_two_pow]

theorem jumpSymm (u i j : ℕ) : jump u i j = jump u j i := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [jumpBit,jumpBit]
  cases decide (i=k) <;> cases decide (j=k) <;> simp

theorem jumpChain (u i j k : ℕ) : jump (jump u i j) j k = jump u i k := by
  apply Nat.eq_of_testBit_eq
  intro r
  rw [jumpBit,jumpBit,jumpBit];simp

theorem follow (b : Bool) (h : live (disk (nine a)) s p) :
    index a (step s p) b = jump (index a s b) (idx a (src p)) (idx a (dst p)) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [jumpBit]
  have x : src p ∈ nine a := h.1
  have y : dst p ∈ nine a := h.2.1
  by_cases m : i<9
  · let z := pos a i
    have d : z ∈ nine a := mem a m
    have e : i = idx a z := (back a m).symm
    rw [e,indexBit _ _ d,indexBit _ _ d]
    simp only [inj x d,inj y d]
    have j := ends p
    by_cases r : src p = z
    · have k : dst p ≠ z := by rw [← r];exact Ne.symm j
      simp [step,hit,r,k]
    by_cases k : dst p = z <;> simp [step,hit,r,k]
  have r := bound x
  have k := bound y
  simp [high _ (limit _ _ _) i (by omega),show idx a (src p) ≠ i by omega,
    show idx a (dst p) ≠ i by omega]

theorem hopLabel (f : Bits → Hop → G) (b : Bool) (h : live (disk (nine a)) s p) :
    label f a (blank a s) b (index a s b) (index a (step s p) b) = f s p := by
  rw [(trans b h).2.value,decode]
#print axioms follow
end Torque.Mask
