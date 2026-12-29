import MaskRead
namespace Torque.Mask
variable {a x : Site} {s : Bits} {b : Bool} {u v w z : ℕ} {p q : Hop}

theorem encodeMove (d : live (disk (nine a)) (read a s b u) p) :
    ∃ v, Link u v ∧ Act a s b u v p := by
  have h : src p ∈ nine a := d.1
  have k : dst p ∈ nine a := d.2.1
  let t := edge (idx a (src p)) (idx a (dst p))
  have m : u ^^^ (u ^^^ t) = t := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp [Nat.testBit_xor]
  refine ⟨u ^^^ t,?_,d,flip s b h k m⟩
  rw [Link,m]
  refine ⟨(code h k).mpr ⟨p,rfl,rfl⟩,(pairHop _ _ _).mpr ?_⟩
  have j := d.2.2
  rw [inside _ _ _ h,inside _ _ _ k] at j
  intro e
  rw [e,j.2] at j
  contradiction

theorem small (d : Link u v) (h : u < 512) : v < 512 := by
  have m : v % 2^9 = v := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow]
    by_cases k : i < 9
    · simp [k]
    obtain ⟨l,r,n,t,e⟩ := splitEdge _ d.1
    have w : ¬ (u ^^^ v).testBit i = true := by rw [e,bit];omega
    rw [diff,not_not,high _ h i (by omega)] at w
    simp [k,← w]
  exact m ▸ (show v % 2^9 < 512 from Nat.mod_lt _ (by decide))

theorem Act.mark (d : Act a s b u v p) (m : hit p x) :
    (u ^^^ v).testBit (idx a x) = true := by
  have i : x ∈ nine a := by
    rcases m with rfl|rfl
    · exact d.ok.1
    exact d.ok.2.1
  apply (delta s b u v i).mp
  rw [← d.eq]
  exact Ne.symm ((changed _ _ _).mpr m)

theorem Act.separate (d : Act a s b u v p) (e : Act a s b w z q)
    (k : (u ^^^ v) &&& (w ^^^ z) = 0) : apart p q := by
  intro x m n
  have i := congrArg (fun t : ℕ => t.testBit (idx a x)) k
  simp [Nat.testBit_and,d.mark m,e.mark n] at i
#print axioms encodeMove
#print axioms Act.separate
end Torque.Mask
