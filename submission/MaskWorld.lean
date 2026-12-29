import MaskFive
namespace Torque.Mask
open scoped Classical
variable {G : Type} [AddGroup G] {a x y z w : Site}

noncomputable def arrow (f : Bits → Hop → G) (s t : Bits) : G :=
  if h : ∃ p, live (fun _ => True) s p ∧ step s p = t then f s h.choose else 0

theorem world (f : Bits → Hop → G) (a : Site) (s : Bits) (b : Bool) (u v : ℕ) :
    label f a s b u v = arrow f (read a s b u) (read a s b v) := by
  unfold arrow
  split
  · rename_i h
    obtain ⟨k,m⟩ := h.choose_spec
    have j (x) (i : hit h.choose x) : x ∈ nine a := by
      by_contra r
      have d := (changed (read a s b u) _ _).mpr i
      rw [m] at d
      simp [read,r] at d
    exact Act.value f (p:=h.choose) ⟨⟨j _ (.inl rfl),j _ (.inr rfl),k.2.2⟩,m⟩
  rename_i h
  have n : ¬∃ p, Act a s b u v p := by
    rintro ⟨p,d⟩
    exact h ⟨p,⟨trivial,trivial,d.ok.2.2⟩,d.eq⟩
  simp [label,n]

def toggle (s : Bits) (x : Site) : Bits := fun v => if x=v then !s v else s v
theorem readToggle (s : Bits) (b : Bool) (u : ℕ) (m : x ∈ nine a) :
    read a s b (u ^^^ 2^idx a x) = toggle (read a s b u) x := by
  funext v
  by_cases k : v ∈ nine a
  · simp only [toggle,inside _ _ _ k,Nat.testBit_xor,Nat.testBit_two_pow,inj m k]
    by_cases j : x=v <;> simp [j]
  have j : x≠v := by rintro rfl;contradiction
  simp [read,toggle,k,j]

noncomputable def tour (f : Bits → Hop → G) (s : Bits) (x y z w : Site) :=
  let m := toggle s x
  arrow f s (toggle m y) + (arrow f (toggle m y) (toggle m z) +
    (arrow f (toggle m z) (toggle m w) + arrow f (toggle m w) s))

theorem physicalCircle (f : Bits → Hop → G) (s : Bits)
    (m : x ∈ nine a) (n : y ∈ nine a) (r : z ∈ nine a) (t : w ∈ nine a) :
    circle f a s x y z w = tour f s x y z w := by
  simp only [circle,Window.circuit,world,jump,readToggle _ _ _ n,readToggle _ _ _ r,
    readToggle _ _ _ t,readToggle _ _ _ m,decode,tour]

theorem tourValue {f : Bits → Hop → G} {s : Bits} (j : Ready f s a)
    (d : 0 < PairMoves.num (nine a) s) (m : x ∈ nine a) (n : y ∈ nine a)
    (o : z ∈ nine a) (p : w ∈ nine a)
    (h : special s x y z w) (r : positive a x y z w) :
    tour f s x y z w = value f s a := by
  rw [← physicalCircle _ _ m n o p,ccwValue j d m n o p h r]
#print axioms tourValue
end Torque.Mask
