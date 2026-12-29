import MaskGrid
namespace Torque.Mask

def read (a : Site) (s : Bits) (b : Bool) (u : ℕ) : Bits :=
  fun x => if x ∈ nine a then u.testBit (idx a x) ^^ b else s x
variable {a x : Site} {s : Bits} {b : Bool} {u v : ℕ} {p : Hop}

theorem inside (s : Bits) (b : Bool) (u : ℕ) (m : x ∈ nine a) :
    read a s b u x = (u.testBit (idx a x) ^^ b) := by simp [read,m]

theorem delta (s : Bits) (b : Bool) (u v : ℕ) (m : x ∈ nine a) :
    read a s b u x ≠ read a s b v x ↔ (u ^^^ v).testBit (idx a x) = true := by
  rw [inside _ _ _ m,inside _ _ _ m,diff]
  cases b <;> simp

theorem flip (s : Bits) (b : Bool) (h : src p ∈ nine a) (k : dst p ∈ nine a)
    (m : u ^^^ v = edge (idx a (src p)) (idx a (dst p))) :
    step (read a s b u) p = read a s b v := by
  funext x
  by_cases t : x ∈ nine a
  · have d := delta s b u v t
    rw [m,bit,inj h t,inj k t] at d
    change (_ ↔ hit p x) at d
    unfold step
    split
    · rename_i e
      have j := d.mpr e
      revert j; cases read a s b u x <;> cases read a s b v x <;> decide
    exact Classical.byContradiction (fun i => by have := d.mp i;contradiction)
  have j : ¬ hit p x := by rintro (rfl|rfl) <;> contradiction
  simp [step,j,read,t]

structure Act (a : Site) (s : Bits) (b : Bool) (u v : ℕ) (p : Hop) : Prop where
  ok : live (disk (nine a)) (read a s b u) p
  eq : step (read a s b u) p = read a s b v

theorem Act.reverse (d : Act a s b u v p) : Act a s b v u (rev p) :=
  ⟨by rw [← d.eq];exact reverseLive d.ok,by rw [← d.eq,undoStep]⟩

theorem realize (a : Site) (s : Bits) (b : Bool) (m : Link u v) :
    ∃ p, Act a s b u v p := by
  obtain ⟨i,j,h,k,l⟩ := splitEdge _ m.1
  have t := m.2
  rw [l,pairHop] at t
  obtain ⟨p,hp,kp⟩ := (side a h k).mp (l ▸ m.1)
  have g : src p ∈ nine a := hp.symm ▸ mem a h
  have f : dst p ∈ nine a := kp.symm ▸ mem a k
  have r : idx a (src p) = i := by rw [hp,back _ h]
  have z : idx a (dst p) = j := by rw [kp,back _ k]
  have e := flip (u:=u) (v:=v) s b g f (by rw [r,z,l])
  have n : read a s b u (src p) ≠ read a s b u (dst p) := by
    rw [inside _ _ _ g,inside _ _ _ f,r,z]
    cases b <;> simpa using t
  cases d : read a s b u (src p)
  · rw [d] at n
    refine ⟨rev p,⟨by rw [live,revSrc,revDst];exact ⟨f,g,by simpa using Ne.symm n,d⟩,?_⟩⟩
    rw [stepReverse,e]
  rw [d] at n
  exact ⟨p,⟨⟨g,f,d,by simpa using Ne.symm n⟩,e⟩⟩
#print axioms realize
end Torque.Mask
