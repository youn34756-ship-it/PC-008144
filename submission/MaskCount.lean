import MaskRaw
namespace Torque.Mask
open PairMoves

theorem pack (n : ℕ) (f : ℕ → Bool) : ∃ u, u < 2^n ∧ ∀ i<n, u.testBit i = f i := by
  induction n generalizing f with
  | zero => exact ⟨0,by decide,by simp⟩
  | succ n ih =>
    obtain ⟨u,h,k⟩ := ih (fun i => f (i+1))
    refine ⟨2*u+(f 0).toNat,by rw [pow_succ];cases f 0 <;> simp <;> omega,?_⟩
    rintro (_|i) m
    · rw [Nat.testBit_zero]; cases f 0 <;> simp
    rw [Nat.testBit_succ,show (2*u+(f 0).toNat)/2=u by cases f 0 <;> simp; omega]
    exact k i (by omega)

def blank (a : Site) (s : Bits) : Bits := fun x => if x ∈ nine a then false else s x
theorem represent (a : Site) (s : Bits) (b : Bool) :
    ∃ u, u<512 ∧ read a (blank a s) b u = s := by
  obtain ⟨u,h,k⟩ := pack 9 (fun i => s (pos a i) ^^ b)
  refine ⟨u,h,?_⟩
  funext x
  by_cases m : x ∈ nine a
  · simp [read,m,k _ (bound m),onto m]
  simp [read,m,blank]

theorem numbered (a : Site) :
    nine a = [pos a 0,pos a 1,pos a 2,pos a 3,pos a 4,pos a 5,pos a 6,pos a 7,pos a 8] := by
  simp [nine,pos]; omega

theorem consNum (s : Bits) (x : Site) (D : List Site) :
    num (x::D) s = (s x).toNat + num D s := by
  unfold num
  cases e : s x <;> simp [e,Nat.add_comm]

theorem atPos (a : Site) (s : Bits) (b : Bool) (u i : ℕ) (m : i<9) :
    read a s b u (pos a i) = (u.testBit i ^^ b) := by
  rw [inside _ _ _ (mem a m),back _ m]

theorem digit (u i : ℕ) : (u.testBit i).toNat = u / 2^i % 2 := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  by_cases e : u / 2^i % 2 = 1
  · simp [e]
  simp [e];omega

theorem total (a : Site) (s : Bits) (b : Bool) (u : ℕ) :
    num (nine a) (read a s b u) = if b then 9 - Window.count u else Window.count u := by
  have c : Window.count u = (u.testBit 0).toNat + (u.testBit 1).toNat + (u.testBit 2).toNat + (u.testBit 3).toNat + (u.testBit 4).toNat + (u.testBit 5).toNat + (u.testBit 6).toNat + (u.testBit 7).toNat + (u.testBit 8).toNat := by
    simp only [digit,Window.count];simp
  have q (i : ℕ) : (!(u.testBit i)).toNat + (u.testBit i).toNat = 1 := by
    cases u.testBit i <;> rfl
  rw [numbered]
  simp only [consNum,show ∀ s, num [] s = 0 from fun _ => rfl]
  simp only [atPos _ _ _ _ _ (by decide : 0 < 9),atPos _ _ _ _ _ (by decide : 1 < 9),
    atPos _ _ _ _ _ (by decide : 2 < 9),atPos _ _ _ _ _ (by decide : 3 < 9),
    atPos _ _ _ _ _ (by decide : 4 < 9),atPos _ _ _ _ _ (by decide : 5 < 9),
    atPos _ _ _ _ _ (by decide : 6 < 9),atPos _ _ _ _ _ (by decide : 7 < 9),
    atPos _ _ _ _ _ (by decide : 8 < 9)]
  rw [c]
  cases b
  · simp [Nat.add_assoc]
  have a0 := q 0
  have a1 := q 1
  have a2 := q 2
  have a3 := q 3
  have a4 := q 4
  have a5 := q 5
  have a6 := q 6
  have a7 := q 7
  have a8 := q 8
  simp only [Bool.xor_true,↓reduceIte]
  clear c
  omega
#print axioms total
end Torque.Mask
