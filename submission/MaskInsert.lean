import MaskCommute
namespace Torque.Mask
open PairMoves
variable {D : List Site} {a : Site} {b : Bool} {s : Bits} {e p : Hop}
    {u v : ℕ} {G : Type} [AddGroup G] {f : Bits → Hop → G}

def inward (e : Hop) (b : Bool) := if b then rev e else e

theorem insertStep (s : Bits) (b : Bool) (u : ℕ) (h : src e ∉ nine a) (m : dst e ∈ nine a) :
    step (read a (blank a s) b u) (inward e b) =
      read a (blank a (step s e)) b (u ^^^ 2^idx a (dst e)) := by
  have k (t : Bits) : step t (inward e b) = step t e := by
    cases b
    · rfl
    exact stepReverse _ _
  rw [k]
  funext x
  by_cases j : x ∈ nine a
  · have n : src e ≠ x := by rintro rfl; contradiction
    simp only [step,inside _ _ _ j,hit,n,false_or,Nat.testBit_xor,Nat.testBit_two_pow,inj m j]
    by_cases d : dst e = x <;> simp [d]
  simp [step,read,blank,j]

theorem insertLive (c : Covers (disk D) a) (h : PairMoves.beyond D a (src e))
    (m : dst e ∈ nine a) (k : s (src e) = !b) (d : u.testBit (idx a (dst e)) = false) :
    live (disk D) (read a (blank a s) b u) (inward e b) := by
  have r := c _ m
  have i : disk D (src e) := h.1
  cases b <;> simp [live,inward,outside _ _ h.2,inside _ _ _ m,i,r,d,k]

theorem insertSheet (law : TokenLaws (disk D) f) (c : Covers (disk D) a)
    (h : PairMoves.beyond D a (src e)) (m : dst e ∈ nine a) (k : s (src e) = !b) :
    Window.SheetAt (label f a (blank a s) b) (label f a (blank a (step s e)) b)
      (fun u => f (read a (blank a s) b u) (inward e b)) (idx a (dst e)) := by
  intro u v l d t
  obtain ⟨p,j⟩ := realize a (blank a s) b ((moveIff _ _).mp l)
  have x : ¬hit p (src e) := by
    rintro (i|i)
    · exact h.2 (i ▸ j.ok.1)
    exact h.2 (i ▸ j.ok.2.1)
  have y : ¬hit p (dst e) := by
    intro i
    have n := (diff _ _ _).mp (j.mark i)
    exact n (d.trans t.symm)
  have r : apart p e := by
    intro z n
    rintro (rfl|rfl)
    · exact x n
    exact y n
  have g : apart p (inward e b) := by
    cases b
    · exact r
    exact fun z i q => r z i ((hitRev e z).mp q)
  exact slideHop law c j (insertLive c h m k d) g
    (insertStep s b u h.2 m) (insertStep s b v h.2 m)
#print axioms insertSheet
end Torque.Mask
