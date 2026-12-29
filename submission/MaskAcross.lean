import MaskJoinPorts
namespace Torque.Mask
open Window
variable {G : Type} [AddGroup G] {f F K H : Label G} {a b c d g : ℕ → G} {j k : ℕ}
    {u v : Window.Turn}
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

theorem acrossData (m : midSlot j) (n : j+k=8) :
    ∃ x y z w, (16 ^^^ 2^j) ∈ states 2 ∧ arc k (16 ^^^ 2^j) x ∧
      x ∈ states 2 ∧ (y,z,w) ∈ turns x ∧ liftable k x y z w ∧
      last j k ∈ states 3 ∧ (x ^^^ 2^k) ∈ moves (last j k) := by
  rcases m with rfl|rfl|rfl|rfl
  · have : k=7 := by omega
    subst k;exact ⟨17,3,5,33,by decide⟩
  · have : k=5 := by omega
    subst k;exact ⟨17,129,65,9,by decide⟩
  · have : k=3 := by omega
    subst k;exact ⟨20,36,260,132,by decide⟩
  have : k=1 := by omega
  subst k;exact ⟨80,96,320,192,by decide⟩

theorem moveGen {x y l : ℕ} (p : Certified F l g) (m : x ∈ states l) (n : y ∈ moves x) :
    Core.Carries (F x y) (g x) (g y) := by
  simpa [Core.Carries] using p.carry (.cons m n (.nil _))

theorem acrossPath (m : midSlot j) (n : j+k=8)
    (x : SheetAt f F a j) (y : SheetAt F H b k) (p : Certified F 2 g)
    (h : Raw H) (r : u ∈ turns 16) (s : avoids u j) :
    Core.Carries (a 16 + b (16 ^^^ 2^j)) (central f u) (gen H 3 (last j k)) := by
  obtain ⟨v,w,z,t,i,l,o,q,c1,c2,c3⟩ := acrossData m n
  have e : circuit F v w z t = g v := p.turn _ o _ q
  have a1 := genSpec (three h)
  have a2 := liftAt y a1 _ _ _ _ c1
  rw [e] at a2
  have k1 : sideSlot j := by unfold sideSlot midSlot at *;omega
  exact Core.compose (limited x p k1 r s)
    (PairMoves.diamond (moveGen p i l.1) (moveGen a1 c2 c3) a2 (y _ _ l.1 l.2.1 l.2.2))

theorem acrossEq (m : midSlot j) (n : midSlot k) (e : j+k=8)
    (t : Twin f F K H a b c d j k) (p : ∃ g, Certified F 2 g) (q : ∃ g, Certified K 2 g)
    (h : Raw H) (r : u ∈ turns 16) (s : avoids u j) (r' : v ∈ turns 16) (s' : avoids v k) :
    central f u = central f v := by
  have l : (16:ℕ).testBit j = false := by rcases m with rfl|rfl|rfl|rfl <;> decide
  have o : (16:ℕ).testBit k = false := by rcases n with rfl|rfl|rfl|rfl <;> decide
  have v1 := acrossPath m e t.left t.nextL (genSpec p) h r s
  have v2 := acrossPath n (show k+j=8 by omega) t.right t.nextR (genSpec q) h r' s'
  have w : last k j = last j k := by simp only [last,Nat.xor_assoc,Nat.xor_comm (2^k) (2^j)]
  rw [w,← t.cross _ l o] at v2
  exact Core.pull v1 v2
#print axioms acrossEq
end Torque.Mask
