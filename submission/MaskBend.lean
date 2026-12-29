import MaskTwoPorts
namespace Window
variable {G : Type} [AddGroup G] {f F K H : Label G} {a b c d : ℕ → G} {j k : ℕ}

theorem shortcut (h : Raw f) (u v w z : ℕ) (p : cycleOK u v w z = true) :
    f u v + f v w = f u z + f z w := by
  have m := h.tile u v w z p
  unfold circuit at m
  rw [h.reverse z w, h.reverse u z, ← neg_add_rev, ← add_assoc] at m
  exact add_right_cancel (b := -(f u z + f z w)) (m.trans (add_neg_cancel _).symm)

def bendTest (j k u v w z : ℕ) :=
  arc j u v ∧ arc j v w ∧
  cycleOK (u ^^^ 2^j) (v ^^^ 2^j) (w ^^^ 2^j) z = true ∧
  arc k (u ^^^ 2^j) z ∧ arc k z (w ^^^ 2^j)
instance (j k u v w z : ℕ) : Decidable (bendTest j k u v w z) := by
  unfold bendTest; infer_instance

def twice (j k u : ℕ) := (u ^^^ 2^j) ^^^ 2^k
theorem bend (s : SheetAt f F a j) (t : SheetAt F H b k) (h : Raw F)
    (u v w z : ℕ) (p : bendTest j k u v w z) :
    f u v + f v w + (a w + b (w ^^^ 2^j)) =
    a u + b (u ^^^ 2^j) + (H (twice j k u) (z ^^^ 2^k) + H (z ^^^ 2^k) (twice j k w)) := by
  obtain ⟨x,y,m,n,o⟩ := p
  unfold twice
  rw [← add_assoc,add_assoc (f u v),s _ _ y.1 y.2.1 y.2.2,← add_assoc,s _ _ x.1 x.2.1 x.2.2,
    add_assoc (a u),shortcut h _ _ _ _ m,add_assoc,add_assoc (F _ _),t _ _ o.1 o.2.1 o.2.2,
    ← add_assoc (F _ _),t _ _ n.1 n.2.1 n.2.2]
  simp only [add_assoc]

structure Twin (f F K H : Label G) (a b c d : ℕ → G) (j k : ℕ) : Prop where
  left : SheetAt f F a j
  right : SheetAt f K c k
  nextL : SheetAt F H b k
  nextR : SheetAt K H d j
  cross : ∀ u : ℕ, u.testBit j = false → u.testBit k = false →
    a u + b (u ^^^ 2^j) = c u + d (u ^^^ 2^k)
end Window

namespace Torque.Mask
open Window
variable {G : Type} [AddGroup G] {f F K H : Label G} {a b c d : ℕ → G} {i j k : ℕ}
set_option maxRecDepth 6000
set_option maxHeartbeats 1500000
theorem bendData (o : order i j k) :
    bendTest k j 16 (2^j) (2^i) (16 ^^^ 2^i) ∧
    bendTest j k (2^i) (2^k) 16 (16 ^^^ 2^i) ∧
    (16:ℕ).testBit j = false ∧ (16:ℕ).testBit k = false ∧
    (2^i:ℕ).testBit j = false ∧ (2^i:ℕ).testBit k = false ∧
    twice j k 16 ∈ states 3 ∧
    ((16 ^^^ 2^i) ^^^ 2^j,twice j k (2^i),(16 ^^^ 2^i) ^^^ 2^k) ∈ turns (twice j k 16) := by
  simp [order] at o
  rcases o with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide

theorem bentPath (o : order i j k) (t : Twin f F K H a b c d j k)
    (x : Raw F) (y : Raw K) (h : Raw H) :
    Core.Carries (a 16 + b (16 ^^^ 2^j)) (central f (faceTurn i j k)) (gen H 3 (last j k)) := by
  obtain ⟨l,r,m,n,u,v,s,p⟩ := bendData o
  have h1 := bend t.right t.nextR y _ _ _ _ l
  have h2 := bend t.left t.nextL x _ _ _ _ r
  have e (z : ℕ) : twice k j z = twice j k z := by
    simp only [twice,Nat.xor_assoc,Nat.xor_comm (2^k) (2^j)]
  rw [← t.cross 16 m n,← t.cross _ u v,e,e] at h1
  have w := (genSpec (three h)).turn _ s _ p
  unfold Core.Carries
  change circuit f 16 (2^j) (2^i) (2^k) + _ = _ + gen H 3 (twice j k 16)
  rw [← w]
  change circuit f 16 (2^j) (2^i) (2^k) + _ = _ +
    circuit H (twice j k 16) ((16 ^^^ 2^i) ^^^ 2^j) (twice j k (2^i)) ((16 ^^^ 2^i) ^^^ 2^k)
  unfold circuit
  rw [← add_assoc (f 16 _),add_assoc (f 16 _ + _),h2,← add_assoc (f 16 _ + _),h1]
  simp only [add_assoc]
#print axioms bentPath
end Torque.Mask
