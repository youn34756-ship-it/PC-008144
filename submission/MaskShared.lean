import MaskDouble
namespace Torque.Mask
open PairMoves
variable {G : Type} [AddGroup G] {B : Board} {f : Bits → Hop → G}
    {a : Site} {s t : Bits} {b : Bool} {i j k : ℕ} {l : List Hop}

theorem initialEq (law : TokenLaws B f) (m : Covers B (pos a i)) (o : order i j k)
    (h : Uniform (privateSites (pos a i) a) (!b) s) :
    Window.central (label f a (blank a s) b) (faceTurn i j k) =
      value f (config a s b 16) (pos a i) := by
  rw [centralTour _ _ _ _ o]
  obtain ⟨x,y,z,w,r⟩ := crossGrid a o
  obtain ⟨_,hi,hj,hk,ni,nj,nk,_⟩ := orderInfo o
  have d := prior a s b o h
  refine tourValue (readyMiddle law m d) (lt_of_lt_of_le (by decide) d.1) x y z w ?_ r
  simp only [special,atFour,atRest _ _ _ hj nj,atRest _ _ _ hi ni,atRest _ _ _ hk nk]
  simp

theorem endEq (law : TokenLaws B f) (m : Covers B (pos a i)) (n : Covers B a)
    (o : order i j k) (h : Uniform (privateSites (pos a i) a) (!b) s)
    (r : Route (disk (nine (pos a i))) (config a s b 16) (config a t b (last j k)) l) :
    value f (config a t b (last j k)) (pos a i) =
      gen (label f a (blank a t) b) 3 (last j k) := by
  have e := prior a s b o h
  have y : occupied 3 6 (pos a i) (config a t b (last j k)) := by
    unfold occupied
    rw [← show num _ _ = num _ _ from r.count (nineND _)]
    exact e
  have z : occupied 3 6 a (config a t b (last j k)) := by
    unfold occupied config
    rw [total,(lastInfo o).2.2.2.1]
    cases b <;> decide
  obtain ⟨x,v,u,w,k1⟩ := crossGrid a o
  obtain ⟨_,hi,hj,hk,_,_,_,_,_,_,c⟩ := orderInfo o
  have g : positive a (pos a 4) (pos a j) (pos a i) (pos a k) := by
    rw [positive,back _ (by decide : 4<9),back _ hj,back _ hi,back _ hk];exact c
  have j1 := tourValue (readyMiddle law m y) (lt_of_lt_of_le (by decide) y.1) u w x v
    (lastSpecial a t b o) k1.next.next
  have j2 := tourValue (readyMiddle law n z) (lt_of_lt_of_le (by decide) z.1)
    (mem a hi) (mem a hk) (mem a (by decide : 4<9)) (mem a hj) (lastSpecial a t b o) g.next.next
  rw [← j1,j2,lastValue _ _ _ o]

theorem comparePath (law : TokenLaws B f) (m : Covers B (pos a i)) (n : Covers B a)
    (o : order i j k) (h : Uniform (privateSites (pos a i) a) (!b) s)
    (r : Route (disk (nine (pos a i))) (config a s b 16) (config a t b (last j k)) l) :
    Core.Carries (path f (config a s b 16) l)
      (Window.central (label f a (blank a s) b) (faceTurn i j k))
      (gen (label f a (blank a t) b) 3 (last j k)) := by
  have e := prior a s b o h
  rw [initialEq law m o h,← endEq law m n o h r]
  exact carry (readyMiddle law m e) r (lt_of_lt_of_le (by decide) e.1)
#print axioms comparePath
end Torque.Mask
