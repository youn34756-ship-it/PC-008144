import MaskBend
namespace Torque.Mask
open PairMoves
variable {D : List Site} {a : Site} {s : Bits} {b : Bool} {i j k : ℕ} {p q : Hop}
    {G : Type} [AddGroup G] {f : Bits → Hop → G}

theorem twoPorts.twin (h : twoPorts D a s b j k p q)
    (law : TokenLaws (disk D) f) (w : WindowAt D a) :
    ∃ u v x y, Window.Twin (label f a (blank a s) b)
      (label f a (blank a (step s p)) b) (label f a (blank a (step s q)) b)
      (label f a (blank a (step (step s p) q)) b) u v x y j k := by
  have c : Covers (disk D) a := fun _ i => nineSub w i
  have m := h.jp
  have n := h.kq
  subst j k
  have t : step s p (src q) = !b := by
    rw [step,ite_eq_right (show ¬hit p (src q) from fun l => h.dis _ l (.inl rfl)),h.mq]
  have r : step s q (src p) = !b := by
    rw [step,ite_eq_right (h.dis _ (.inl rfl)),h.mp]
  have l := insertSheet law c h.xp h.yp r
  rw [swapStep s q p] at l
  refine ⟨_,_,_,_,insertSheet law c h.xp h.yp h.mp,insertSheet law c h.xq h.yq h.mq,
    insertSheet law c h.xq h.yq t,l,?_⟩
  intro u y z
  have ap : apart (inward p b) (inward q b) := by
    cases b
    · exact h.dis
    exact fun x i j => h.dis x ((hitRev p x).mp i) ((hitRev q x).mp j)
  have o := law.commute (insertLive c h.xp h.yp h.mp y) (insertLive c h.xq h.yq h.mq z) ap
  rw [insertStep _ _ _ h.xp.2 h.yp,insertStep _ _ _ h.xq.2 h.yq] at o
  exact o

theorem bentEqual (o : order i j k) (t : twoPorts D a s b j k p q)
    (law : TokenLaws (disk D) f) (w : WindowAt D a) :
    ∃ e ∈ Window.turns 16, Window.avoids e j ∧
      Window.central (label f a (blank a s) b) (faceTurn i j k) =
      Window.central (label f a (blank a s) b) e := by
  have c : Covers (disk D) a := fun _ i => nineSub w i
  obtain ⟨_,_,_,_,h⟩ := t.twin law w
  obtain ⟨e,n,r,v⟩ := oppositePath o h.left h.nextL (raw law c _ _)
  exact ⟨e,n,r,Core.pull (bentPath o h (raw law c _ _) (raw law c _ _) (raw law c _ _)) v⟩

def AvoidPairs (D : List Site) (a : Site) (s : Bits) (b : Bool) :=
  ∀ i j, i<9 → j<9 → edge i j ∈ Window.sides →
    ∃ c, entry D a s b c ∧ c≠i ∧ c≠j

theorem blockedTurn (nd : D.Nodup) (cn : Connected (disk D)) (bal : Balanced D)
    (w : WindowAt D a) (u : Reach (disk D) s) (d : sparse a s b)
    (o : order i j k) (m : entry D a s b j) (n : entry D a s b k)
    (g : ∀ c, entry D a s b c → c=i ∨ c=j ∨ c=k)
    (y : faceTurn i j k ∈ Window.turns 16) :
    ∃ e ∈ Window.turns 16, free D a s b e ∧
      Window.central (centered D a s b) (faceTurn i j k) =
      Window.central (centered D a s b) e := by
  have x : midSlot j ∧ midSlot k ∧ j≠k := by
    simp [order] at o
    unfold midSlot
    omega
  have z : ∀ c, entry D a s b c → c=j ∨ c=k ∨ fork c j k ∨ fork c k j := by
    intro c h
    rcases g c h with rfl|rfl|rfl
    · exact .inr (.inr (orderInfo o).1)
    · exact .inl rfl
    exact .inr (.inl rfl)
  obtain ⟨_,_,_,_,r,t⟩ := locateTwo nd cn bal w u d x.1 x.2.1 x.2.2 m n z
  obtain ⟨e,l,v,k1⟩ := bentEqual o t (detectorLaws _) w
  exact ⟨e,l,⟨j,m,v⟩,restoreEq (detectorLaws _) (fun _ j => nineSub w j) r y l k1⟩
#print axioms blockedTurn
end Torque.Mask
