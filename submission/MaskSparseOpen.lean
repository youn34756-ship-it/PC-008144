import MaskAcross
namespace Torque.Mask
open PairMoves
variable {D : List Site} {a : Site} {s : Bits} {b : Bool} {i j k : ℕ} {e f : Window.Turn}

theorem jointUnless (x : Window.sideSlot i) (y : Window.sideSlot j)
    (h : ¬(midSlot i ∧ midSlot j ∧ i+j=8)) :
    ∃ e ∈ Window.turns 16, Window.avoids e i ∧ Window.avoids e j := by
  have m : ∀ a b : Fin 9, a.val≠4 → b.val≠4 →
      ¬((a.val=1 ∨ a.val=3 ∨ a.val=5 ∨ a.val=7) ∧ (b.val=1 ∨ b.val=3 ∨ b.val=5 ∨ b.val=7)
        ∧ a.val+b.val=8) →
      (Window.turns 16).any (fun t => decide (Window.avoids t a.val ∧ Window.avoids t b.val)) = true := by
    decide
  obtain ⟨t,n,o⟩ := List.any_eq_true.mp (m ⟨i,x.1⟩ ⟨j,y.1⟩ x.2 y.2 h)
  exact ⟨t,n,of_decide_eq_true o⟩

theorem freeEq (nd : D.Nodup) (cn : Connected (disk D)) (bal : Balanced D)
    (w : WindowAt D a) (u : Reach (disk D) s) (d : sparse a s b)
    (m : e ∈ Window.turns 16) (n : f ∈ Window.turns 16)
    (v : free D a s b e) (y : free D a s b f) :
    Window.central (centered D a s b) e = Window.central (centered D a s b) f := by
  obtain ⟨j,p,l⟩ := v
  obtain ⟨k,q,r⟩ := y
  obtain ⟨_,g⟩ := looseFree nd cn bal w u d p
  obtain ⟨_,h⟩ := looseFree nd cn bal w u d q
  by_cases z : midSlot j ∧ midSlot k ∧ j+k=8
  · have ne : j ≠ k := by have := (slot p).2;omega
    by_cases g1 : ∃ i, entry D a s b i ∧ i≠j ∧ i≠k
    · obtain ⟨i,o,i1,i2⟩ := g1
      obtain ⟨_,t⟩ := looseFree nd cn bal w u d o
      obtain ⟨e1,e2,e3,e4⟩ := jointUnless (slot p) (slot o) (by omega)
      obtain ⟨f1,f2,f3,f4⟩ := jointUnless (slot q) (slot o) (by omega)
      rw [g _ m l,h _ n r,← g _ e2 e3,← h _ f2 f3,t _ e2 e4,t _ f2 f4]
    have v : ∀ c, entry D a s b c → c=j ∨ c=k ∨ fork c j k ∨ fork c k j := by
      intro c i
      by_cases a1 : c=j
      · exact .inl a1
      by_cases a2 : c=k
      · exact .inr (.inl a2)
      exact False.elim (g1 ⟨_,i,a1,a2⟩)
    obtain ⟨t,_,p1,q1,o,x⟩ := locateTwo nd cn bal w u d z.1 z.2.1 ne p q v
    have c : Covers (disk D) a := fun _ i => nineSub w i
    obtain ⟨_,_,_,_,t1⟩ := x.twin (detectorLaws _) w
    have k1 := looseSecond nd cn bal w u d o x.xp x.yp x.mp (x.jp.symm ▸ (slot p).2)
    have k2 := looseSecond nd cn bal w u d o x.xq x.yq x.mq (x.kq.symm ▸ (slot q).2)
    exact restoreEq (detectorLaws _) c o m n
      (acrossEq z.1 z.2.1 z.2.2 t1 k1 k2 (raw (detectorLaws _) c _ _) m l n r)
  obtain ⟨t,i,l1,r1⟩ := jointUnless (slot p) (slot q) z
  rw [g _ m l,h _ n r,← g _ i l1,h _ i r1]

theorem findFree (nd : D.Nodup) (cn : Connected (disk D)) (bal : Balanced D)
    (w : WindowAt D a) (u : Reach (disk D) s) (d : sparse a s b)
    (z : AvoidPairs D a s b) (h : e ∈ Window.turns 16) :
    ∃ t ∈ Window.turns 16, free D a s b t ∧
      Window.central (centered D a s b) e = Window.central (centered D a s b) t := by
  by_cases m : free D a s b e
  · exact ⟨e,h,m,rfl⟩
  obtain ⟨i,j,k,p,y⟩ := faceFork h
  obtain ⟨q,r,t,l,x,_⟩ := forkInfo p
  have f (c) (g : entry D a s b c) : c=i ∨ c=j ∨ c=k :=
    y ⟨c,(slot g).1⟩ (fun v => m ⟨c,g,v⟩)
  obtain ⟨c,g,v,o⟩ := z _ _ q r l
  obtain ⟨c',g',v',o'⟩ := z _ _ q t x
  have g1 : entry D a s b k := (show c=k from ((f c g).resolve_left v).resolve_left o) ▸ g
  have g2 : entry D a s b j := (show c'=j from ((f c' g').resolve_left v').resolve_right o') ▸ g'
  rcases ordered h p (fun i => m ⟨_,g2,i⟩) (fun i => m ⟨_,g1,i⟩) with ⟨j1,rfl⟩|⟨j1,rfl⟩
  · exact blockedTurn nd cn bal w u d j1 g2 g1 f h
  exact blockedTurn nd cn bal w u d j1 g1 g2 (fun c i => (f c i).imp_right Or.symm) h

theorem sparseOpen (nd : D.Nodup) (cn : Connected (disk D)) (bal : Balanced D)
    (w : WindowAt D a) (u : Reach (disk D) s) (d : sparse a s b)
    (z : AvoidPairs D a s b) : Ready (detector (disk D)) s a := by
  obtain ⟨t,m,v,_⟩ := findFree nd cn bal w u d z (e:=(8,1,2)) (by decide)
  have h : Window.Four (centered D a s b) (Window.central (centered D a s b) t) := by
    intro e n
    obtain ⟨_,i,j,k⟩ := findFree nd cn bal w u d z n
    exact k.trans (freeEq nd cn bal w u d i m j v)
  have c := Window.one (raw (detectorLaws _) (fun _ i => nineSub w i) _ _) h
  unfold Ready
  unfold sparse at d
  simp only [d]
  cases b <;> exact c
#print axioms sparseOpen
end Torque.Mask
