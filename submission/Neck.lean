import MarkedTurns
namespace Torque
variable {D A C R : List Site} {p q r t : Hop}

structure Narrow (D A C R : List Site) (q r t p : Hop) : Prop where
  parts : D.Perm (src q :: dst q :: (A ++ C ++ R))
  left : A.length < (D.filter color).length
  right : C.length < (D.filter color).length
  closedA : Side (disk D) q A
  closedC : Side (disk D) q C
  covers : Visible (disk D) q A C
  face : Box q r t p
  touches : src t ∈ A
  across : dst t ∈ D

theorem Narrow.notComplete (n : Narrow D A C R q r t p) (nd : D.Nodup)
    (bal : Balanced D) (conn : Connected (disk D)) : ¬Complete nd := by
  have h := neckGate n.closedA n.closedC n.covers true
  have k := neckGate n.closedA n.closedC n.covers false
  obtain ⟨s,u,i,x,z⟩ := arrange nd bal conn n.parts n.left n.right
  have flipped : D.Perm (src q :: dst q :: (C ++ A ++ R)) :=
    n.parts.trans (((List.perm_append_comm.append_right R).cons _).cons _)
  obtain ⟨v,w,j,y,o⟩ := arrange nd bal conn flipped n.right n.left
  have a := n.touches
  have b : src t ∈ D := n.parts.mem_iff.mpr (by simp [a])
  have g := (n.closedA.closed t b n.across n.face.opposite).mp a
  have good : Mark A C true s := ⟨x,z⟩
  have other : Mark A C false v := ⟨o,y⟩
  have bad : ¬ Mark A C true v := by
    intro m
    have c := m.1 _ a
    rw [o _ a] at c;contradiction
  apply obstruction nd h.laws k.laws u w
    (n.face.turn i b n.across true (x _ a) (x _ g))
    (n.face.turn j b n.across false (o _ a) (o _ g))
  · rw [incurred h i n.face true good];decide
  · exact avoided h j n.face false bad
  · rw [incurred k j n.face false other];decide

theorem Narrow.witnessAt (n : Narrow D A C R q r t p) (nd : D.Nodup)
    (bal : Balanced D) (conn : Connected (disk D)) (nt : NontrivialBase (disk D)) :
    ∃ L R, Cylinder (disk D) L ∧ Cylinder (disk D) R ∧
      L.length = heightTest D ∧ R.length = heightTest D ∧ twist L = twist R ∧
      ¬Linked (disk D) L R :=
  witness nd bal conn nt (n.notComplete nd bal conn)

#print axioms Narrow.witnessAt
end Torque
