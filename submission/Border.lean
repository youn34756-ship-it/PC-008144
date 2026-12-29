import Rim
namespace Torque
variable {A : Type} [AddGroup A] {B : Board} {s : Bits} {p q r t : Hop}
    {f : Bits → Hop → A} {g : Bits → A}

theorem viaThree (w : TokenLaws B f) (er : ExactStep B f g r)
    (et : ExactStep B f g t) (ep : ExactStep B f g p)
    (u : Reach B s) (v : live B s q)
    (steps : ready B s [r,t,p]) (endAt : step (step (step s r) t) p = step s q)
    (closed : path f s [r,t,p,rev q] = 0) :
    g s + f s q = g (step s q) := by
  simp only [path,add_zero,endAt,w.undo v,← add_assoc] at closed
  obtain ⟨e,j,h,_⟩ := steps
  have a := (Route.single e).reach.mp u
  have c := (Route.single j).reach.mp a
  rw [← eq_of_add_neg_eq_zero closed,← add_assoc,← add_assoc,
      er _ u e,et _ a j,ep _ c h,endAt]

theorem fourthSide (w : TokenLaws B f) (flat : RimZero B f) (b : Box q r t p)
    (er : ExactStep B f g r) (et : ExactStep B f g t) (ep : ExactStep B f g p)
    (L : B (src t)) (R : B (dst t)) : ExactStep B f g q := by
  intro s u v
  have qt := b.opposite
  have ra := ends r
  rw [b.start,b.left] at ra
  have ta := ends t
  have xp := ends p
  rw [← b.right,b.finish] at xp
  have xw : src t ≠ dst q := fun e => qt _ (Or.inr rfl) (Or.inl e)
  have xa : dst t ≠ src q := fun e => qt _ (Or.inl rfl) (Or.inr e)
  have a := v.2.2.1
  have d := v.2.2.2
  have e := v.1
  have j := v.2.1
  cases i : s (src t) <;> cases k : s (dst t)
  · have h : ready B s [r,t,p] := by
      simp [ready,live,step,hit,b.left,b.start,← b.right,b.finish,ra,ta,
        xp,xw,(ends q),xa.symm,L,R,i,k,a,d,e,j]
    exact viaThree w er et ep u v h (b.toggles s) ((flat u b v).1 h)
  · exact diagonalStep w b er et ep u v (by simp [live,L,R,i,k])
  · have l : live B s t := ⟨L,R,i,k⟩
    have z := (Route.single l).reach.mp u
    have m := diagonalStep w b er et ep z (qt.symm.other v) (reverseLive l)
    have y := et _ ((Route.single v).reach.mp u) (qt.other l)
    apply add_right_cancel (b:=f (step s q) t)
    rw [add_assoc,w.commute v l qt,← add_assoc,et _ u l,m,y,swapStep]
  · have h : ready B s [p,t,r] := by
      simp [ready,live,step,hit,b.left,b.start,← b.right,b.finish,ra.symm,ta.symm,
        xp.symm,xw.symm,(ends q).symm,xa,L,R,i,k,a,d,e,j]
    exact viaThree w ep et er u v h (b.backToggles s) ((flat u b v).2 h)

#print axioms fourthSide
end Torque
