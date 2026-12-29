import Leaf
namespace Torque
variable {A : Type} [AddGroup A] {B : Board} {s : Bits} {p q r t : Hop}
    {f : Bits → Hop → A} {g : Bits → A}

/-- The three sides r,t,p run from the source of q to its destination. -/
structure Box (q r t p : Hop) : Prop where
  start : src r = src q
  left : dst r = src t
  right : dst t = src p
  finish : dst p = dst q
  opposite : apart q t
  across : apart r p

theorem Box.cross (b : Box q r t p) : rewired q (rev t) r p := by
  exact ⟨b.start.symm,b.right,b.finish.symm,by rw [revDst,b.left]⟩

theorem Box.equalColor (b : Box q r t p) : color (src q) = color (src p) := by
  have e := colors t
  rw [b.right,← b.left,colors,b.start,Bool.not_not] at e
  exact e.symm

def RimZero (B : Board) (f : Bits → Hop → A) :=
  ∀ {s q r t p}, Reach B s → Box q r t p → live B s q →
    (ready B s [r,t,p] → path f s [r,t,p,rev q] = 0) ∧
    (ready B s [p,t,r] → path f s [p,t,r,rev q] = 0)

theorem Box.toggles (b : Box q r t p) (s : Bits) :
    step (step (step s r) t) p = step s q := by
  have h := endSame b.cross s
  rw [stepReverse] at h
  rw [swapStep _ t p,← h,← stepReverse (step (step s q) t) t,undoStep]

theorem Box.backToggles (b : Box q r t p) (s : Bits) :
    step (step (step s p) t) r = step s q := by
  rw [swapStep _ t r,swapStep _ p r,swapStep _ p t,b.toggles]

theorem diagonalStep (w : TokenLaws B f) (b : Box q r t p)
    (er : ExactStep B f g r) (et : ExactStep B f g t) (ep : ExactStep B f g p)
    (u : Reach B s) (v : live B s q) (a : live B s (rev t)) :
    g s + f s q = g (step s q) := by
  have i : live B s r := by
    rw [live,revSrc,revDst] at a
    simpa [live,b.start,b.left] using
      (show B (src q) ∧ B (src t) ∧ s (src q) = true ∧ s (src t) = false from
        ⟨v.1,a.2.1,v.2.2.1,a.2.2.2⟩)
  have j : live B s p := by
    rw [live,revSrc,b.right] at a
    exact ⟨a.1,b.finish.symm ▸ v.2.1,a.2.2.1,b.finish.symm ▸ v.2.2.2⟩
  have sep : apart q (rev t) := fun x d z => b.opposite x d ((hitRev _ _).mp z)
  have l := twoLive v a sep (by rw [revSrc,b.right,b.equalColor])
  have m := twoLive i j b.across (by rw [b.start,b.equalColor])
  rw [b.start] at m
  have e := w.square l.1 m.1 l.2 m.2 b.cross
  apply add_right_cancel (b := f (step s q) (rev t))
  rw [add_assoc,e,← add_assoc,er _ u i,
      ep _ ((Route.single i).reach.mp u) (b.across.other j),
      et.reverse w _ ((Route.single v).reach.mp u) (sep.other a),endSame b.cross]

#print axioms diagonalStep
end Torque
