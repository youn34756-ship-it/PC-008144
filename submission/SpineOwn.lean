import SpineExpand
namespace Torque.Spine
open Prune
variable {D E F : List Site} {o w x y z : Site} {p q r t : Hop}
variable {a b c f g : Site} {P : Site → Prop}
variable {base : Patch.Faces}

def Own (D : List Site) (base : Patch.Faces) (x y z w : Site) :=
  Patch.RimSpan D base x y z w ∧ Patch.RimSpan D base y x w z

theorem flipRing (r : Patch.Ring (disk D) x y z w) : Patch.Ring (disk D) y x w z :=
  ⟨r.two,r.one,r.four,r.three,nearSwap r.ab,nearSwap r.da,nearSwap r.cd,nearSwap r.bc,r.bd,r.ac⟩

theorem ownFlip : Own D base x y z w ↔ Own D base y x w z := and_comm
theorem ownNext (r : Patch.Ring (disk D) x y z w) :
    Own D base x y z w ↔ Own D base y z w x := by
  let b := flipRing r
  constructor
  · rintro ⟨i,j⟩
    exact ⟨.turn r.rot (.turn r.rot.rot (.turn r.rot.rot.rot i)),.turn b.rot.rot.rot j⟩
  rintro ⟨i,j⟩
  exact ⟨.turn r i,.turn b (.turn b.rot (.turn b.rot.rot j))⟩

def Won (D : List Site) (base : Patch.Faces) (x : Site) :=
  Own D base x (x.1+1,x.2) (x.1+1,x.2+1) (x.1,x.2+1)

theorem leftOwn (h : Full D (dualL p)) :
    Won D base (dualL p) ↔ Own D base (src p) (dst p) (portR (rev p)) (portL p) := by
  have r := square h
  have i := ownNext (base:=base) r
  have j := i.trans (ownNext r.rot)
  have k := j.trans (ownNext r.rot.rot)
  obtain ⟨a,b,d⟩ := p
  cases d <;> simp [Won,dualL,src,dst,portL,portR,rev,opp,dx,dy,← sub_eq_add_neg] at i j k ⊢
  · exact i
  · exact j
  exact k

theorem rightOwn (h : Full D (dualR p)) :
    Won D base (dualR p) ↔ Own D base (src p) (dst p) (portL (rev p)) (portR p) := by
  have r := (leftOwn (p:=rev p) (base:=base) h).trans ownFlip
  simpa [dualR,revInvol] using r

theorem leftRing (h : Full D (dualL p)) :
    Patch.Ring (disk D) (src p) (dst p) (portR (rev p)) (portL p) := by
  obtain ⟨a,b,d⟩ := p
  have r := square h
  cases d
  · simpa [dualL,src,dst,portL,portR,rev,opp,dx,dy,← sub_eq_add_neg] using r
  · simpa [dualL,src,dst,portL,portR,rev,opp,dx,dy,← sub_eq_add_neg] using r.rot
  · simpa [dualL,src,dst,portL,portR,rev,opp,dx,dy,← sub_eq_add_neg] using r.rot.rot
  simpa [dualL,src,dst,portL,portR,rev,opp,dx,dy,← sub_eq_add_neg] using r.rot.rot.rot

theorem rightRing (h : Full D (dualR p)) :
    Patch.Ring (disk D) (src p) (dst p) (portL (rev p)) (portR p) := by
  simpa [revInvol] using flipRing (leftRing (p:=rev p) h)

theorem allRims (d : ∀ x, Full D x → Won D base x) : Patch.Exhausts D base := by
  intro q r t p b i j k l
  suffices h : Own D base (src q) (dst q) (dst t) (src t) ∧
      Patch.Ring (disk D) (src q) (dst q) (dst t) (src t) by
    exact ⟨.turn (flipRing h.2).rot (.turn (flipRing h.2).rot.rot
      (.turn (flipRing h.2).rot.rot.rot h.1.2)),((ownNext h.2).mp h.1).1⟩
  rcases PairMoves.otherSide b with ⟨u,v⟩|⟨u,v⟩ <;> rw [u] at k <;> rw [v] at l <;> rw [u,v]
  · have h : Full D (dualL q) := by
      apply fullIff.mpr
      intro y m
      rcases (faceVertices _ _).1.mp m with rfl|rfl|rfl|rfl <;> assumption
    exact ⟨(leftOwn h).mp (d _ h),leftRing h⟩
  have h : Full D (dualR q) := by
    apply fullIff.mpr
    intro y m
    rcases (faceVertices _ _).2.mp m with rfl|rfl|rfl|rfl <;> assumption
  exact ⟨(rightOwn h).mp (d _ h),rightRing h⟩
#print axioms allRims
end Torque.Spine
