import MaskReserve
namespace Torque.Mask
open PairMoves
variable {D : List Site} {a b : Site} {s : Bits}
    {L : Bits → Site → Motion (disk D)}
theorem LocalLaw.move (u : LocalLaw D a L) (v : LocalLaw D b L) (a1 : WindowAt D a) (b1 : WindowAt D b)
    {w : Bits} (h : Reach (disk D) s) (r : Safe (disk D) (active a b) s w) :
    Reach (disk D) w ∧ ∃ g, Core.Carries g (L s a) (L w a) ∧ Core.Carries g (L s b) (L w b) :=
  r.both (fun v => L v a) (fun v => L v b) (fun _ _ h e i j =>
    ⟨_,u.cross a1 h e i.1 j.1,v.cross b1 h e i.2 j.2⟩) h

theorem LocalLaw.near (u : LocalLaw D a L) (z : LocalLaw D b L) (a1 : WindowAt D a) (b1 : WindowAt D b)
    (h : Reach (disk D) s) (k : active a b s) (f : Overlap D a b) : L s a = L s b := by
  by_cases t : a = b
  · rw [t]
  obtain ⟨w,l,r,_,i,j,_,q,y,x,p,d,box,rfl⟩ := meeting a1 b1 t f k
  have inc : ∀ v, unionBoard a b v → disk D v :=
    fun _ m => m.elim a1.includes b1.includes
  obtain ⟨v,g,α,β⟩ := u.move z a1 b1 h (r.extend inc)
  have eq := (u.turn v box i).symm.trans (z.turn v box j)
  have same : L w a = L w b := by
    unfold signed at eq
    split at eq <;> simpa using eq
  rw [same] at α
  exact Core.pull α β


def MainWindow (D : List Site) (a : Site) := WindowAt D a ∧ HeavyWindow D a

inductive Chain (D : List Site) (b : Site) : Site → Prop where
  | start : MainWindow D b → Chain D b b
  | more {v w : Site} : Chain D b v → MainWindow D w → Overlap D v w → Chain D b w

theorem Chain.last (h : Chain D b a) : MainWindow D a := by
  cases h with
  | start m => exact m
  | more _ m _ => exact m

theorem MainWindow.law (i : MainWindow D a) (nd : D.Nodup) (cn : Connected (disk D))
    (bal : Balanced D) : LocalLaw D a (value (detector (disk D))) :=
  heavyLaw nd cn bal i.1 i.2

theorem Chain.agree (path : Chain D b a) (nd : D.Nodup) (cn : Connected (disk D))
    (bal : Balanced D) (hs : Reach (disk D) s) (k : active a b s) :
    value (detector (disk D)) s a = value (detector (disk D)) s b := by
  have B : MainWindow D b := by
    clear k
    induction path with
    | start h => exact h
    | more _ _ _ h => exact h
  induction path generalizing s with
  | start _ => rfl
  | @more v w h j f prev =>
    have i := h.last
    by_cases eq : w=b
    · rw [eq]
    obtain ⟨x,d,p,q⟩ := f
    have flip : Overlap D w v := ⟨x,d,q,p⟩
    obtain ⟨y,r,yv⟩ := thirdHeavy nd bal hs j.1 j.2 B.1 eq flip k
    have law := j.law nd cn bal
    obtain ⟨o,g,l,n⟩ := law.move (B.law nd cn bal) j.1 B.1 hs r
    have e := r.endActive
    have cmp := (law.near (i.law nd cn bal) j.1 i.1 o ⟨e.1,yv⟩ flip).trans (prev o ⟨yv,e.2⟩)
    rw [cmp] at l
    exact Core.pull l n
#print axioms Chain.agree
end Torque.Mask
