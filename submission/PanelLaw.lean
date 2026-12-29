import PairBridge
import BuildGeneral
namespace Torque.PairMoves
variable {D : List Site} {a b c : Site} {s : Bits}

/-- The sign is common to all windows. At a left face the single token goes
clockwise, whereas the vacancy goes counterclockwise. -/
def signed {G : Type} [AddGroup G] (q t : Hop) (i : Bool) (g : G) :=
  if decide (src t = portL q) = i then g else -g

structure WindowLaw (D : List Site) (L : Bits → Site → Motion (disk D)) : Prop where
  carry : ∀ {a s e}, WindowAt D a → Reach (disk D) s → live (disk D) s e →
    Mixed (disk (nine a)) s → Mixed (disk (nine a)) (step s e) →
    Core.Carries (detector (disk D) s e) (L s a) (L (step s e) a)
  turn : ∀ {a s q r t p i}, WindowAt D a → Reach (disk D) s →
    Box q r t p → Route (disk (nine a)) s s (around i q r t p) →
    path (detector (disk D)) s (around i q r t p) = signed q t i (L s a)

variable {L : Bits → Site → Motion (disk D)}
theorem WindowLaw.move (u : WindowLaw D L) (a1 : WindowAt D a) (b1 : WindowAt D b)
    {w : Bits} (h : Reach (disk D) s) (r : Safe (disk D) (active a b) s w) :
    Reach (disk D) w ∧ ∃ g, Core.Carries g (L s a) (L w a) ∧ Core.Carries g (L s b) (L w b) :=
  r.both (fun v => L v a) (fun v => L v b) (fun _ _ h e i j =>
    ⟨_,u.carry a1 h e i.1 j.1,u.carry b1 h e i.2 j.2⟩) h

theorem WindowLaw.near (u : WindowLaw D L) (a1 : WindowAt D a) (b1 : WindowAt D b)
    (h : Reach (disk D) s) (k : active a b s) (f : Overlap D a b) : L s a = L s b := by
  by_cases t : a = b
  · rw [t]
  obtain ⟨w,l,r,_,i,j,_,q,y,x,p,d,box,rfl⟩ := meeting a1 b1 t f k
  have inc : ∀ v, unionBoard a b v → disk D v :=
    fun _ m => m.elim a1.includes b1.includes
  obtain ⟨v,g,α,β⟩ := u.move a1 b1 h (r.extend inc)
  have eq := (u.turn a1 v box i).symm.trans (u.turn b1 v box j)
  have same : L w a = L w b := by
    unfold signed at eq
    split at eq <;> simpa using eq
  rw [same] at α
  exact Core.pull α β

theorem WindowLaw.agree (u : WindowLaw D L) (z : Clear D) (bal : Balanced D)
    (a1 : WindowAt D a) (b1 : WindowAt D b) (hs : Reach (disk D) s) (k : active a b s) :
    L s a = L s b := by
  let P : Site → Prop := fun v => ∀ t, Reach (disk D) t → active v b t → L t v = L t b
  have next (v w : Site) (i : WindowAt D v) (j : WindowAt D w)
      (f : Overlap D v w) (prev : P v) : P w := by
    intro t h m
    by_cases eq : w=b
    · rw [eq]
    obtain ⟨x,d,p,q⟩ := f
    have flip : Overlap D w v := ⟨x,d,q,p⟩
    obtain ⟨y,path,yv⟩ := thirdWindow z bal h j b1 eq flip m
    obtain ⟨r,g,l,n⟩ := u.move j b1 h path
    have e := path.endActive
    have cmp := (u.near j i r ⟨e.1,yv⟩ flip).trans (prev y r ⟨yv,e.2⟩)
    rw [cmp] at l
    exact Core.pull l n
  exact z.windowConnected P next b b1 (fun _ _ _ => rfl) a a1 s hs k
#print axioms WindowLaw.agree
end Torque.PairMoves
