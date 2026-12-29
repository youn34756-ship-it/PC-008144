import MaskBox
namespace Torque.Mask
open PairMoves
variable {a : Site} {s : Bits} {p q r t : Hop} {i : Bool} {D : List Site}
    {G : Type} [AddGroup G] {f : Bits → Hop → G} {B : Board}

theorem turn (law : TokenLaws B f) (c : Covers B a) (j : Ready f s a)
    (h : Box q r t p) (e : Route (disk (nine a)) s s (around i q r t p)) :
    path f s (around i q r t p) = signed q t i (value f s a) := by
  cases i
  · obtain ⟨m,n,o,u,d,k,l⟩ := tokenCase f h e
    rcases orientation h m n o u with ⟨b,w⟩|⟨b,w⟩
    · simpa [around,signed,b] using l.trans (cwValue law c j d m o u n k w)
    simpa [around,signed,b] using l.trans (ccwValue j d m o u n k w)
  obtain ⟨m,n,o,u,d,k,l⟩ := holeCase f h e
  rcases orientation h m n o u with ⟨b,w⟩|⟨b,w⟩
  · simpa [around,signed,b] using l.trans (ccwValue j d n u o m k w.next)
  simpa [around,signed,b] using l.trans (cwValue law c j d n u o m k w.next.next.next)

theorem centralCarry (w : WindowAt D a) (d : occupied 3 6 a s)
    (m : live (disk (nine a)) s p) :
    Core.Carries (detector (disk D) s p) (value (detector (disk D)) s a)
      (value (detector (disk D)) (step s p) a) := by
  simpa [path] using carry (centralWindow w d) (Route.single m)
    (show 0 < num (nine a) s from lt_of_lt_of_le (by decide) d.1)

theorem centralTurn (w : WindowAt D a) (d : occupied 3 6 a s) (h : Box q r t p)
    (e : Route (disk (nine a)) s s (around i q r t p)) :
    path (detector (disk D)) s (around i q r t p) =
      signed q t i (value (detector (disk D)) s a) :=
  turn (detectorLaws _) (fun _ m => nineSub w m) (centralWindow w d) h e
#print axioms centralCarry
#print axioms centralTurn
end Torque.Mask
