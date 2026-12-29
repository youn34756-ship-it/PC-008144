import MaskInsert
namespace Torque.Mask
open PairMoves
variable {D : List Site} {a : Site} {b : Bool} {s t : Bits} {e : Hop} {l : List Hop}
    {G : Type} [AddGroup G] {f : Bits → Hop → G}

theorem supplySheet (law : TokenLaws (disk D) f) (c : Covers (disk D) a)
    (r : Route (PairMoves.beyond D a) s t l)
    (h : PairMoves.beyond D a (src e)) (m : dst e ∈ nine a) (k : t (src e) = !b) :
    ∃ y, Window.SheetAt (label f a (blank a s) b) (label f a (blank a (step t e)) b)
      y (idx a (dst e)) := by
  induction l generalizing s with
  | nil =>
    rw [show s=t from r.ends]
    exact ⟨_,insertSheet law c h m k⟩
  | cons p l ih =>
    obtain ⟨x,z⟩ := cutRoute r
    obtain ⟨y,d⟩ := ih z
    refine ⟨fun u => f (read a (blank a s) b u) p + y u,?_⟩
    intro u v w i j
    rw [← add_assoc,extSlide law c b x w,add_assoc,d _ _ w i j,add_assoc]

def Corner (a x : Site) := idx a x = 0 ∨ idx a x = 2 ∨ idx a x = 6 ∨ idx a x = 8

theorem prepared (law : TokenLaws (disk D) f) (c : Covers (disk D) a)
    (h : Available D a s (!b) (src e)) (m : dst e ∈ nine a) (d : Corner a (dst e)) :
    ∃ g, Window.Certified (label f a (blank a s) b) 2 g := by
  obtain ⟨u,t,l,r,k⟩ := h
  obtain ⟨_,y⟩ := supplySheet law c r u m k
  exact Window.usingCorner (raw law c _ _) (raw law c _ _) y d
#print axioms prepared
end Torque.Mask
