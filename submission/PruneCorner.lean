import Prune
namespace Torque.Prune
variable {B : Board} {x y z c v : Site}

structure Corner (B : Board) (x y z c : Site) : Prop where
  i : B x
  j : B y
  k : B z
  l : B c
  xy : adjacentTo x y
  xz : adjacentTo x z
  yc : adjacentTo y c
  zc : adjacentTo z c
  yz : y ≠ z
  xc : x ≠ c
  pair : ∀ u, B u → adjacentTo x u → u=y ∨ u=z
  outside : ∃ a, adjacentTo x a ∧ ¬B a

def Tip (B : Board) (x y c : Site) :=
  ∀ u, B u → adjacentTo y u → u=x ∨ u=c

theorem Corner.swap (a : Corner B x y z c) : Corner B x z y c :=
  ⟨a.i,a.k,a.j,a.l,a.xz,a.xy,a.zc,a.yc,a.yz.symm,a.xc,
    fun u m n => (a.pair u m n).symm,a.outside⟩

theorem Corner.skip (a : Corner B x y z c) (h : Firm B)
    (k : v ≠ c) : Connected (cut (cut B x) v) := by
  rw [cut_comm]
  apply drop (h.single _)
  intro P f u w i j p q
  by_cases d : u=w
  · rw [d]
  have g : cut (cut B v) x c := ⟨⟨a.l,k.symm⟩,a.xc.symm⟩
  have link {t} (m : cut B v t) (r : adjacentTo x t) : P t ↔ P c := by
    apply f ⟨m,(nearNe r).symm⟩ g
    rcases a.pair _ m.1 r with rfl|rfl
    · exact a.yc
    exact a.zc
  exact (link i p).trans (link j q).symm

theorem Corner.first (a : Corner B x y z c) (h : Firm B)
    (m : Connected (cut (cut B x) c)) : Firm (cut B x) := by
  obtain ⟨_,i,j⟩ := a.outside
  refine ⟨h.single x,?_,outerDrop h.outer i j⟩
  intro u
  by_cases e : u=c
  · rwa [e]
  exact a.skip h e

theorem Corner.double (a : Corner B x y z c) (h : Firm B)
    (tip : Tip B x y c) : Firm (cut (cut B x) y) := by
  obtain ⟨_,i,j⟩ := a.outside
  refine ⟨a.skip h (nearNe a.yc),?_,outerDrop (outerDrop h.outer i j) (nearSwap a.xy)
    (fun t => t.2 rfl)⟩
  intro u
  rw [cut_comm (cut B x) y u]
  by_cases e : u=c
  · subst u
    rw [cut_comm B x c,cut_comm (cut B c) x y]
    have d : Connected (cut (cut B c) y) := by
      apply drop (h.single c)
      intro P _ v w l r p q
      rw [(tip _ l.1 p).resolve_right l.2,(tip _ r.1 q).resolve_right r.2]
    apply drop d
    intro P _ v w l r p q
    rw [(a.pair _ l.1.1 p).resolve_left l.2,(a.pair _ r.1.1 q).resolve_left r.2]
  apply drop (a.skip h e)
  intro P _ v w l r p q
  rw [(tip _ l.1.1 p).resolve_left l.1.2,(tip _ r.1.1 q).resolve_left r.1.2]

theorem splitCorner (a : Corner B x y z c) (h : Firm B)
    (bad : ¬Connected (cut (cut B x) c)) :
    ∃ P, ConstantEdges (cut (cut B x) c) P ∧ P y ∧ ¬P z := by
  by_contra no
  apply bad
  rw [cut_comm]
  apply drop (h.single c)
  intro P f v w l r p q
  have g : ConstantEdges (cut (cut B x) c) P := by rwa [cut_comm]
  have iff : P y ↔ P z := by
    constructor
    · intro i; by_contra j; exact no ⟨P,g,i,j⟩
    intro j; by_contra i
    exact no ⟨fun s => ¬P s, fun _ _ m n d => not_congr (g m n d),i,not_not.mpr j⟩
  rcases a.pair _ l.1 p with rfl|rfl <;> rcases a.pair _ r.1 q with rfl|rfl <;>
    first | rfl | exact iff | exact iff.symm
#print axioms Corner.double
end Torque.Prune
