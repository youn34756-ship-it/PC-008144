import SpineRoot
namespace Torque.Spine
open Prune
variable {D E F : List Site} {o w x y z : Site} {p q r t : Hop}

theorem hue (a : adjacentTo x y) : color y = !color x := by
  obtain ⟨p,rfl,rfl⟩ := a
  exact colors p

theorem apartDiag (e : Patch.Ring (disk D) x y z w) (a : hit p y) : ¬hit p w := by
  have g : color w = color y := by rw [hue e.cd,hue e.bc,Bool.not_not]
  have f := e.bd
  intro h
  rcases a with rfl|rfl <;> rcases h with h|h <;> subst w <;> simp_all [colors]

def CoreSite (D : List Site) (x : Site) :=
  x ∈ D ∧ ∀ p y, Half D p y → hit p x ∨ x ∈ componentOff D p y

theorem fillRing (d : Passed D) (e : Patch.Ring (disk D) x y z w) (a : Half D p o)
    (u : x ∈ componentOff D p o ∨ y ∈ componentOff D p o ∨
      z ∈ componentOff D p o ∨ w ∈ componentOff D p o) :
    hit p x ∨ x ∈ componentOff D p o := by
  by_cases k : hit p x
  · exact .inl k
  right
  rcases u with i|i|i|i
  · exact i
  · exact a.step d.nd i e.one k (nearSwap e.ab)
  · by_cases b : hit p y
    · exact a.step d.nd (a.step d.nd i e.four (apartDiag e b) e.cd) e.one k e.da
    exact a.step d.nd (a.step d.nd i e.two b (nearSwap e.bc)) e.one k (nearSwap e.ab)
  exact a.step d.nd i e.one k e.da

def CentralFace (D : List Site) (x y z w : Site) :=
  Patch.Ring (disk D) x y z w ∧ CoreSite D x ∧ CoreSite D y ∧ CoreSite D z ∧ CoreSite D w

theorem based (d : Passed D) (e : Patch.Ring (disk D) x y z w)
    (t : ∀ p o, Half D p o → x ∈ componentOff D p o ∨ y ∈ componentOff D p o ∨
      z ∈ componentOff D p o ∨ w ∈ componentOff D p o) : CentralFace D x y z w := by
  refine ⟨e,⟨e.one,fun p o i => fillRing d e i (t p o i)⟩,⟨e.two,?_⟩,⟨e.three,?_⟩,⟨e.four,?_⟩⟩
  · intro p o i;apply fillRing d e.rot i;have := t p o i;tauto
  · intro p o i;apply fillRing d e.rot.rot i;have := t p o i;tauto
  intro p o i;apply fillRing d e.rot.rot.rot i;have := t p o i;tauto

theorem existsCore (d : Passed D) (nt : NontrivialBase (disk D)) :
    ∃ x y z w, CentralFace D x y z w := by
  obtain ⟨p,x,m⟩ := leastHalf d nt
  obtain ⟨r,t,q,h,rfl,i,j⟩ := m.1.side
  have e : Patch.Ring (disk D) (src p) (dst p) (dst t) (src t) :=
    ⟨m.1.a,m.1.b,j,i,⟨p,rfl,rfl⟩,nearSwap ⟨q,h.right.symm,h.finish⟩,nearSwap ⟨t,rfl,rfl⟩,
      nearSwap ⟨r,h.start,h.left⟩,fun l => h.opposite _ (.inl l) (.inr rfl),
      fun l => h.opposite _ (.inr l) (.inl rfl)⟩
  refine ⟨_,_,_,_,based d e ?_⟩
  intro a b y
  obtain v|v|v := touching d m y
  · exact .inl v
  · exact .inr (.inl v)
  exact .inr (.inr (.inr v))
#print axioms existsCore
end Torque.Spine
