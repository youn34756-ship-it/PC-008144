import FrameLaw
namespace Torque.Patch
open Mask
variable {B : Board} {G : Type} [AddGroup G] {f : Bits → Hop → G}
  {E : Frame B 6} {s : Bits} {b : Bool}

def grid : List ℕ := [3,6,24,48,9,18,36]

theorem Embeds.across (e : Embeds E grid) (s : Bits) (b : Bool) (h : TokenLaws B f) :
    Core.Carries (lab E f s b 34 33) (Window.circuit (lab E f s b) 34 48 40 33)
      (Window.circuit (lab E f s b) 33 17 3 5) := by
  let F := lab E f s b
  have undo (u v : ℕ) (x : Step grid u v) : F u v + F v u = 0 := by
    unfold F
    rw [inverse h (e.move s b x),add_neg_cancel]
  have r (u v w z : ℕ) (x : Cycle grid u v w z) (a : G) :
      F u v + (F v w + a) = F u z + (F z w + a) := by
    rw [← add_assoc,e.swap s b h x,add_assoc]
  have eq : Window.circuit F 34 48 40 33 =
      F 34 33 + (Window.circuit F 33 17 3 5 + F 33 34) := by
    calc
      _ = F 34 18 + (F 18 34 + Window.circuit F 34 48 40 33) := by
        rw [← add_assoc,undo 34 18 (by decide),zero_add]
      _ = _ := by
        unfold Window.circuit
        simp only [add_assoc]
        rw [r 18 34 48 20 (by decide),r 20 48 40 12 (by decide),
            r 18 20 12 10 (by decide),r 12 40 33 5 (by decide),
            r 10 12 5 3 (by decide),r 18 10 3 17 (by decide),r 34 18 17 33 (by decide)]
  change Window.circuit F 34 48 40 33 + F 34 33 = F 34 33 + Window.circuit F 33 17 3 5
  rw [eq,add_assoc,add_assoc,undo 33 34 (by decide),add_zero]

theorem Embeds.redirect (e : Embeds E grid) (s : Bits) (b : Bool) (h : TokenLaws B f) :
    ∃ p, live B (get E s b 34) p ∧ step (get E s b 34) p = get E s b 33 ∧
      Core.Carries (f (get E s b 34) p)
        (tour f (get E s b 34) (E.pt 1) (E.pt 4) (E.pt 3) (E.pt 0))
        (tour f (get E s b 33) (E.pt 5) (E.pt 4) (E.pt 1) (E.pt 2)) := by
  obtain ⟨p,m⟩ := e.move s b (show Step grid 34 33 by decide)
  refine ⟨p,m.ok,m.eq,?_⟩
  rw [← m.weight f]
  simp only [tour,toggleAt]
  exact e.across s b h

theorem rebuild (E : Frame B 6) (s : Bits) (b : Bool) (u : ℕ)
    (k : ∀ i, s (E.pt i) = (u.testBit i.val ^^ b)) : get E s b u = s := by
  funext x
  by_cases m : ∃ i, E.pt i=x
  · obtain ⟨i,rfl⟩ := m
    exact (atNode _ _ _ _ _).trans (k i).symm
  exact fixed m

theorem Embeds.physical (e : Embeds E grid) (h : TokenLaws B f)
    (j : special s (E.pt 1) (E.pt 4) (E.pt 3) (E.pt 0))
    (m : s (E.pt 5) = s (E.pt 1)) (n : s (E.pt 2) = s (E.pt 4)) :
    ∃ p, live B s p ∧ special (step s p) (E.pt 5) (E.pt 4) (E.pt 1) (E.pt 2) ∧
      Core.Carries (f s p) (tour f s (E.pt 1) (E.pt 4) (E.pt 3) (E.pt 0))
        (tour f (step s p) (E.pt 5) (E.pt 4) (E.pt 1) (E.pt 2)) := by
  let b := s (E.pt 4)
  obtain ⟨d,l,r⟩ := j
  have a : s (E.pt 1) = !b := by unfold b;cases w : s (E.pt 4) <;> rw [w] at d <;> simpa using d
  have eq : get E s b 34 = s := by
    apply rebuild
    have t : ∀ i : Fin 6, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by decide
    intro i
    rcases t i with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [m,a,n,← r,← l,show s (E.pt 4) = b from rfl] <;> cases b <;> decide
  obtain ⟨p,v,y,z⟩ := e.redirect s b h
  rw [eq] at v y z
  refine ⟨p,v,?_,by rw [y];exact z⟩
  rw [y]
  simp only [special,atNode]
  cases b <;> decide
#print axioms Embeds.physical
end Torque.Patch
