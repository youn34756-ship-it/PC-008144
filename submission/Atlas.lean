import Sections
import Transport
namespace Torque
variable {B : Board} {D : List Site} {I : Type}

/-- Geometric patch data. A comparison can use any rearrangement
carrying the two local elements simultaneously. -/
structure Atlas (B : Board) (I : Type) where
  on : Bits → I → Prop
  loop : Bits → I → Motion B
  dist : I → I → Nat
  states : ∀ s, Reach B s → ∃ i, on s i
  near : ∀ s i j, on s i → on s j → dist i j ≤ 1 →
    ∃ g t, Core.Carries g (loop s i) t ∧ Core.Carries g (loop s j) t
  bridge : ∀ s i j, on s i → on s j → 1 < dist i j →
    ∃ r k g, on r i ∧ on r k ∧ on r j ∧ dist i k < dist i j ∧ dist k j < dist i j ∧
      Core.Carries g (loop s i) (loop r i) ∧ Core.Carries g (loop s j) (loop r j)
  transfer : ∀ s, Reach B s → ∀ p, live B s p →
    ∃ i j, on s i ∧ on (step s p) j ∧
      Core.Carries (detector B s p) (loop s i) (loop (step s p) j)
  rim : ∀ {s q r t p}, Reach B s → Box q r t p → live B s q →
    (ready B s [r,t,p] → ∃ i, on s i ∧
      Multiple (loop s i) (path (detector B) s [r,t,p,rev q])) ∧
    (ready B s [p,t,r] → ∃ i, on s i ∧
      Multiple (loop s i) (path (detector B) s [p,t,r,rev q]))

open scoped Classical in
noncomputable def Atlas.pick (a : Atlas B I) (s : Bits) :=
  if h : Reach B s then a.loop s (a.states s h).choose else 0

theorem Atlas.eq (a : Atlas B I) {s i} (u : Reach B s) (v : a.on s i) :
    a.pick s = a.loop s i := by
  rw [Atlas.pick,dite_eq_left u]
  exact Core.agreement a.on a.loop a.dist a.near a.bridge s _ i (a.states s u).choose_spec v

theorem Atlas.carry (a : Atlas B I) : Carries B (detector B) a.pick := by
  intro s u p v
  obtain ⟨i,j,h,k,w⟩ := a.transfer s u p v
  rw [a.eq u h,a.eq ((Route.single v).reach.mp u) k]
  exact w

theorem Atlas.constant (a : Atlas B I) {s i} (u : Reach B s) (v : a.on s i) :
    a.loop s i = a.pick color := (a.eq u v).symm.trans (sameSection a.carry u)

theorem Atlas.powers (a : Atlas B I) :
    RimCyclic B (detector B) (a.pick color) := by
  intro s q r t p u b v
  obtain ⟨h,k⟩ := a.rim u b v
  constructor
  · intro m
    obtain ⟨i,j,e⟩ := h m
    rw [a.constant u j] at e; exact e
  · intro m
    obtain ⟨i,j,e⟩ := k m
    rw [a.constant u j] at e; exact e

theorem Atlas.complete (a : Atlas (disk D) I) (build : Assembly D)
    (nd : D.Nodup) (bal : Balanced D) (conn : Connected (disk D))
    (nt : NontrivialBase (disk D)) : Complete nd :=
  build.cyclic nd bal conn nt _ (center_of_transport a.carry) a.powers

#print axioms Atlas.complete
end Torque
