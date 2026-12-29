import OuterSquare
namespace Torque.Outer
open PairMoves
variable {B K : Board} {s t : Bits} {p : Hop} {L : Bits → Motion B}
    {I : Type} {tag : Site → I}

def sector (B K : Board) (tag : Site → I) (c : I) (g : Site) : Board :=
  fun x => B x ∧ ((¬K x ∧ tag x=c) ∨ x=g)

structure Visit (B K : Board) (tag : Site → I) (s : Bits) where
  comp : I
  gate : Site
  mem : K gate
  target : Bits
  route : List Hop
  valid : Route (sector B K tag comp gate) s target route
  mixed : Mixed K target

namespace Visit
abbrev region (v : Visit B K tag s) := sector B K tag v.comp v.gate

theorem sub (v : Visit B K tag s) : In v.region B := fun _ i => i.1
theorem atGate (v : Visit B K tag s) (z) (k : K z) (m : v.region z) : z=v.gate :=
  m.2.resolve_left (fun h => h.1 k)

theorem apartFrom (v w : Visit B K tag s) (m : v.comp ≠ w.comp) (n : v.gate ≠ w.gate) :
    Split v.region w.region := by
  intro x i j
  by_cases h : K x
  · exact n ((v.atGate _ h i).symm.trans (w.atGate _ h j))
  have a := (i.2.resolve_right (fun e => h (e.symm ▸ v.mem))).2
  have b := (j.2.resolve_right (fun e => h (e.symm ▸ w.mem))).2
  exact m (a.symm.trans b)

noncomputable def weight (v : Visit B K tag s) := path (detector B) s v.route
noncomputable def prior (v : Visit B K tag s) (L : Bits → Motion B) :=
  v.weight + L v.target + -v.weight

theorem carries (v : Visit B K tag s) (L : Bits → Motion B) :
    Core.Carries v.weight (v.prior L) (L v.target) := by
  simp [Core.Carries,prior,add_assoc]

theorem independent (k : rich K) (g : OnMixed B K L) (r : Reach B s) (h : blank K s)
    (v w : Visit B K tag s) (m : v.comp ≠ w.comp) (n : v.gate ≠ w.gate) :
    v.prior L = w.prior L := by
  obtain ⟨u,p,q,e⟩ := square v.valid w.valid v.sub w.sub (v.apartFrom w m n)
  have t := keepOther k h v.mixed v.mem n v.atGate w.atGate v.valid p w.sub
    ((subroute v.valid v.sub).reach.mp r) g
  have z := keepOther k h w.mixed w.mem n.symm w.atGate v.atGate w.valid q v.sub
    ((subroute w.valid w.sub).reach.mp r) g
  exact Core.square (v.carries L) (w.carries L) e t z
end Visit

def Escape (B K : Board) (tag : Site → I) :=
  ∀ {s}, Reach B s → blank K s → ∀ c, ∃ v : Visit B K tag s,
    ∀ w : Visit B K tag s, w.comp=c → w.gate≠v.gate

theorem compare (k : rich K) (g : OnMixed B K L) (r : Reach B s) (h : blank K s)
    (e : Escape B K tag) (v w : Visit B K tag s) : v.prior L = w.prior L :=
  Core.entries Visit.comp Visit.gate (fun x => x.prior L)
    (fun x => e r h x.comp) (Visit.independent k g r h) v w

open scoped Classical in
noncomputable def extend (K : Board) (tag : Site → I) (L : Bits → Motion B) (s : Bits) :=
  if Mixed K s then L s else
  if h : Nonempty (Visit B K tag s) then (Classical.choice h).prior L else 0

theorem entering (k : rich K) (g : OnMixed B K L) (r : Reach B s) (h : blank K s)
    (e : Escape B K tag) (v : Visit B K tag s) :
    Core.Carries v.weight (extend K tag L s) (L v.target) := by
  have n : ¬Mixed K s := by
    rintro ⟨⟨x,i,j⟩,y,l,m⟩
    rw [h x i y l,m] at j
    contradiction
  rw [extend,ite_eq_right n,dite_eq_left (show Nonempty (Visit B K tag s) from ⟨v⟩),
    compare k g r h e _ v]
  exact v.carries L
#print axioms entering
end Torque.Outer
