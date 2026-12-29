import SpineCases
namespace Torque.Spine
open Prune
variable {D E F : List Site} {o w x y z : Site} {p q r t : Hop}
variable {a b c f g : Site} {P : Site → Prop}
variable {base : Patch.Faces}
open PairMoves
open Torque.Star
variable {n k : ℕ} {Z : Patch.Frame (disk D) n} {L U W : List Site}

structure Island (D E : List Site) : Prop where
  sub : E ⊆ D
  off : ∀ x ∈ E, ¬Hub D x
  conn : Connected (disk E)
  edge : ∀ x ∈ E, ∀ y ∈ D, adjacentTo x y → y ∉ E → Hub D y

def Shore (E : List Site) (x : Site) := ∃ y ∈ E, adjacentTo x y

theorem island (d : Passed D) (cn : Connected (disk D)) (nt : NontrivialBase (disk D))
    (i : x ∈ D) (n : ¬Hub D x) :
    ∃ E, x ∈ E ∧ Island D E ∧ ∃ p, Hub D (src p) ∧ Hub D (dst p) ∧
      ∀ y, Hub D y → Shore E y → hit p y := by
  obtain ⟨p,y,⟨l,r,h⟩,t⟩ := classified d cn nt i n
  let V := fun v => v ∈ componentOff D p x
  have iff (v) : V v ↔ (v ∈ D ∧ ¬hit p v) ∧ Away D p x v := by
    simp only [V,componentOff,List.mem_filter,remainIff d.nd h.a h.b,inPart_iff]
  have hitHub (z) (k : hit p z) : Hub D z := k.elim (fun e => e ▸ l) (fun e => e ▸ r)
  have m := (iff x).mpr ⟨⟨i,fun e => n (hitHub _ e)⟩,.start⟩
  have step {q : Hop} (u : V (src q)) (v : dst q ∈ D) (w : ¬hit p (dst q)) : V (dst q) := by
    obtain ⟨⟨k,b⟩,a⟩ := (iff _).mp u
    exact (iff _).mpr ⟨⟨v,w⟩,.extend a k v (by rintro z g (rfl|rfl) <;> contradiction)⟩
  have co : Connected (disk (componentOff D p x)) := by
    apply connIff.mpr
    intro P a y j z k
    have link (u) (e : V u) : P x ↔ P u := by
      have f := ((iff _).mp e).2
      clear e
      suffices V u ∧ (P x ↔ P u) from this.2
      induction f with
      | start => exact ⟨m,Iff.rfl⟩
      | @extend q _ _ b c ih =>
        have w := step ih.1 b (fun t => c _ t (.inr rfl))
        exact ⟨w,ih.2.trans (a ih.1 w ⟨q,rfl,rfl⟩)⟩
    exact (link _ j).symm.trans (link _ k)
  have off (z) (j : V z) : ¬Hub D z := by
    intro o
    have a := ((o.core d).2 p y h).resolve_left ((iff _).mp j).1.2
    apply t
    apply co (fun u => u ∈ componentOff D p y) _ z j a x m
    intro q _ v g
    have b := ((iff _).mp v).1
    exact h.step d.nd g b.1 b.2 ⟨q,rfl,rfl⟩
  have close (z) (j : V z) (w) (k : w ∈ D) (u : adjacentTo z w) (a : ¬V w) : hit p w := by
    obtain ⟨q,rfl,rfl⟩ := u
    exact Classical.byContradiction (fun b => a (step j k b))
  refine ⟨_,m,⟨fun z j => ((iff z).mp j).1.1,off,co,
    fun z j w k u a => hitHub w (close z j w k u a)⟩,p,l,r,?_⟩
  rintro w o ⟨z,j,u⟩
  exact close z j w (o.core d).1 (nearSwap u) (fun a => off w a o)

theorem Island.add (k : Island D E) (h : Shore E x) : Connected (disk (x::E)) := by
  obtain ⟨y,j,u⟩ := h
  apply connIff.mpr
  intro P a
  have g := connIff.mp k.conn P
    (fun _ _ i j => a (List.mem_cons_of_mem _ i) (List.mem_cons_of_mem _ j))
  have b (z) (i : z ∈ x::E) : P y ↔ P z := by
    rcases List.mem_cons.mp i with rfl|w
    · exact (a (List.mem_cons_self ..) (List.mem_cons_of_mem _ j) u).symm
    exact g _ j _ w
  exact fun z i w v => (b z i).symm.trans (b w v)
#print axioms island
end Torque.Spine
