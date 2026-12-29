import SpineBag
namespace Torque.Spine
open Prune
variable {D E F : List Site} {o w x y z : Site} {p q r t : Hop}
variable {a b c f g : Site} {P : Site → Prop}
variable {base : Patch.Faces}
open PairMoves
open Torque.Star
variable {n k : ℕ} {Z : Patch.Frame (disk D) n} {L U W : List Site}

theorem oppositeCol (v : adjacentTo x y) : color y = !color x := by
  obtain ⟨q,rfl,rfl⟩ := v
  exact colors q

theorem atLeastThree (d : Passed D) (nt : NontrivialBase (disk D)) :
    3 ≤ (D.filter color).length := by
  obtain ⟨o,p,q,r,h⟩ := nt
  have n : [dst p,dst q,dst r].Nodup := by simp [h.ab,h.bc,h.ca.symm]
  have e : [dst p,dst q,dst r] ⊆ D := by
    simp [List.cons_subset,show dst p ∈ D from h.a.tip,show dst q ∈ D from h.b.tip,
      show dst r ∈ D from h.c.tip]
  obtain ⟨U,i⟩ := pullList n e
  have z := (i.filter color).length_eq
  have b := (i.filter (fun v => !color v)).length_eq
  rw [← d.bal] at b
  cases g : color o <;> simp [h.a.col,h.b.col,h.c.col,g] at z b <;> omega

theorem colorsExist (d : Passed D) (nt : NontrivialBase (disk D)) (s : Single D a) (b : Bool) :
    ∃ x ∈ D, ¬Hub D x ∧ color x=b := by
  let y := (a.1+1,a.2)
  let z := (a.1+1,a.2+1)
  let w := (a.1,a.2+1)
  have u := square s.1.1
  have n : [a,y,z,w].Nodup := by cases a;simp [y,z,w]
  have r : [a,y,z,w] ⊆ D := by
    simp [List.cons_subset,s.1.1.1,show y ∈ D from u.two,show z ∈ D from u.three,show w ∈ D from u.four]
  obtain ⟨L,e⟩ := pullList n r
  have off (x) (i : x ∈ L) : ¬Hub D x := by
    rw [singleHub s]
    intro t
    apply (List.nodup_append.mp (d.nd.perm e)).2.2 x _ x i rfl
    rcases t with rfl|rfl|rfl|rfl <;> simp [y,z,w]
  have h := atLeastThree d nt
  have g : color y = !color a := oppositeCol u.ab
  have j : color z = !color y := oppositeCol u.bc
  have k : color w = !color a := oppositeCol (nearSwap u.da)
  have f := (e.filter color).length_eq
  have t := (e.filter (fun v => !color v)).length_eq
  rw [← d.bal] at t
  have m : 0 < (L.filter (if b then color else fun x => !color x)).length := by
    cases b <;> cases v : color a <;>
      simp [j,g,k,v] at f t <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega
  obtain ⟨x,i⟩ := List.exists_mem_of_length_pos m
  obtain ⟨l,c⟩ := List.mem_filter.mp i
  exact ⟨x,e.mem_iff.mpr (List.mem_append_right _ l),off _ l,by cases b <;> simpa using c⟩

theorem oppositeHub (s : Single D a) (i : Hub D x) (j : Hub D y) (v : color x ≠ color y) :
    adjacentTo x y := by
  have h := square s.1.1
  have e := oppositeCol h.ab
  have f := oppositeCol h.bc
  have g := oppositeCol h.cd
  rcases (singleHub s).mp i with rfl|rfl|rfl|rfl <;>
    rcases (singleHub s).mp j with rfl|rfl|rfl|rfl <;>
    first | exact h.ab | exact h.bc | exact h.cd | exact h.da |
      exact nearSwap h.ab | exact nearSwap h.bc | exact nearSwap h.cd | exact nearSwap h.da |
      simp [g,f,e] at v
#print axioms colorsExist
end Torque.Spine
