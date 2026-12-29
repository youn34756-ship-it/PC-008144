import SpineSupply
namespace Torque.Spine
open Prune
variable {D E F : List Site} {o w x y z : Site} {p q r t : Hop}
variable {a b c f g : Site} {P : Site → Prop}
variable {base : Patch.Faces}
open PairMoves
open Torque.Star
variable {n k : ℕ} {Z : Patch.Frame (disk D) n} {L U W : List Site}

variable {i j : Fin n}
theorem preserveSide (d : Passed D) (h : Half D p x) (a : src p ∈ sites Z) (b : dst p ∈ sites Z)
    (r : Star.out Z (src q)) (t : Star.out Z (dst q)) :
    src q ∈ componentOff D p x ↔ dst q ∈ componentOff D p x := by
  have off (y) (z : Star.out Z y) : ¬hit p y := by
    rintro (rfl|rfl)
    · exact z.2 ((Star.mem _ _).mp a)
    exact z.2 ((Star.mem _ _).mp b)
  exact ⟨fun v => h.step d.nd v t.1 (off _ t) ⟨q,rfl,rfl⟩,
    fun v => h.step d.nd v r.1 (off _ r) (nearSwap ⟨q,rfl,rfl⟩)⟩

theorem immutable (d : Passed D) (h : Half D p x) (a : src p ∈ sites Z) (b : dst p ∈ sites Z)
    (r : Mask.access (Star.out Z) y z) (i : y ∈ componentOff D p x) :
    z ∈ componentOff D p x := by
  by_contra no
  let s : Bits := fun v => decide (v ∈ componentOff D p x)
  obtain ⟨_,j⟩ := r.1
  obtain ⟨t,l,k,_,_,u,_⟩ := j s (by simp [s,i]) (by simp [s,no])
  cases l with
  | nil =>
    have m : s=t := k.ends
    rw [← m] at u
    simp [s,no] at u
  | cons q l =>
    obtain ⟨⟨m,n,c,e⟩,_⟩ := cutRoute k
    have eq : s (src q) = s (dst q) := by simp [s,preserveSide d h a b m n]
    rw [c,e] at eq;contradiction

theorem distinct (d : Passed D) (h : Half D p x) (a : src p ∈ sites Z) (b : dst p ∈ sites Z)
    (u : ¬hit p (Z.pt i)) (v : Z.pt i ∉ componentOff D p x) (w : Z.pt j ∈ componentOff D p x) :
    Star.Separate Z i.val j.val := by
  rintro z ⟨c,q,m,r,t⟩ ⟨e,s,k,l,n⟩
  have c1 := Fin.ext m
  have c2 := Fin.ext k
  subst c e
  have o : ¬hit p (src s) := by
    rintro (f|f)
    · exact l.1.2 ((Star.mem _ _).mp (f ▸ a))
    exact l.1.2 ((Star.mem _ _).mp (f ▸ b))
  have y := h.step d.nd w l.1.1 o (nearSwap ⟨s,rfl,l.2⟩)
  exact v (h.step d.nd (immutable d h a b (n.flip.trans t) y) (Z.sub _) u ⟨q,rfl,r.2⟩)
#print axioms distinct
end Torque.Spine
