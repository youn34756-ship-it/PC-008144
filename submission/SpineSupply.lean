import SpinePatch
namespace Torque.Spine
open Prune
variable {D E F : List Site} {o w x y z : Site} {p q r t : Hop}
variable {a b c f g : Site} {P : Site → Prop}
variable {base : Patch.Faces}
open PairMoves
open Torque.Star
variable {n k : ℕ} {Z : Patch.Frame (disk D) n} {L U W : List Site}

theorem need (d : Passed D) (h : Half D p x)
    (u : U.Nodup) (v : U ⊆ D) (e : U.length+k = (D.filter color).length)
    (m : W.Nodup) (l : W ⊆ D) (j : k<W.length)
    (i : ∀ a ∈ W, a ∉ U) (s : ∀ a ∈ W, a ∉ componentOff D p x) :
    ∃ a ∈ U, a ∈ componentOff D p x := by
  by_contra no
  have g : (W ++ (U ++ componentOff D p x)).Nodup := by
    refine List.nodup_append.mpr ⟨m,List.nodup_append.mpr ⟨u,h.nd d.nd,?_⟩,?_⟩
    · rintro a b c t rfl
      exact no ⟨_,b,t⟩
    rintro a b c t rfl
    exact (List.mem_append.mp t).elim (i a b) (s a b)
  have sub : W ++ (U ++ componentOff D p x) ⊆ D := by
    intro a t
    exact (List.mem_append.mp t).elim (@l a) fun z =>
      (List.mem_append.mp z).elim (@v a) fun w => (h.member d.nd w).1
  have b := List.Nodup.length_le_of_subset g sub
  rw [List.length_append,List.length_append,halfSize d.bal] at b
  have r := h.big
  omega

def EntryAt (Z : Patch.Frame (disk D) n) (U : List Site) (i : ℕ) :=
  ∃ x ∈ U, contact Z x i
def Port (Z : Patch.Frame (disk D) n) (i : Fin n) := ∃ p, Slot Z i p

theorem seek (d : Passed D) (h : Half D p x) (b : x ∈ sites Z)
    (i : y ∈ componentOff D p x) (v : y ∈ U) (w : Star.out Z y) :
    ∃ c : Fin n, Port Z c ∧ Z.pt c ∈ componentOff D p x ∧ EntryAt Z U c.val := by
  by_contra no
  let Q := fun z => Star.out Z z ∧ Mask.access (Star.out Z) y z
  have m : Q x := by
    apply h.connected d.nd Q _ y i ⟨w,.id _ _⟩ x (h.base d.nd)
    intro q a r g
    have f := (h.member d.nd r).1
    by_cases t : ∃ c, Z.pt c=dst q
    · obtain ⟨c,l⟩ := t
      have e : Slot Z c q := ⟨g.1,l.symm⟩
      exact False.elim (no ⟨c,⟨q,e⟩,l.symm ▸ r,_,v,c,q,rfl,e,g.2⟩)
    exact ⟨⟨f,t⟩,g.2.trans (Mask.access.edge (p:=q) g.1 ⟨f,t⟩)⟩
  exact m.1.2 ((Star.mem _ _).mp b)

theorem forced (d : Passed D) (h : Half D p x) (b : x ∈ sites Z)
    (ext : Exterior Z L) (u : U.Nodup) (v : U ⊆ L) (e : U.length+k = (D.filter color).length)
    (m : W.Nodup) (l : W ⊆ sites Z) (j : k<W.length) (s : ∀ a ∈ W, a ∉ componentOff D p x) :
    ∃ c : Fin n, Port Z c ∧ Z.pt c ∉ W ∧ EntryAt Z U c.val := by
  have i (a) (t : a ∈ U) : Star.out Z a := by rw [ext.eq];exact v t
  obtain ⟨y,r,t⟩ := need d h u (fun _ z => (i _ z).1) e m (fun _ z => Star.sub Z _ (l z)) j
    (fun _ z w => (i _ w).2 ((Star.mem _ _).mp (l z))) s
  obtain ⟨c,g,k,h⟩ := seek d h b t r (i _ r)
  exact ⟨c,g,fun a => s _ a k,h⟩
#print axioms forced
end Torque.Spine
