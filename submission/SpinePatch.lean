import SpineEscape
namespace Torque.Spine
open Prune
variable {D E F : List Site} {o w x y z : Site} {p q r t : Hop}
variable {a b c f g : Site} {P : Site → Prop}
variable {base : Patch.Faces}
open PairMoves

open Torque.Star
variable {S : Shape} {Z : Patch.Frame (disk D) S.n} {L : List Site}

theorem centralPatch (d : Passed D) (cn : Connected (disk D)) (nt : NontrivialBase (disk D))
    (u : Single D a) (perm : D.Perm (sites Z ++ L))
    (induced : Induced S Z) (off : Buffer S Z) (rich : Outer.rich (disk (sites Z)))
    (inside : ∀ x, vertexOf a x → x ∈ sites Z)
    (home : Won D (Star.Home S Z) a)
    (e : Patch.Embeds Z S.edges) (p : Proper S)
    (layers : ∀ k, 0<k → k≤S.n/2 → Layer S Z L (D.filter color).length k (detector (disk D))) :
    Star.Physical D := by
  have inc : Outer.In (Hub D) (disk (sites Z)) := by
    rintro x ⟨f,h,v⟩
    rw [u.2 f h] at v
    exact inside _ v
  apply (physicalTest d.nd).mp
  have nd := d.nd
  have bal := d.bal
  have cover : Patch.Exhausts D (Star.Home S Z) := singleCover d cn nt u home
  have lab : Outer.Labels (disk D) (disk (sites Z)) (tag D) :=
    fun p i j m n => labels d p i j (fun v => m (inc _ v)) (fun v => n (inc _ v))
  obtain ⟨v,j,_⟩ := rich (0,0) (0,0)
  have b := d.buildAll cn ⟨v,Star.sub Z v j⟩
  have ready : Star.Prepared S Z (detector (disk D)) := usable nd bal perm layers
  let g := value S Z (detector (disk D))
  have m : Outer.OnMixed (disk D) (disk (sites Z)) g :=
    fun u v i j => Star.cross ready induced off (detectorLaws _) u v i j
  have a := Outer.transport rich m (escapeHub d cn nt rich (Star.sub Z) inc) lab
  have r := center_of_transport a
  apply b.cyclic nd bal cn nt _ r
  refine Patch.everyRim nd bal r ?_ cover
  intro x y z w o s u h
  have common (i : Mixed (disk (sites Z)) s) :
      g s = Outer.extend (disk (sites Z)) (tag D) g color := by
    have l := sameSection a u
    rw [Outer.extend,ite_eq_left i] at l
    exact l
  rcases o with o|o
  · have i := o.mixed h
    rw [Star.turn (ready u i) o h,show value S Z (detector (disk D)) s = _ from common i]
    exact ⟨1,by simp⟩
  obtain ⟨a₁,a₂,a₃⟩ := h
  have i := o.mixed (s:=s) ⟨by rw [← a₃,← a₂];exact a₁,a₃.symm,a₂.symm⟩
  rw [Star.reverseTurn (detectorLaws _) e p (ready u i) o ⟨a₁,a₂,a₃⟩,
    show value S Z (detector (disk D)) s = _ from common i]
  exact ⟨-1,by simp⟩
#print axioms centralPatch
end Torque.Spine
