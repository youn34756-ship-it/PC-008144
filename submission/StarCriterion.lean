import StarMotion
namespace Torque.Star
open PairMoves
variable {B : Board} {S : Shape} {A : Type} [AddGroup A] {f : Bits → Hop → A}
  {n u v i j k : ℕ} {s t w : Bits} {b : Bool} {p e : Hop} {l : List Hop}
  {E : Patch.Frame B n} {c : Fin n}
variable {L : List Site} {H : ℕ} {P : ℕ → Prop} {E' : Patch.Frame B S.n}
variable {D : List Site} {x y z w : Site}

variable {Z : Patch.Frame (disk D) S.n}

def Home (S : Shape) (E : Patch.Frame B S.n) : Patch.Faces :=
  fun x y z w => Face S E x y z w ∨ Face S E x w z y

structure LayoutData (D : List Site) (S : Shape) (Z : Patch.Frame (disk D) S.n)
    (L : List Site) where
  perm : D.Perm (sites Z ++ L)
  induced : Induced S Z
  off : Buffer S Z
  rich : Outer.rich (disk (sites Z))
  tag : Site → Site
  labels : Outer.Labels (disk D) (disk (sites Z)) tag
  bound : Outer.Bounded D (disk (sites Z)) tag
  cover : Patch.Exhausts D (Home S Z)

theorem complete (c : LayoutData D S Z L) (nd : D.Nodup) (cn : Connected (disk D))
    (bal : Balanced D) (solid : Solid D) (nt : NontrivialBase (disk D))
    (e : Patch.Embeds Z S.edges) (p : Proper S)
    (layers : ∀ k, 0<k → k≤S.n/2 → Layer S Z L (D.filter color).length k (detector (disk D))) :
    Complete nd ↔ ¬Obstructed D := by
  refine ⟨fun v o => o.fails nd bal cn v,?_⟩
  intro no
  have d : Prune.Passed D := ⟨nd,solid,bal,no⟩
  obtain ⟨v,j,_⟩ := c.rich (0,0) (0,0)
  have b := d.buildAll cn ⟨v,sub Z v j⟩
  have ready : Prepared S Z (detector (disk D)) := usable nd bal c.perm layers
  let g := value S Z (detector (disk D))
  have m : Outer.OnMixed (disk D) (disk (sites Z)) g :=
    fun u v i j => cross ready c.induced c.off (detectorLaws _) u v i j
  have a := Outer.extendMotion nd bal (sub Z) c.rich c.labels c.bound m
  have r := center_of_transport a
  apply b.cyclic nd bal cn nt _ r
  refine Patch.everyRim nd bal r ?_ c.cover
  intro x y z w o s u h
  have common (i : Mixed (disk (sites Z)) s) :
      g s = Outer.extend (disk (sites Z)) c.tag g color := by
    have l := sameSection a u
    rw [Outer.extend,ite_eq_left i] at l
    exact l
  rcases o with o|o
  · have i := o.mixed h
    rw [turn (ready u i) o h,show value S Z (detector (disk D)) s = _ from common i]
    exact ⟨1,by simp⟩
  obtain ⟨a₁,a₂,a₃⟩ := h
  have i := o.mixed (s:=s) ⟨by rw [← a₃,← a₂];exact a₁,a₃.symm,a₂.symm⟩
  rw [reverseTurn (detectorLaws _) e p (ready u i) o ⟨a₁,a₂,a₃⟩,
    show value S Z (detector (disk D)) s = _ from common i]
  exact ⟨-1,by simp⟩

def Physical (D : List Site) :=
    (∀ L R, Cylinder (disk D) L → Cylinder (disk D) R → twist L = twist R →
      Linked (disk D) L R) ∧ (∀ z : Int, ∃ L, Cylinder (disk D) L ∧ twist L = z)
#print axioms complete
end Torque.Star
