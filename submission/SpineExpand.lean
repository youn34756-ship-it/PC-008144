import SpineBasin
namespace Torque.Spine
open Prune
variable {D E F : List Site} {o w x y z : Site} {p q r t : Hop}
variable {a b c f g : Site} {P : Site → Prop}

def RouteTo (D : List Site) (f g : Site) :=
  ∃ L, PairMoves.Zone (disk D) L ∧ (D.filter color).length ≤ L.length ∧
    (∀ v, vertexOf g v → v ∉ L) ∧ (∀ v, vertexOf f v → ¬vertexOf g v → v ∈ L)

def Next (D : List Site) (P : Site → Prop) := ∀ f g, Full D f → Full D g →
  Touch f g → RouteTo D f g → P f → P g

def Secure (D : List Site) (P : Site → Prop) (f : Site) :=
  P f ∧ ∀ g, Full D g → ¬P g → ∀ p x, Half D p x → ¬Meets D p x g →
    ∀ y, vertexOf f y → ¬vertexOf g y → Via D p x g y

theorem secureStep (d : Passed D) (home : ∀ f, Centre D f → P f) (r : Next D P)
    (a : Full D f) (b : Full D g) (h : Touch f g) (u : Secure D P f) :
    Secure D P g := by
  have i : P g := by
    by_contra n
    have t : ¬Centre D g := fun c => n (home _ c)
    unfold Centre at t
    push Not at t
    obtain ⟨p,x,j,k⟩ := t b
    obtain ⟨z,m,v⟩ := hasReserve d j k
    exact n (r f g a b h ⟨_,z,m,v,fun y l q => (inBasin d j).mpr (u.2 g b n p x j k y l q)⟩ u.1)
  refine ⟨i,?_⟩
  intro c e n p x j k y l q
  obtain ⟨w,rfl,rfl⟩ := h
  have v : dualR w ≠ c := by rintro rfl;contradiction
  obtain ⟨z,m,o,t⟩ := share w c (by rintro rfl;exact n u.1) v
  exact spreadFace b v o (u.2 c e n p x j k z m t) l q

theorem expand (d : Passed D) (cn : Connected (disk D)) (nt : NontrivialBase (disk D))
    (home : ∀ f, Centre D f → P f) (r : Next D P) : ∀ f, Full D f → P f := by
  obtain ⟨a,i⟩ := centreExists d nt
  have start : Secure D P a := by
    refine ⟨home _ i,?_⟩
    intro g _ n p x j _ y l q
    obtain ⟨z,m,o⟩ := i.2 p x j
    exact spreadFace i.1 (by rintro rfl;exact n (home _ i)) m (.seed o) l q
  have k : FaceLinked D (Secure D P) :=
    fun p e t => ⟨secureStep d home r e t ⟨p,rfl,rfl⟩,
      secureStep d home r t e (Touch.flip ⟨p,rfl,rfl⟩)⟩
  exact fun _ h => (connected d cn k i.1 h start).1
#print axioms expand
end Torque.Spine
