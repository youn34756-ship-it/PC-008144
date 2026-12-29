import SpineLabel
import StarScope
namespace Torque.Spine
open Prune
variable {D E F : List Site} {o w x y z : Site} {p q r t : Hop}
variable {a b c f g : Site} {P : Site → Prop}
variable {base : Patch.Faces}
open PairMoves

def Single (D : List Site) (a : Site) := Centre D a ∧ ∀ b, Centre D b → b=a
def Several (D : List Site) := ∃ a b, Centre D a ∧ Centre D b ∧ a ≠ b

theorem severalCovered (d : Passed D) (cn : Connected (disk D)) (nt : NontrivialBase (disk D))
    (h : Several D) : Star.Covered D := by
  obtain ⟨a,b,i,j,k⟩ := h
  by_contra n
  have t : ∀ f g, Centre D f → Centre D g → Touch f g → f=a → g=a := by
    intro f g l m v _
    obtain ⟨o,w,_⟩ := sharedWindow d l m v
    exact False.elim (n (.inr (.inr (.inr (.inr ⟨o,cluster d cn nt w⟩)))))
  exact k (centreConnected d cn (P:=fun f => f=a) t i j rfl).symm

theorem severalPhysical (d : Passed D) (cn : Connected (disk D)) (nt : NontrivialBase (disk D))
    (h : Several D) : Star.Physical D := by
  have cov := severalCovered d cn nt h
  obtain ⟨o,_,_,_,v⟩ := nt
  exact (Star.coveredPhysical d.nd ⟨o,v.a.start⟩ cn d.bal d.solid cov).mpr
    ⟨⟨o,_,_,_,v⟩,d.no⟩

theorem remaining (d : Passed D) (cn : Connected (disk D)) (nt : NontrivialBase (disk D))
    (bad : ¬Star.Physical D) : ∃ a, Single D a ∧ ¬Star.Witness D := by
  obtain ⟨a,i⟩ := centreExists d nt
  refine ⟨a,⟨i,?_⟩,fun w => bad ((Star.starPhysical w d.nd cn d.bal d.solid nt).mpr d.no)⟩
  intro b j
  by_contra n
  exact bad (severalPhysical d cn nt ⟨b,a,j,i,n⟩)

theorem singleCover (d : Passed D) (cn : Connected (disk D)) (nt : NontrivialBase (disk D))
    (m : Single D a) (home : Won D base a) : Patch.Exhausts D base :=
  exhausted d cn nt (fun f h => by rw [m.2 f h];exact home)
#print axioms severalPhysical
#print axioms remaining
end Torque.Spine
