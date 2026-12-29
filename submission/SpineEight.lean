import SpineSmall
namespace Torque.Spine
open Prune
variable {D E F : List Site} {o w x y z : Site} {p q r t : Hop}
variable {a b c f g : Site} {P : Site → Prop}
variable {base : Patch.Faces}
open PairMoves
open Torque.Star
variable {n k : ℕ} {Z : Patch.Frame (disk D) n} {L U W : List Site}

theorem tiny (d : Passed D) (k : (D.filter color).length < 4) (h : Half D p o)
    (i : x ∈ bag D p o) (j : y ∈ bag D p o) : x=y := by
  by_contra n
  have t := pairExists i j n
  have u := (bagSize d h).2
  omega

theorem gateOf (d : Passed D) (cn : Connected (disk D)) (nt : NontrivialBase (disk D))
    (s : Single D a) (k : (D.filter color).length < 4) (i : x ∈ D) (n : ¬Hub D x) :
    ∃ y, Hub D y ∧ adjacentTo y x ∧ ∀ p o, Guard D p o → hit p y → x ∈ bag D p o := by
  obtain ⟨E,l,h,p,u,v,w⟩ := island d cn nt i n
  obtain ⟨o,g⟩ := goodEdge d cn u v
  have cap := h.capture d (p:=p) (x:=o) ⟨u,v,g⟩ w
  have eq (y) (m : y ∈ E) : y=x := tiny d k g (cap m) (cap l)
  obtain ⟨y,m,b⟩ := h.contact cn s l
  have near (z) (a : Shore E z) : adjacentTo z x := by
    obtain ⟨r,j,c⟩ := a
    rwa [← eq r j]
  refine ⟨y,m,near y b,?_⟩
  intro q t j r
  apply h.capture d j _ l
  intro z e a
  have yz : y=z := by
    have f : color y=color z := by
      rw [oppositeCol (nearSwap (near y b)),oppositeCol (nearSwap (near z a))]
    have t := w _ m b
    have t' := w _ e a
    rcases t with rfl|rfl <;> rcases t' with rfl|rfl
    · rfl
    · exact False.elim (cannotStep f (q:=p) rfl rfl)
    · exact False.elim (cannotStep f.symm (q:=p) rfl rfl)
    rfl
  rwa [← yz]

theorem eight (d : Passed D) (cn : Connected (disk D)) (nt : NontrivialBase (disk D))
    (s : Single D a) : 4 ≤ (D.filter color).length := by
  by_contra! k
  obtain ⟨x,i,n,l⟩ := colorsExist d nt s true
  obtain ⟨y,j,m,r⟩ := colorsExist d nt s false
  obtain ⟨z,u,b,h⟩ := gateOf d cn nt s k i n
  obtain ⟨w,v,c,g⟩ := gateOf d cn nt s k j m
  have e : color z ≠ color w := by
    rw [oppositeCol (nearSwap b),oppositeCol (nearSwap c),l,r];decide
  obtain ⟨p,rfl,rfl⟩ := oppositeHub s u v e
  obtain ⟨o,f⟩ := goodEdge d cn u v
  have a : Guard D p o := ⟨u,v,f⟩
  have t := tiny d k f (h p o a (.inl rfl)) (g p o a (.inr rfl))
  rw [t,r] at l;contradiction
#print axioms eight
end Torque.Spine
