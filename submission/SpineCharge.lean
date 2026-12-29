import SpineSilent
namespace Torque.Spine
open Prune
variable {D E F : List Site} {o w x y z : Site} {p q r t : Hop}
variable {a b c f g : Site} {P : Site → Prop}
variable {base : Patch.Faces}
open PairMoves
open Torque.Star
variable {n k : ℕ} {Z : Patch.Frame (disk D) n} {L U W : List Site}

variable {e f u v : Hop}
def Charge (D : List Site) (e f : Hop) :=
  ∃ w : Site → ℤ, ∀ p, Hub D (src p) → Hub D (dst p) →
    direction e p + direction f p = w (dst p) - w (src p)

theorem bothBags (d : Passed D) (s : Single D a) (g : Guard D e x) (h : Guard D f y)
    (m : CoverBags D (bag D e x) (bag D f y)) (ch : Charge D e f) :
    Paired D (bag D e x) (bag D f y) e f := by
  intro p q u v a b i j t k
  by_cases n : Central D p q
  · right
    refine ⟨(splitSize d s n t m g.2.2 h.2.2).1,?_⟩
    obtain ⟨w,r⟩ := ch
    obtain ⟨l,o,z,b⟩ := n
    have r₁ := r p l o
    have r₂ := r q z b
    have r₃ := r u (k.1 ▸ l) (k.2.2.2 ▸ b)
    have r₄ := r v (k.2.1 ▸ z) (k.2.2.1 ▸ o)
    rw [← k.1,← k.2.2.2] at r₃
    rw [← k.2.1,← k.2.2.1] at r₄
    unfold curl;omega
  exact .inl ⟨hush d g a b i j t k n,hush d h a b i j t k n⟩

theorem conflict (d : Passed D) (cn : Connected (disk D)) (nt : NontrivialBase (disk D))
    (s : Single D a) (g : Guard D e x) (h : Guard D f y)
    (m : CoverBags D (bag D e x) (bag D f y)) (ch : Charge D e f)
    (b : Box e r t p) (u : Hub D (src t)) (v : Hub D (dst t)) : False := by
  have c : Central D e t := ⟨g.1,g.2.1,u,v⟩
  obtain ⟨i,j,k⟩ := splitSize d s c b.opposite m g.2.2 h.2.2
  have n := eight d cn nt s
  exact d.no (.twin b i (bagSide d g.2.2) (bagSide d h.2.2) (bothBags d s g h m ch)
    j k (by omega))

namespace Chart
variable (c : Chart D a)

theorem quad (s : Single D a) :
    ∃ e r t p, Box e r t p ∧ src e=c.atPt (0,0) ∧ dst e=c.atPt (1,0) ∧
      src t=c.atPt (0,1) ∧ dst t=c.atPt (1,1) := by
  have i := c.ring s
  obtain ⟨e,g,h⟩ := i.ab
  obtain ⟨r,u,v⟩ := nearSwap i.da
  obtain ⟨t,j,k⟩ := nearSwap i.cd
  obtain ⟨p,l,m⟩ := nearSwap i.bc
  refine ⟨e,r,t,p,⟨u.trans g.symm,v.trans j.symm,k.trans l.symm,m.trans h.symm,?_,?_⟩,g,h,j,k⟩
  · intro x;rw [hit,hit,g,h,j,k]
    rintro (rfl|rfl) <;> simp [c.inj.eq_iff]
  intro x;rw [hit,hit,u,v,l,m]
  rintro (rfl|rfl) <;> simp [c.inj.eq_iff]

theorem sums (s : Single D a)
    (l : src e=c.atPt (0,0)) (r : dst e=c.atPt (1,0))
    (u : (src f=c.atPt (0,1) ∧ dst f=c.atPt (1,1)) ∨
      (src f=c.atPt (1,1) ∧ dst f=c.atPt (1,0))) : Charge D e f := by
  let w : Site → ℤ := fun z => if z=dst e ∨ z=dst f then 1 else 0
  refine ⟨w,?_⟩
  intro p i j
  have a := (c.four _).mp ((singleHub s).mp i)
  have b := (c.four _).mp ((singleHub s).mp j)
  have m : adjacentTo (src p) (dst p) := ⟨p,rfl,rfl⟩
  rcases u with ⟨x,y⟩|⟨x,y⟩ <;> rcases a with a|a|a|a <;> rcases b with b|b|b|b <;>
    rw [a,b,c.near] at m <;> first | (revert m;intro m;exfalso;revert m;decide) |
      simp [direction,w,l,r,x,y,a,b,c.inj.eq_iff]
#print axioms sums
end Chart
end Torque.Spine
