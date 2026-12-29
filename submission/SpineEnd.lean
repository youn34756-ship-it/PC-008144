import SpineCharge
namespace Torque.Spine
open Prune
variable {D E F : List Site} {o w x y z : Site} {p q r t : Hop}
variable {a b c f g : Site} {P : Site → Prop}
variable {base : Patch.Faces}
open PairMoves
open Torque.Star
variable {n k : ℕ} {Z : Patch.Frame (disk D) n} {L U W : List Site}

namespace Chart
variable (c : Chart D a)
theorem noParallel (d : Passed D) (cn : Connected (disk D)) (nt : NontrivialBase (disk D))
    (s : Single D a) (m : c.Parallel) : False := by
  obtain ⟨e,r,t,p,b,l,j,u,v⟩ := c.quad s
  have i : Hub D (src e) := by rw [l,c.hub s];exact .inl rfl
  have k : Hub D (dst e) := by rw [j,c.hub s];exact .inr (.inl rfl)
  have o : Hub D (src t) := by rw [u,c.hub s];exact .inr (.inr (.inr rfl))
  have w : Hub D (dst t) := by rw [v,c.hub s];exact .inr (.inr (.inl rfl))
  obtain ⟨x,h⟩ := goodEdge d cn i k
  obtain ⟨y,g⟩ := goodEdge d cn o w
  have z : Guard D e x := ⟨i,k,h⟩
  have f : Guard D t y := ⟨o,w,g⟩
  refine conflict d cn nt s z f (captureAll d cn nt s z f ?_ ?_) (c.sums s l j (.inl ⟨u,v⟩)) b o w
  · intro E _ a a₁ _
    rw [singleHub s,c.four] at a₁
    rw [hit,hit,l,j,u,v]
    unfold Corners at a₁
    grind
  intro a b a₁ b₁ h₁ h₂ r
  rw [singleHub s,c.four] at a₁ b₁
  rw [hit,l,j] at h₁
  rw [hit,u,v] at h₂
  have ax : a=c.atPt (0,1) ∨ a=c.atPt (1,1) := by unfold Corners at a₁;grind
  have bx : b=c.atPt (0,0) ∨ b=c.atPt (1,0) := by unfold Corners at b₁;grind
  rcases ax with rfl|rfl <;> rcases bx with rfl|rfl
  · exact c.bareWest s m.2
  · rw [c.near] at r;exfalso;revert r;decide
  · rw [c.near] at r;exfalso;revert r;decide
  exact (c.bareEast s m.1).swap

theorem noElbow (d : Passed D) (cn : Connected (disk D)) (nt : NontrivialBase (disk D))
    (s : Single D a) (m : c.Elbow) : False := by
  obtain ⟨e,r,t,p,b,l,j,u,v⟩ := c.quad s
  have i : Hub D (src e) := by rw [l,c.hub s];exact .inl rfl
  have k : Hub D (dst e) := by rw [j,c.hub s];exact .inr (.inl rfl)
  have o : Hub D (src t) := by rw [u,c.hub s];exact .inr (.inr (.inr rfl))
  have w : Hub D (dst t) := by rw [v,c.hub s];exact .inr (.inr (.inl rfl))
  have a₀ : src p=c.atPt (1,1) := b.right.symm.trans v
  have b₀ : dst p=c.atPt (1,0) := b.finish.trans j
  have a₁ : Hub D (src p) := b.right ▸ w
  have b₁ : Hub D (dst p) := b.finish.symm ▸ k
  obtain ⟨x,h⟩ := goodEdge d cn i k
  obtain ⟨y,g⟩ := goodEdge d cn a₁ b₁
  have z : Guard D e x := ⟨i,k,h⟩
  have f : Guard D p y := ⟨a₁,b₁,g⟩
  obtain ⟨_,_,top,left,miss,gap⟩ := m
  refine conflict d cn nt s z f (captureAll d cn nt s z f ?_ ?_) (c.sums s l j (.inr ⟨a₀,b₀⟩)) b o w
  · intro E q a a₂ v
    rw [singleHub s,c.four] at a₂
    rw [hit,hit,l,j,a₀,b₀]
    rcases a₂ with rfl|rfl|rfl|rfl
    · exact .inl (.inl rfl)
    · exact .inl (.inr rfl)
    · exact .inr (.inl rfl)
    obtain ⟨w,n,t⟩ := v
    obtain ⟨w,rfl⟩ := c.onto w
    rw [c.near] at t
    have r : w=(-1,1) ∨ w=(0,2) ∨ w=(0,0) ∨ w=(1,1) := by
      cases w;simp only [radius,Prod.mk.injEq] at t ⊢;omega
    exfalso
    rcases r with rfl|rfl|rfl|rfl
    · exact miss (q.sub n)
    · exact gap (q.sub n)
    · exact q.off _ n ((c.hub s _).mpr (.inl rfl))
    exact q.off _ n ((c.hub s _).mpr (.inr (.inr (.inl rfl))))
  intro a b a₂ b₂ h₁ h₂ r
  rw [singleHub s,c.four] at a₂ b₂
  rw [hit,l,j] at h₁
  rw [hit,a₀,b₀] at h₂
  have ax : a=c.atPt (0,1) ∨ a=c.atPt (1,1) := by unfold Corners at a₂;grind
  have bx : b=c.atPt (0,0) ∨ b=c.atPt (0,1) := by unfold Corners at b₂;grind
  rcases ax with rfl|rfl <;> rcases bx with rfl|rfl
  · exact c.bareWest s left
  · exact False.elim (nearNe r rfl)
  · rw [c.near] at r;exfalso;revert r;decide
  exact (c.bareUp s top).swap
end Chart

theorem sufficesAll (d : Passed D) (cn : Connected (disk D)) (nt : NontrivialBase (disk D)) :
    Physical D := by
  by_contra n
  obtain ⟨a,s,c,m⟩ := finalCases d cn nt n
  exact m.elim (c.noParallel d cn nt s) (c.noElbow d cn nt s)
#print axioms sufficesAll
end Torque.Spine
