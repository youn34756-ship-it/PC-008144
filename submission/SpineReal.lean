import SpineTail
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
variable {T : Fin n → Site}
def realize (T : Fin n → Site) (i : Function.Injective T) (h : ∀ j, c.Present (T j)) :
    Patch.Frame (disk D) n := ⟨fun b => c.atPt (T b),c.inj.comp i,h⟩

theorem port {b : Fin n} (r : ∀ i, Z.pt i=c.atPt (T i)) (p : Port Z b) :
    ∃ x, radius (T b) x=1 ∧ c.Present x ∧ ∀ i, T i ≠ x := by
  obtain ⟨q,⟨e,u⟩,v⟩ := p
  obtain ⟨x,g⟩ := c.onto (src q)
  exact ⟨x,(c.near _ _).mp (nearSwap ⟨q,g.symm,v.trans (r b)⟩),by rw [Present,g];exact e,
    fun i j => u ⟨i,by rw [r,j,g]⟩⟩

theorem contain (s : Single D a) {i j k l : Fin n}
    (a₁ : Z.pt i=c.atPt (0,0)) (a₂ : Z.pt j=c.atPt (1,0))
    (a₃ : Z.pt k=c.atPt (1,1)) (a₄ : Z.pt l=c.atPt (0,1)) : Contains Z := by
  intro x h
  rw [singleHub s,c.four] at h
  rw [Star.mem]
  rcases h with rfl|rfl|rfl|rfl
  · exact ⟨_,a₁⟩
  · exact ⟨_,a₂⟩
  · exact ⟨_,a₃⟩
  exact ⟨_,a₄⟩

theorem home {S : Shape} {Y : Patch.Frame (disk D) S.n} {i j k l : Fin S.n}
    (a₁ : Y.pt i=c.atPt (0,0)) (a₂ : Y.pt j=c.atPt (1,0))
    (a₃ : Y.pt k=c.atPt (1,1)) (a₄ : Y.pt l=c.atPt (0,1))
    (m : (i.val,j.val,k.val,l.val) ∈ S.faces) :
    Won D (Star.Home S Y) a := by
  have u : Face S Y (c.atPt (0,0)) (c.atPt (1,0)) (c.atPt (1,1)) (c.atPt (0,1)) :=
    ⟨i,j,k,l,a₁,a₂,a₃,a₄,.inl m⟩
  exact (c.own _).mpr ⟨.here (.inl u),.here (.inr u.next)⟩

theorem test (s : Single D a) (r : ∀ i, Z.pt i=c.atPt (T i)) (i j u v : Fin n)
    (h : Corners (0,0) (1,0) (1,1) (0,1) (T i))
    (k : Corners (0,0) (1,0) (1,1) (0,1) (T j))
    (g : radius (T i) (T j) = 1 ∧ [i,j,u,v].Nodup ∧ radius (T i) (T u) = 1 ∧
      radius (T u) (T v) = 1 ∧ radius (T v) (T j) = 1)
    (o : ¬Corners (0,0) (1,0) (1,1) (0,1) (T u)) : ArmFace Z i j u v := by
  constructor
  · rw [Line,r,r,c.hub s,c.hub s,c.near];exact ⟨h,k,g.1⟩
  · exact g.2.1
  · rw [r,r,c.near];exact g.2.2.1
  · rw [r,r,c.near];exact g.2.2.2.1
  · rw [r,r,c.near];exact g.2.2.2.2
  rw [r,c.hub s];exact o

def Down := c.Present (0,-1) ∧ c.Present (1,-1)
def East := c.Present (2,0) ∧ c.Present (2,1)
def Up := c.Present (0,2) ∧ c.Present (1,2)
def West := c.Present (-1,0) ∧ c.Present (-1,1)
end Chart
end Torque.Spine
