import SpineEight
namespace Torque.Spine
open Prune
variable {D E F : List Site} {o w x y z : Site} {p q r t : Hop}
variable {a b c f g : Site} {P : Site → Prop}
variable {base : Patch.Faces}
open PairMoves
open Torque.Star
variable {n k : ℕ} {Z : Patch.Frame (disk D) n} {L U W : List Site}

variable {e f : Hop} {A C : List Site}

def Central (D : List Site) (p q : Hop) :=
  Hub D (src p) ∧ Hub D (dst p) ∧ Hub D (src q) ∧ Hub D (dst q)

def CoverBags (D A C : List Site) := ∀ x ∈ D, ¬Hub D x → x ∈ A ∨ x ∈ C

theorem covered (d : Passed D) (s : Single D a) (c : Central D p q)
    (v : apart p q) (b : CoverBags D A C) :
    D.Subperm (src p :: dst p :: src q :: dst q :: (A ++ C)) := by
  let V := [a,(a.1+1,a.2),(a.1,a.2+1),(a.1+1,a.2+1)]
  have i (x) : Hub D x ↔ x ∈ V := by simp [V,singleHub s,vertexOf]
  have n : [src p,dst p,src q,dst q].Nodup := by
    have g : src p ≠ src q := fun t => v _ (.inl t) (.inl rfl)
    have h : src p ≠ dst q := fun t => v _ (.inl t) (.inr rfl)
    have j : dst p ≠ src q := fun t => v _ (.inr t) (.inl rfl)
    have k : dst p ≠ dst q := fun t => v _ (.inr t) (.inr rfl)
    simp [g,h,j,k,ends]
  have r : [src p,dst p,src q,dst q] ⊆ V := by
    simp only [List.cons_subset,List.nil_subset,← i]
    exact ⟨c.1,c.2.1,c.2.2.1,c.2.2.2,trivial⟩
  have t := (n.subperm r).perm_of_length_le (by simp [V])
  apply d.nd.subperm
  intro x j
  by_cases h : Hub D x
  · exact List.mem_append_left (A++C) (t.mem_iff.mpr ((i x).mp h))
  exact List.mem_append_right [src p,dst p,src q,dst q] (List.mem_append.mpr (b x j h))

theorem splitSize (d : Passed D) (s : Single D a) (c : Central D p q)
    (v : apart p q) (b : CoverBags D (bag D e x) (bag D f y))
    (g : Half D e x) (h : Half D f y) :
    Middle D (bag D e x) (bag D f y) p q ∧
    (bag D e x).length+2=(D.filter color).length ∧
    (bag D f y).length+2=(D.filter color).length := by
  have a := covered d s c v b
  have j := a.length_le
  have r := (bagSize d g).2
  have t := (bagSize d h).2
  simp only [List.length_cons,List.length_append,halfSize d.bal] at j
  exact ⟨a.perm_of_length_le (by simp only [List.length_cons,List.length_append,halfSize d.bal];omega),
    by omega,by omega⟩

theorem adjacentShore (d : Passed D) (s : Single D a) (i : Island D E)
    (h : Hub D x) (k : Hub D y) (m : Shore E x) (n : Shore E y)
    (v : adjacentTo x y) : ¬Bare D x y := by
  obtain ⟨p,rfl,rfl⟩ := v
  have j := twoShore d s i h k m n
  exact fun b => b _ rfl rfl j.1 j.2

theorem captureAll (d : Passed D) (cn : Connected (disk D)) (nt : NontrivialBase (disk D))
    (s : Single D a) (g : Guard D e x) (h : Guard D f y)
    (inc : ∀ E, Island D E → ∀ z, Hub D z → Shore E z → hit e z ∨ hit f z)
    (cross : ∀ z w, Hub D z → Hub D w → ¬hit e z → ¬hit f w → adjacentTo z w → Bare D z w) :
    CoverBags D (bag D e x) (bag D f y) := by
  intro z i j
  obtain ⟨E,m,u,p,_,_,l⟩ := island d cn nt i j
  by_cases a : ∀ v, Hub D v → Shore E v → hit e v
  · exact .inl (u.capture d g a m)
  push Not at a
  obtain ⟨v,k,b,t⟩ := a
  right
  refine u.capture d h ?_ m
  intro w r n
  by_contra o
  have ne : v≠w := by rintro rfl;exact o ((inc E u _ k b).resolve_left t)
  have q : adjacentTo v w := by
    rcases l _ k b with rfl|rfl <;> rcases l _ r n with rfl|rfl
    · contradiction
    · exact ⟨p,rfl,rfl⟩
    · exact nearSwap ⟨p,rfl,rfl⟩
    contradiction
  exact adjacentShore d s u k r b n q (cross _ _ k r t o q)
#print axioms captureAll
end Torque.Spine
