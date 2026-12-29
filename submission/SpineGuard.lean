import SpineHub
namespace Torque.Spine
open Prune
variable {D E F : List Site} {o w x y z : Site} {p q r t : Hop}
variable {a b c f g : Site} {P : Site → Prop}
variable {base : Patch.Faces}
open PairMoves

def Guard (D : List Site) (p : Hop) (x : Site) :=
  Hub D (src p) ∧ Hub D (dst p) ∧ Half D p x

theorem Guard.large (d : Passed D) (k : Guard D p x) :
    Outer.LargeSide D (Hub D) p := by
  obtain ⟨f,m,_,_,c⟩ := holding d (k.1.core d) (k.2.1.core d) k.2.2
  exact ⟨k.1,k.2.1,x,⟨_,m,c⟩,(k.2.2.member d.nd (k.2.2.base d.nd)).2,k.2.2.big⟩

theorem guardAt (d : Passed D) (cn : Connected (disk D)) (i : Hub D o) :
    ∃ p x, Guard D p x ∧ src p=o := by
  obtain ⟨f,m,u⟩ := i
  have r := square m.1
  have k : ∃ z, Hub D z ∧ adjacentTo o z := by
    rcases u with rfl|rfl|rfl|rfl
    · exact ⟨_,⟨_,m,.inr (.inl rfl)⟩,r.ab⟩
    · exact ⟨_,⟨_,m,.inl rfl⟩,nearSwap r.ab⟩
    · exact ⟨_,⟨_,m,.inl rfl⟩,r.da⟩
    exact ⟨_,⟨_,m,.inr (.inl rfl)⟩,nearSwap r.bc⟩
  obtain ⟨_,j,p,rfl,rfl⟩ := k
  have a : Hub D (src p) := ⟨_,m,u⟩
  obtain ⟨_,h⟩ := goodEdge d cn a j
  exact ⟨_,_,⟨a,j,h⟩,rfl⟩

theorem shadows (d : Passed D) (cn : Connected (disk D)) (nt : NontrivialBase (disk D))
    (h : Full D f) (n : ¬ Centre D f) : ∃ p x, Guard D p x ∧ ¬Meets D p x f := by
  let P := fun _ : Site => True
  let Q := fun a => (Centre D a ∧ P a) ∨ Pocket D P a
  have t : ∀ a b, Centre D a → Centre D b → Touch a b → P a → P b :=
    fun _ _ _ _ _ _ => trivial
  have rel : FaceLinked D Q := fun q a b =>
    ⟨spread d t a b ⟨q,rfl,rfl⟩,spread d t b a (Touch.flip ⟨q,rfl,rfl⟩)⟩
  obtain ⟨a,i⟩ := centreExists d nt
  rcases connected d cn rel i.1 h (.inl ⟨i,trivial⟩) with m|⟨a,b,p,x,u,_,_,e,g,r,s⟩
  · exact False.elim (n m.1)
  obtain ⟨q,rfl,rfl⟩ := e
  have v : Hub D (src q) := ⟨_,u,(bothEnds q).1⟩
  have w : Hub D (dst q) := ⟨_,u,(bothEnds q).2⟩
  rcases exitEdge d g u.1 (u.2 p x g) r with e|e
  · subst q; exact ⟨_,_,⟨v,w,g⟩,s⟩
  subst q
  exact ⟨_,_,⟨by simpa using w,by simpa using v,g⟩,s⟩

theorem toward (d : Passed D) (h : Half D p x) (k : z ∈ componentOff D p x) :
    Joined D (src p) (dst p) z := by
  have a : Joined D (src p) (dst p) x := by
    obtain ⟨q,t,r,b,rfl,i,j⟩ := h.side
    have l : dst t ≠ src p := fun e => b.opposite _ (.inl rfl) (.inr e)
    have m : src t ≠ src p := fun e => b.opposite _ (.inl rfl) (.inl e)
    have e : adjacentTo (dst p) (dst t) := nearSwap ⟨r,b.right.symm,b.finish⟩
    exact (inWing.mp (nextWing (nextWing (startWing h.b (ends p).symm) j l e)
      i m (nearSwap ⟨t,rfl,rfl⟩))).2.2
  apply h.connected d.nd (Joined D (src p) (dst p)) _ x (h.base d.nd) a z k
  intro q i j m
  have u := h.member d.nd i
  have v := h.member d.nd j
  refine .next m u.1 v.1 ?_
  rintro (l|l)
  · exact u.2 (.inl l.symm)
  exact v.2 (.inl l.symm)

theorem screened (d : Passed D) (cn : Connected (disk D)) (nt : NontrivialBase (disk D))
    (i : Hub D (src p)) (j : dst p ∈ D) (n : ¬Hub D (dst p)) :
    ∃ q x, Guard D q x ∧ dst p ∉ componentOff D q x := by
  obtain ⟨q,x,k,u⟩ := guardAt d cn i
  by_cases r : dst p ∈ componentOff D q x
  · have c := (toward d k.2.2 r).symm
    rw [u] at c
    obtain ⟨y,a⟩ := armEntry d.solid (i.core d).1 j u (inWing.mpr
      ⟨k.2.2.b,fun t => ends q (u.trans t.symm),c⟩) (fun t => n (t ▸ k.2.1))
    obtain ⟨f,m,_,e,_⟩ := entryFace (i.core d).1 j a
    obtain ⟨p,x,g,v⟩ := shadows d cn nt m (fun h => n ⟨_,h,e⟩)
    exact ⟨_,_,g,fun l => v ⟨_,e,l⟩⟩
  exact ⟨_,_,k,r⟩
#print axioms screened
end Torque.Spine
