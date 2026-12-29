import SpineOwn
namespace Torque.Spine
open Prune
variable {D E F : List Site} {o w x y z : Site} {p q r t : Hop}
variable {a b c f g : Site} {P : Site → Prop}
variable {base : Patch.Faces}

open Patch
variable {l r : Site}
theorem push (m : Patch.Ring (disk D) x y z w) (n : Patch.Ring (disk D) x y r l)
    (k : PairMoves.Zone (disk D) E) (b : (D.filter color).length ≤ E.length)
    (i : x ∉ E) (j : y ∉ E) (o : z ∉ E) (t : w ∉ E) (u : l ∈ E) (v : r ∈ E)
    (h : RimSpan D base r y x l) : RimSpan D base x y z w := by
  let L := [w,x,l,z,y,r]
  have nd : L.Nodup := by
    have a := nearNe m.ab
    have c := nearNe m.bc
    have d := nearNe m.cd
    have e := nearNe m.da
    have g := nearNe n.cd
    have f := m.ac
    have q := m.bd
    simp [L]
    grind
  have sub : L ⊆ D := by
    simp only [L,List.cons_subset]
    exact ⟨m.four,m.one,n.four,m.three,m.two,n.three,List.nil_subset _⟩
  let Z : Frame (disk D) 6 := ⟨L.get,List.nodup_iff_injective_get.mp nd,
      fun a => sub (L.get_mem a)⟩
  have emb : Embeds Z grid := by
    intro a p
    simp only [grid,List.mem_cons,List.not_mem_nil,or_false] at p
    rcases p with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨0,1,m.da,rfl⟩
    · exact ⟨1,2,nearSwap n.da,rfl⟩
    · exact ⟨3,4,nearSwap m.bc,rfl⟩
    · exact ⟨4,5,n.bc,rfl⟩
    · exact ⟨0,3,nearSwap m.cd,rfl⟩
    · exact ⟨1,4,m.ab,rfl⟩
    exact ⟨2,5,nearSwap n.cd,rfl⟩
  exact RimSpan.across emb m (L:=E) ⟨k,b,i,j,o,t,v,u⟩ h

theorem moveBoth (m : Patch.Ring (disk D) x y z w) (n : Patch.Ring (disk D) x y r l)
    (k : PairMoves.Zone (disk D) E) (b : (D.filter color).length ≤ E.length)
    (i : x ∉ E) (j : y ∉ E) (o : z ∉ E) (t : w ∉ E) (u : l ∈ E) (v : r ∈ E)
    (h : Own D base x y r l) : Own D base x y z w := by
  have a := (ownNext (flipRing n).rot.rot.rot).mpr ((ownFlip).mp h)
  have c := (ownNext n.rot.rot.rot).mpr h
  exact ⟨push m n k b i j o t u v a.1,push (flipRing m) (flipRing n) k b j i t o v u c.1⟩

theorem nextWon : Next D (Won D base) := by
  rintro f g a b ⟨q,rfl,rfl⟩ ⟨L,k,s,d,e⟩ h
  apply (rightOwn b).mpr
  apply moveBoth (rightRing b) (leftRing a) k s (d _ (sidesTouch q).1.2)
    (d _ (sidesTouch q).2.2) (d _ ((faceVertices q _).2.mpr (.inr (.inr (.inr rfl)))))
    (d _ ((faceVertices q _).2.mpr (.inr (.inr (.inl rfl)))))
  · apply e _ ((faceVertices q _).1.mpr (.inr (.inr (.inl rfl))))
    obtain ⟨a,b,c⟩ := q
    cases c <;> simp [vertexOf,dualL,dualR,rev,portL,opp,dx,dy,← sub_eq_add_neg] <;> omega
  · apply e _ ((faceVertices q _).1.mpr (.inr (.inr (.inr rfl))))
    obtain ⟨a,b,c⟩ := q
    cases c <;> simp [vertexOf,dualL,dualR,rev,portR,opp,dx,dy,← sub_eq_add_neg] <;> omega
  exact (leftOwn a).mp h

theorem exhausted (d : Passed D) (cn : Connected (disk D)) (nt : NontrivialBase (disk D))
    (home : ∀ f, Centre D f → Won D base f) : Patch.Exhausts D base :=
  allRims (expand d cn nt home nextWon)
#print axioms exhausted
end Torque.Spine
