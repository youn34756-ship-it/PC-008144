import PanelComplete
namespace Torque.PairMoves
variable {D : List Site} {a x y : Site} {e : Hop} {s : Bits}
def rem (a y : Site) := (nine a).erase y

theorem inRem : x ∈ rem a y ↔ InWindow a x ∧ x ≠ y := by
  rw [rem,Prune.eraseIff (nineND _),nineExact]

theorem centerStep (h : InWindow a x) (v : Site) (k : v.1 = a.1 ∧ v.2 = x.2 ∨
    v.1 = x.1 ∧ v.2 = a.2) : InWindow a v ∧
    (∀ w, block x v w → w=x ∨ w=v) ∧ (∀ w, block v a w → w=v ∨ w=a) := by
  unfold InWindow at *
  simp only [block,between,Prod.ext_iff]
  constructor
  · omega
  exact ⟨fun w m => by omega,fun w m => by omega⟩

theorem remConn (n : a ≠ y) : Connected (disk (rem a y)) := by
  apply Prune.connIff.mpr
  intro P c
  have line {v w : Site} (i : v ∈ rem a y) (j : w ∈ rem a y)
      (k : ∀ z, block v w z → z=v ∨ z=w) : P v ↔ P w := by
    have r (z) (m : block v w z) : z ∈ rem a y := by rcases k z m with rfl|rfl <;> assumption
    have g : ∀ e, disk (rem a y) (src e) → disk (rem a y) (dst e) → P (src e) → P (dst e) :=
      fun _ u b => (c u b ⟨_,rfl,rfl⟩).mp
    exact ⟨fun h => through g h r,fun h => through g h fun z m => r z (by unfold block between at *;omega)⟩
  have all (v) (i : v ∈ rem a y) : P v ↔ P a := by
    obtain ⟨l,j⟩ := inRem.mp i
    have mid : ∃ t : Site, t ≠ y ∧ ((t.1=a.1 ∧ t.2=v.2) ∨ (t.1=v.1 ∧ t.2=a.2)) := by
      by_cases b : (a.1,v.2) = y
      · exact ⟨(v.1,a.2),by rw [Ne,Prod.ext_iff] at n; simp at *;grind,.inr ⟨rfl,rfl⟩⟩
      exact ⟨_,b,.inl ⟨rfl,rfl⟩⟩
    obtain ⟨w,o,k⟩ := mid
    obtain ⟨ii,f,g⟩ := centerStep l w k
    have j := inRem.mpr ⟨ii,o⟩
    exact (line i j f).trans (line j (inRem.mpr ⟨by unfold InWindow;omega,n⟩) g)
  exact fun v i w j => (all v i).trans (all w j).symm

theorem avoiding (a1 : WindowAt D a) (n : a ≠ y) :
    ∃ q r t p, Box q r t p ∧ [src q,dst q,src t,dst t].Nodup ∧
      [src q,dst q,src t,dst t] ⊆ rem a y := by
  let v : Site := (if a.1 < y.1 then a.1-1 else a.1+1,if a.2 < y.2 then a.2-1 else a.2+1)
  let f : Site := (min a.1 v.1,min a.2 v.2)
  have m : vertexOf f a ∧ vertexOf f v := by
    simp only [vertexOf,f,v,Prod.ext_iff];split_ifs <;> omega
  have h : Overlap D a v := ⟨f,a1.insideFace m.1,m⟩
  obtain ⟨q,r,t,p,b⟩ := commonFace h
  refine ⟨q,r,t,p,b.toBox,b.distinct,?_⟩
  intro x i
  obtain ⟨l,k⟩ := exactRegion.mp (b.inside i)
  refine inRem.mpr ⟨l,?_⟩
  rintro rfl
  rw [Ne,Prod.ext_iff] at n
  simp only [v,InWindow] at k
  split_ifs at k <;> omega
#print axioms avoiding
end Torque.PairMoves
