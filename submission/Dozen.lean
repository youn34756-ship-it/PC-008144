import Windows
namespace Torque
variable {D : List Site} {a b w v : Site}

def nine (v : Site) : List Site :=
  let x := v.1
  let y := v.2
  [(x-1,y-1),(x,y-1),(x+1,y-1),(x-1,y),(x,y),(x+1,y),(x-1,y+1),(x,y+1),(x+1,y+1)]

theorem nineExact : v ∈ nine w ↔ InWindow w v := by
  obtain ⟨x,y⟩ := v
  obtain ⟨i,j⟩ := w
  simp [nine,InWindow]
  omega

theorem nineND (w : Site) : (nine w).Nodup := by
  obtain ⟨i,j⟩ := w
  simp [nine]
  omega

theorem nineSub (h : WindowAt D w) : nine w ⊆ D :=
  fun _ i => h.includes (nineExact.mp i)

theorem Clear.distinct (z : Clear D) (bal : Balanced D) :
    ∃ a b, WindowAt D a ∧ WindowAt D b ∧ a ≠ b := by
  obtain ⟨o,p,q,r,t⟩ := z.nt
  obtain ⟨a,i,_⟩ := z.siteWindow t.a.start
  by_contra n
  have perm : D.Perm (nine a) := by
    apply (List.perm_ext_iff_of_nodup z.nd (nineND _)).mpr
    intro v
    refine ⟨?_,fun l => nineSub i l⟩
    intro m
    obtain ⟨b,j,k⟩ := z.siteWindow m
    have same : a=b := by by_contra e; exact n ⟨a,b,i,j,e⟩
    rw [same]
    exact nineExact.mpr k
  have h := halfSize bal
  rw [perm.length_eq,show (nine a).length = 9 from rfl] at h
  omega

theorem twelveFrom (a1 : WindowAt D a) (b1 : WindowAt D b) (k : a.1 < b.1 ∨ a.2 < b.2) :
    12 ≤ D.length := by
  have more : ∃ L : List Site, L.length=3 ∧ L.Nodup ∧ ∀ v ∈ L, InWindow b v ∧ ¬InWindow a v := by
    obtain ⟨x,y⟩ := b
    rcases k with k|k
    · refine ⟨[(x+1,y-1),(x+1,y),(x+1,y+1)],rfl,by simp; omega,?_⟩
      intro v i
      simp at i
      rcases i with rfl|rfl|rfl <;> simp only [InWindow] at * <;> omega
    refine ⟨[(x-1,y+1),(x,y+1),(x+1,y+1)],rfl,by simp; omega,?_⟩
    intro v i
    simp at i
    rcases i with rfl|rfl|rfl <;> simp only [InWindow] at * <;> omega
  obtain ⟨L,l,m,i⟩ := more
  have nd : (nine a ++ L).Nodup := by
    refine List.nodup_append.mpr ⟨nineND _,m,?_⟩
    intro x j y u e
    subst x
    exact (i _ u).2 (nineExact.mp j)
  have sub : nine a ++ L ⊆ D := by
    intro v t
    exact (List.mem_append.mp t).elim (fun u => nineSub a1 u) (fun u => b1.includes (i _ u).1)
  have h := List.Nodup.length_le_of_subset nd sub
  rwa [List.length_append,l,show (nine a).length = 9 from rfl] at h

theorem Clear.dozen (z : Clear D) (bal : Balanced D) : 12 ≤ D.length := by
  obtain ⟨a,b,m,n,k⟩ := z.distinct bal
  by_cases r : a.1 < b.1 ∨ a.2 < b.2
  · exact twelveFrom m n r
  exact twelveFrom n m (by rw [Ne,Prod.ext_iff] at k;omega)
#print axioms Clear.dozen
end Torque
