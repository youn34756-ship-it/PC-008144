import PairPaths
namespace Torque.PairMoves
variable {a b : Site} {D L M : List Site} {s : Bits} {v : Site}

theorem division (a b : Site) : (nine a).Perm (privateSites a b ++ region a b) := by
  have n : (privateSites a b).Nodup := (nineND _).filter _
  have r : (privateSites a b ++ region a b).Nodup := by
    refine List.nodup_append.mpr ⟨n,noCopies _ _,?_⟩
    intro x p y q h
    subst y
    exact (privateExact.mp p).2 (exactRegion.mp q).2
  apply (List.perm_ext_iff_of_nodup (nineND _) r).mpr
  intro z
  rw [nineExact,List.mem_append,privateExact,exactRegion]
  tauto

theorem splitSize (a b : Site) :
    (privateSites a b).length + (region a b).length = 9 := by
  rw [← List.length_append,← (division a b).length_eq]
  rfl

theorem nineConnected (a : Site) : Connected (disk (nine a)) := by
  intro U k x i h y j
  apply through k h
  intro z m
  rw [disk,nineExact] at i j ⊢
  unfold block between at m
  unfold InWindow at *
  omega

theorem entrance (h : a ≠ b) (pos : 0 < (region a b).length) :
    ∃ e, src e ∈ privateSites a b ∧ dst e ∈ region a b := by
  have l := splitSize a b
  have z := possible h
  dsimp at z
  obtain ⟨x,i⟩ := List.exists_mem_of_ne_nil _ (show privateSites a b ≠ [] from
    fun k => by rw [k,List.length_nil] at l;omega)
  obtain ⟨y,j⟩ := List.exists_mem_of_ne_nil _ (show region a b ≠ [] from
    fun k => by rw [k,List.length_nil] at pos;omega)
  by_contra no
  have g := nineConnected a (fun v => v ∈ privateSites a b) (by
    intro e _ d u
    rcases List.mem_append.mp ((division a b).mem_iff.mp d) with r|r
    · exact r
    exact False.elim (no ⟨e,u,r⟩))
    x (nineExact.mpr (privateExact.mp i).1) i y (nineExact.mpr (exactRegion.mp j).1)
  exact (privateExact.mp g).2 (exactRegion.mp j).2

def num (D : List Site) (s : Bits) := (D.filter s).length

theorem prepare (conn : Connected (disk D)) (i : v ∈ D) (u : Bool)
    (token : u = true → 0 < num D s) (hole : u = false → num D s < D.length) :
    ∃ t l, Route (disk D) s t l ∧ t v = u := by
  cases u
  · cases c : s v
    · exact ⟨_,_,Route.nil _ _,c⟩
    have ex : ∃ x ∈ D, s x = false := by
      by_contra n
      have e : D.filter s = D := List.filter_eq_self.mpr (fun y m => by
        cases r : s y
        · exact False.elim (n ⟨_,m,r⟩)
        rfl)
      have f := hole rfl
      simp [num,e] at f
    obtain ⟨x,m,k⟩ := ex
    obtain ⟨t,l,g,_,p,_⟩ := relocate conn i m s c k
    exact ⟨t,l,g,p⟩
  cases c : s v
  · have r := token rfl
    unfold num at r
    obtain ⟨x,g⟩ := List.exists_mem_of_ne_nil _ (show D.filter s ≠ [] from
      fun k => by simp [k] at r)
    obtain ⟨m,k⟩ := List.mem_filter.mp g
    obtain ⟨t,l,w,_,_,p,_⟩ := relocate conn m i s k c
    exact ⟨t,l,w,p⟩
  exact ⟨_,_,Route.nil _ _,c⟩
#print axioms entrance
#print axioms prepare
end Torque.PairMoves
