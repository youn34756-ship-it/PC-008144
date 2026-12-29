import PanelSupply
namespace Torque.PairMoves
variable {D : List Site} {a x : Site} {e : Hop} {s : Bits}

theorem sole (h : live (disk (nine a)) s e) (j : x ∈ nine a) (n : ¬hit e x) :
    (num (nine a) s = 1 → s x = false) ∧ (num (nine a) s = 8 → s x = true) := by
  constructor
  · intro k
    by_contra! v
    have r : s x = true := by simpa using v
    have b : 2 ≤ num (nine a) s := pairExists
      (List.mem_filter.mpr ⟨h.1,h.2.2.1⟩) (List.mem_filter.mpr ⟨j,r⟩)
      (fun i => n (.inl i))
    omega
  intro k
  by_contra! v
  have r : s x = false := by simpa using v
  have i : dst e ≠ x := fun t => n (.inr t)
  have nd : [dst e,x].Nodup := by simp [i]
  obtain ⟨R,m⟩ := pullList (D:=nine a) nd (by
    have t : dst e ∈ nine a := h.2.1
    simp [List.cons_subset,t,j])
  have p := m.length_eq
  rw [List.length_append,show (nine a).length = 9 from rfl,
    show [dst e,x].length = 2 from rfl] at p
  unfold num at k
  rw [(m.filter s).length_eq] at k
  simp [h.2.2.2,r] at k
  have := List.length_filter_le s R
  omega

theorem borrow (z : Clear D) (bal : Balanced D) (a1 : WindowAt D a)
    (hs : Reach (disk D) s) (h : live (disk (nine a)) s e)
    (small : num (nine a) s = 1 ∨ num (nine a) s = 8) :
    ∃ w l, Route (disk (remainder D e)) s w l ∧
      ((num (nine a) s = 1 ∧ num (nine a) w = 2) ∨
       (num (nine a) s = 8 ∧ num (nine a) w = 7)) := by
  let i := decide (num (nine a) s = 1)
  have low : (i = true → num (nine a) s ≤ 2) ∧ (i = false → 7 ≤ num (nine a) s) := by
    simp [i];omega
  obtain ⟨x,m,v⟩ := exterior z bal hs a1 low
  obtain ⟨p,⟨o,w,l,g,k⟩,j,n⟩ := supplyAway z a1 h.1 h.2.1 m v
  have inc : ∀ u, beyond D a u → disk (remainder D e) u := by
    intro u a
    refine (remainIff z.nd (nineSub a1 h.1) (nineSub a1 h.2.1)).mpr ⟨a.1,?_⟩
    rintro (rfl|rfl)
    · exact a.2 h.1
    exact a.2 h.2.1
  have ip := inc _ o
  have jp : disk (remainder D e) (dst p) := (remainIff z.nd (nineSub a1 h.1)
    (nineSub a1 h.2.1)).mpr ⟨nineSub a1 j,n⟩
  have eq : ∀ u ∈ nine a, s u = w u := fun u m => g.outside u (fun d => d.2 m)
  have cnt : num (nine a) s = num (nine a) w := congrArg List.length (List.filter_congr eq)
  have y := eq _ j
  rcases small with t|t
  · have q : live (disk (remainder D e)) w p := ⟨ip,jp,by simpa [i,t] using k,
      y.symm.trans ((sole h j n).1 t)⟩
    have u := takeOne (nineND _) o.2 j q.2.2.2
    exact ⟨_,_,(subroute g inc).app (.single q),.inl ⟨t,by omega⟩⟩
  have q : live (disk (remainder D e)) w (rev p) := by
    rw [live,revSrc,revDst]
    exact ⟨jp,ip,y.symm.trans ((sole h j n).2 t),by simpa [i,t] using k⟩
  have u := lose (nineND a) (e:=rev p) (by simpa using j) (by simpa using o.2) q.2.2.1
  exact ⟨_,_,(subroute g inc).app (.single q),.inr ⟨t,by omega⟩⟩
#print axioms borrow
end Torque.PairMoves
