import PanelCut
namespace Torque.PairMoves
variable {D : List Site} {a x y : Site} {e : Hop} {s : Bits}

theorem avoidChoice (h : ¬(src e ∈ nine a ∧ dst e ∈ nine a)) :
    ∃ y, a ≠ y ∧ ∀ x, x ∈ rem a y ↔ x ∈ nine a ∧ ¬hit e x := by
  have g (p : Hop) : src p = a → dst p ∈ nine a := by
    intro t
    rw [← t,nineExact]
    obtain ⟨i,j,d⟩ := p
    cases d <;> simp [InWindow,src,dst,dx,dy] <;> omega
  by_cases m : src e ∈ nine a
  · have n : dst e ∉ nine a := fun t => h ⟨m,t⟩
    refine ⟨src e,fun i => n (g e i.symm),?_⟩
    intro x
    rw [rem,Prune.eraseIff (nineND _),hit]
    grind
  refine ⟨dst e,?_,?_⟩
  · intro i
    have t := g (rev e) (by simpa using i.symm)
    exact m (by simpa using t)
  intro x
  rw [rem,Prune.eraseIff (nineND _),hit]
  grind

theorem keepBoth (h : ∀ x, x ∈ rem a y ↔ x ∈ nine a ∧ ¬hit e x)
    (l : live (disk D) s e) (b : Mixed (disk (nine a)) s)
    (d : Mixed (disk (nine a)) (step s e)) :
    Mixed (disk (rem a y)) s := by
  by_cases m : src e ∈ nine a
  · have eq : src e = y := by
      by_contra n
      exact ((h _).mp (inRem.mpr ⟨nineExact.mp m,n⟩)).2 (.inl rfl)
    obtain ⟨x,i,j⟩ := d.1
    obtain ⟨v,k,u⟩ := b.2
    have n : x ≠ y := by intro r;rw [r,← eq] at j;simp [step,hit,l.2.2.1] at j
    have p := inRem.mpr ⟨nineExact.mp i,n⟩
    have q := ((h _).mp p).2
    exact ⟨⟨_,p,by simpa [step,q] using j⟩,v,inRem.mpr ⟨nineExact.mp k,by
      intro r;rw [r,← eq,l.2.2.1] at u;contradiction⟩,u⟩
  obtain ⟨x,i,j⟩ := b.1
  obtain ⟨v,k,u⟩ := d.2
  have no : ¬hit e v := by
    rintro (t|t)
    · exact m (t.symm ▸ k)
    rw [← t] at u
    simp [step,hit,l.2.2.2] at u
  refine ⟨⟨x,(h x).mpr ⟨i,?_⟩,j⟩,v,(h v).mpr ⟨k,no⟩,by simpa [step,no] using u⟩
  rintro (t|t)
  · exact m (t.symm ▸ i)
  rw [← t,l.2.2.2] at j;contradiction

theorem findTurn (a1 : WindowAt D a) (n : a ≠ y) (h : Mixed (disk (rem a y)) s) :
    ∃ w q r t p i, Within (rem a y) s w ∧ Box q r t p ∧
      Route (disk (rem a y)) w w (around i q r t p) := by
  obtain ⟨q,r,t,p,b,nd,sub⟩ := avoiding a1 n
  obtain ⟨R,m⟩ := pullList nd sub
  have len : 5 ≤ (rem a y).length := by
    unfold rem
    by_cases e : y ∈ nine a
    · have l := (List.perm_cons_erase e).length_eq
      rw [List.length_cons,show (nine a).length = 9 from rfl] at l
      omega
    rw [List.erase_of_not_mem e];exact (by decide : 5 ≤ 9)
  obtain ⟨⟨x,j,k⟩,⟨v,o,u⟩⟩ := h
  have lo : 1 ≤ num (rem a y) s := List.length_pos_iff.mpr
    (List.ne_nil_of_mem (List.mem_filter.mpr ⟨j,k⟩))
  have hi : num (rem a y) s < (rem a y).length := by
    by_contra! l
    have eq := (List.filter_sublist (l:=rem a y) (p:=s)).eq_of_length_le l
    rw [List.filter_eq_self.mp eq v o] at u;contradiction
  have no : (rem a y).Nodup := (nineND a).erase _
  obtain ⟨w,e,i,j,k,o⟩ := oddFace s no m len lo hi
  obtain ⟨_,r1,_⟩ := diameter no (remConn n) e o
  exact ⟨w,q,r,t,p,_,⟨_,r1⟩,b,b.turn ⟨sub (by simp),sub (by simp),i,j⟩
    (sub (by simp)) (sub (by simp)) _ rfl k.symm⟩
#print axioms findTurn
end Torque.PairMoves
