import MaskLocalLaw
namespace Torque.Mask
open PairMoves
variable {D : List Site} {a b x : Site} {s : Bits} {i : Bool}

theorem rareType (p : x ∈ nine a) (v : s x = i)
    (flat : ∀ y ∈ PairMoves.joint a b, y ≠ x → s y ≠ i) : sparse a s (!i) := by
  have k := List.perm_cons_erase p
  have m : Uniform ((nine a).erase x) (!i) s := by
    intro y h
    have t := (Prune.eraseIff (nineND _)).mp h
    have e := flat y (memA t.1) t.2
    cases i <;> simpa using e
  have l := k.length_eq
  rw [List.length_cons,show (nine a).length = 9 from rfl] at l
  unfold sparse num
  rw [(k.filter s).length_eq,List.filter_cons,v]
  have h := (uniformCount _ _ _).mp m
  cases i <;> simp only [Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,List.length_cons] at h ⊢ <;> omega

theorem secondVisit (nd : D.Nodup) (bal : Balanced D) (hs : Reach (disk D) s)
    (a1 : WindowAt D a) (hw : HeavyWindow D a) (p : x ∈ nine a) (v : s x = i)
    (flat : ∀ y ∈ PairMoves.joint a b, y ≠ x → s y ≠ i) :
    ∃ w l, Route (disk (D.erase x)) s w l ∧ ∃ y ∈ PairMoves.joint a b, y ≠ x ∧ w y = i := by
  obtain ⟨y,j,d,_⟩ := spare a x x x
  have out : ∃ e, src e = x ∧ dst e ∈ nine a := by
    by_contra no
    exact d (nineConnected a (fun v => v = x)
      (fun e _ n m => False.elim (no ⟨e,m,n⟩)) x p rfl y j)
  obtain ⟨e,rfl,n⟩ := out
  obtain ⟨q,⟨g,t,l,r,y⟩,m,h⟩ := heavyEntry nd bal a1 hs (rareType p v flat) hw p n
  rw [Bool.not_not] at y
  have ne : dst q ≠ src e := fun r => h (.inl r.symm)
  have c : ∀ y, ext D a y → disk (D.erase (src e)) y :=
    fun _ f => (Prune.eraseIff nd).mpr ⟨f.1,fun h => f.2 (h.symm ▸ p)⟩
  have l1 := c _ g
  have l2 : disk (D.erase (src e)) (dst q) := (Prune.eraseIff nd).mpr ⟨nineSub a1 m,ne⟩
  have k : t (dst q) ≠ i := by
    rw [← r.outside _ (fun g => g.2 m)]
    exact flat _ (memA m) ne
  have l3 : live (disk (D.erase (src e))) t (inward q (!i)) := by
    cases i <;> simp [live,inward,l1,l2,y] <;> simpa using k
  refine ⟨_,_,(subroute r c).app (.single l3),_,memA m,ne,?_⟩
  cases i <;> simp [inward,step,hit] <;> simpa using k

theorem heavyEnough (nd : D.Nodup) (bal : Balanced D) (hs : Reach (disk D) s)
    (a1 : WindowAt D a) (hw : HeavyWindow D a) (u : active a b s) :
    ∃ w, Safe (disk D) (active a b) s w ∧ active a b w ∧
      2 ≤ num (PairMoves.joint a b) w ∧ num (PairMoves.joint a b) w + 2 ≤ (PairMoves.joint a b).length := by
  have supply : ∃ t, Safe (disk D) (active a b) s t ∧ active a b t ∧
      ∀ i, many (PairMoves.joint a b) t i := by
    by_cases n : ∀ i, many (PairMoves.joint a b) s i
    · exact ⟨s,.stay u,u,n⟩
    push Not at n
    obtain ⟨i,t⟩ := n
    obtain ⟨x,p,q,v,flat⟩ := PairMoves.single u t
    obtain ⟨_,_,r,m⟩ := secondVisit nd bal hs a1 hw p v flat
    exact firstChangeND nd p q v flat r m
  obtain ⟨w,p,q,r⟩ := supply
  refine ⟨w,p,q,?_,?_⟩
  · obtain ⟨x,i,y,j,k,c,d⟩ := r true
    exact pairExists (List.mem_filter.mpr ⟨i,c⟩) (List.mem_filter.mpr ⟨j,d⟩) k
  obtain ⟨x,i,y,j,k,c,d⟩ := r false
  have n : [x,y].Nodup := by simp [k]
  obtain ⟨R,m⟩ := pullList n (D:=PairMoves.joint a b) (by simp [List.cons_subset,i,j])
  unfold num
  rw [(m.filter w).length_eq,m.length_eq]
  have t := List.length_filter_le w R
  simp [c,d]
  omega

theorem thirdHeavy {c : Site} (nd : D.Nodup) (bal : Balanced D) (hs : Reach (disk D) s)
    (a1 : WindowAt D a) (hw : HeavyWindow D a) (b1 : WindowAt D b) (h : a ≠ b)
    (f : Overlap D a c) (u : active a b s) :
    ∃ w, Safe (disk D) (active a b) s w ∧ Mixed (disk (nine c)) w := by
  by_cases pos : 0 < (region a b).length
  · obtain ⟨q,r,t,p,k⟩ := commonFace f
    have mem (x) (i : x ∈ [src q,dst q,src t,dst t]) : x ∈ nine a ∧ x ∈ nine c := by
      obtain ⟨l,j⟩ := exactRegion.mp (k.inside i)
      exact ⟨nineExact.mpr l,nineExact.mpr j⟩
    obtain ⟨x,i⟩ := mem (src q) (by simp)
    obtain ⟨y,j⟩ := mem (dst q) (by simp)
    obtain ⟨v,p,m,l,n⟩ := heavyEnough nd bal hs a1 hw u
    obtain ⟨w,bw,eq,o,e,g⟩ := target a b _ _ (ends q) x y l n
    have path := (pairConnected a1 b1 h pos (mixedIff.mp m.1) (mixedIff.mp m.2)
      (mixedIff.mp bw.1) (mixedIff.mp bw.2) eq o).2
    refine ⟨w,p.app ?_,⟨_,i,e⟩,_,j,g⟩
    unfold active
    simp only [mixedIff]
    exact path
  exact PairMoves.separated a1 f u pos
#print axioms thirdHeavy
end Torque.Mask
