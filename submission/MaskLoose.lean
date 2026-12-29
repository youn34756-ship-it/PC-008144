import MaskMid
namespace Torque.Mask
open PairMoves
variable {D : List Site} {a : Site} {s t : Bits} {i b : Bool} {e : Hop} {l : List Hop} {c : ℕ}
theorem openEntry (nd : D.Nodup) (cn : Connected (disk D)) (bal : Balanced D) (u : Reach (disk D) s)
    (a1 : WindowAt D a) (low : (i=true → num (nine a) s ≤ 2) ∧
      (i=false → 7 ≤ num (nine a) s)) :
    ∃ p, Available D a s i (src p) ∧ dst p ∈ nine a := by
  obtain ⟨R,m⟩ := pullList (nineND _) (nineSub a1)
  obtain ⟨_,r⟩ := u
  have h := halfSize bal
  have l := m.length_eq
  rw [List.length_append,show (nine a).length = 9 from rfl] at l
  rw [r.count nd,(m.filter s).length_eq,List.filter_append,List.length_append] at h
  have ex : ∃ x ∈ R, s x = i := by
    by_contra no
    unfold num at low
    cases i
    · have eq : R.filter s = R := List.filter_eq_self.mpr (fun y j => by
        cases e : s y
        · exact False.elim (no ⟨y,j,e⟩)
        rfl)
      rw [eq] at h
      have := low.2 rfl
      omega
    have eq : R.filter s = [] := List.eq_nil_iff_forall_not_mem.mpr (fun x j =>
      no ⟨x,List.mem_filter.mp j⟩)
    rw [eq,List.length_nil] at h
    have := low.1 rfl
    omega
  obtain ⟨v,j,k⟩ := ex
  have h : PairMoves.beyond D a v := ⟨m.mem_iff.mpr (List.mem_append_right _ j),
    fun b => (List.nodup_append.mp (nd.perm m)).2.2 v b v j rfl⟩
  by_contra no
  have f : a ∈ nine a := by simp [nine]
  have q := cn (Available D a s i) (by
    intro p _ o g
    by_cases d : dst p ∈ nine a
    · exact False.elim (no ⟨p,g,d⟩)
    exact advance g ⟨o,d⟩) v h.1 ⟨h,s,[],.nil _ _,k⟩ a (nineSub a1 f)
  exact q.1.2 f

theorem looseGood (nd : D.Nodup) (cn : Connected (disk D)) (bal : Balanced D) (w : WindowAt D a)
    (u : Reach (disk D) s) (d : occupied 2 7 a s) :
    Ready (detector (disk D)) s a := by
  by_cases m : occupied 3 6 a s
  · exact centralWindow w m
  unfold occupied at d m
  have k : size (num (nine a) s) = 2 := by unfold size;split <;> omega
  let b := inverted (num (nine a) s)
  have l : ((!b)=true → num (nine a) s ≤ 2) ∧ ((!b)=false → 7 ≤ num (nine a) s) := by
    simp [b,inverted];omega
  obtain ⟨p,h,j⟩ := openEntry nd cn bal u w l
  unfold Ready
  simp only [k]
  have v := slot (show entry D a s b (idx a (dst p)) from ⟨p,h,j,rfl⟩)
  obtain ⟨o,t,l,r,y⟩ := h
  have cv : Covers (disk D) a := fun _ i => nineSub w i
  obtain ⟨_,x⟩ := supplySheet (detectorLaws _) cv r o j y
  exact Window.usingSlot (raw (detectorLaws _) cv _ _) (raw (detectorLaws _) cv _ _) x v

theorem looseSecond (nd : D.Nodup) (cn : Connected (disk D)) (bal : Balanced D) (w : WindowAt D a)
    (u : Reach (disk D) s) (d : sparse a s b) (r : Route (PairMoves.beyond D a) s t l)
    (h : PairMoves.beyond D a (src e)) (m : dst e ∈ nine a) (k : t (src e) = !b)
    (y : idx a (dst e) ≠ 4) :
    ∃ g, Window.Certified (label (detector (disk D)) a (blank a (step t e)) b) 2 g := by
  have x : (16:ℕ).testBit (idx a (dst e)) = false := by
    change (2^4:ℕ).testBit _ = _
    rw [Nat.testBit_two_pow]; simp [Ne.symm y]
  have j := insertLive (D:=D) (fun _ i => nineSub w i) h m k x
  have v := (Route.single j).reach.mp (atCenter w u d r)
  rw [insertStep t b 16 h.2 m] at v
  have p : Window.count (16 ^^^ 2^idx a (dst e)) = 2 := by
    have f : ∀ i : Fin 9, i.val ≠ 4 → Window.count (16 ^^^ 2^i.val) = 2 := by decide
    exact f ⟨_,bound m⟩ y
  have n := total a (blank a (step t e)) b (16 ^^^ 2^idx a (dst e))
  rw [p] at n
  have j := looseGood nd cn bal w v (by unfold occupied;rw [n];cases b <;> decide)
  unfold Ready at j
  simp only [blankRead,n] at j
  cases b <;> exact j
theorem looseFree (nd : D.Nodup) (cn : Connected (disk D)) (bal : Balanced D) (w : WindowAt D a)
    (u : Reach (disk D) s) (d : sparse a s b) (k : entry D a s b c) :
    ∃ g, ∀ e ∈ Window.turns 16, Window.avoids e c →
      Window.central (centered D a s b) e = g := by
  have m := slot k
  obtain ⟨p,⟨o,t,l,r,y⟩,n,rfl⟩ := k
  obtain ⟨g,h⟩ := looseSecond nd cn bal w u d r o n y m.2
  obtain ⟨f,x⟩ := supplySheet (detectorLaws _) (fun _ j => nineSub w j) r o n y
  refine ⟨f 16 + g (16 ^^^ 2^idx a (dst p)) + -f 16,?_⟩
  intro e j i
  rw [← Window.limited x h m j i,add_neg_cancel_right];rfl

#print axioms looseGood
#print axioms looseFree
end Torque.Mask
