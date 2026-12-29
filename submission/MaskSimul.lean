import MaskExchange
namespace Torque.Mask
open PairMoves
variable {D : List Site} {a x y : Site} {s t : Bits} {b : Bool} {l : List Hop}

theorem spareMark (ndD : D.Nodup) (bal : Balanced D) (w : WindowAt D a)
    (u : Reach (disk D) s) (d : sparse a s b) (e : PairMoves.beyond D a x) :
    ∃ z, PairMoves.beyond D a z ∧ z ∉ [x] ∧ s z = !b := by
  let Z := [x]
  have g : Zone (PairMoves.beyond D a) Z := by
    refine ⟨by simp [Z],?_,by simpa [Z] using e⟩
    intro U _ i m h j n
    simp [disk,Z] at m n
    exact n.symm ▸ m ▸ h
  have nd : (nine a ++ Z).Nodup := List.nodup_append.mpr
    ⟨nineND _,g.nd,fun x j y k e => (g.sub y k).2 (e ▸ j)⟩
  have sub : nine a ++ Z ⊆ D := by
    intro x j
    exact (List.mem_append.mp j).elim (fun j => nineSub w j) (fun k => (g.sub x k).1)
  obtain ⟨R,m⟩ := pullList nd sub
  have y := (List.nodup_append.mp (ndD.perm m)).2.2
  by_contra no
  have flat : Uniform R b s := by
    intro x i
    have a1 : x ∈ D := m.mem_iff.mpr (List.mem_append_right _ i)
    have k : x ∉ nine a ++ Z := fun j => y x j x i rfl
    simp only [List.mem_append,not_or] at k
    have v : s x ≠ !b := fun t => no ⟨x,⟨a1,k.1⟩,k.2,t⟩
    cases b <;> simpa using v
  obtain ⟨_,r⟩ := u
  have j := halfSize bal
  have ht := m.length_eq
  rw [List.length_append,List.length_append,show (nine a).length = 9 from rfl] at ht
  rw [r.count ndD,(m.filter s).length_eq,List.filter_append,List.filter_append,
    List.length_append,List.length_append,(uniformCount _ _ _).mp flat] at j
  unfold sparse num at d
  have len : Z.length = 1 := rfl
  have le := List.length_filter_le s Z
  cases b <;> simp only [Bool.false_eq_true,↓reduceIte] at d j <;> omega

abbrev ext (D : List Site) (a : Site) := PairMoves.beyond D a

theorem access.offers (h : access (ext D a) x y) (i : s x = b)
    (m : ext D a y) : Available D a s b y := by
  refine ⟨m,?_⟩
  by_cases k : s y = b
  · exact ⟨s,[],.nil _ _,k⟩
  cases b
  · obtain ⟨_,c⟩ := h.2
    obtain ⟨_,_,r,_,j,_⟩ := c s (by simpa using k) i
    exact ⟨_,_,r,j⟩
  obtain ⟨_,c⟩ := h.1
  obtain ⟨_,_,r,_,_,j,_⟩ := c s i (by simpa using k)
  exact ⟨_,_,r,j⟩

def CoversSupply (D : List Site) (a : Site) (s : Bits) (b : Bool) (x y : Site) :=
  ∀ p, Available D a s (!b) (src p) → dst p ∈ nine a →
    access (ext D a) (src p) x ∨ access (ext D a) (src p) y

theorem simultaneous (nd : D.Nodup) (cn : Connected (disk D)) (bal : Balanced D)
    (w : WindowAt D a) (u : Reach (disk D) s) (d : sparse a s b)
    (i : Available D a s (!b) x) (j : Available D a s (!b) y) (v : y ≠ x)
    (cov : CoversSupply D a s b x y) :
    ∃ t l, Route (ext D a) s t l ∧ t x = !b ∧ t y = !b := by
  obtain ⟨e,t,l,r,k⟩ := i
  obtain ⟨f,t',l',r',k'⟩ := j
  obtain ⟨z,_,p,h⟩ := traceBack (r.back.app r') f k'
  suffices ∃ q, q ≠ x ∧ t q = !b ∧ access (ext D a) q y by
    obtain ⟨q,m,n,a1⟩ := this
    obtain ⟨_,_,o,g,j⟩ := a1.bring n k m v
    exact ⟨_,_,r.app o,j,g⟩
  by_cases l : z = x
  · subst z
    have r1 := (subroute r (B:=disk D) (fun _ i => i.1)).reach.mp u
    have eq : num (nine a) s = num (nine a) t := congrArg List.length
      (List.filter_congr fun x j => r.outside x (fun m => m.2 j))
    obtain ⟨q,m,n,o⟩ := spareMark nd bal w r1 (eq.symm.trans d) e
    refine ⟨q,by simpa using n,o,?_⟩
    by_contra no
    let U (v : Site) := ext D a v ∧ access (ext D a) q v
    have c : a ∈ nine a := by simp [nine]
    have g := cn U (by
      intro p _ n j
      by_cases b1 : dst p ∈ nine a
      · obtain ⟨_,t1,l1,v1,y1⟩ := j.2.offers o j.1
        rcases cov p ⟨j.1,t1,_,r.app v1,y1⟩ b1 with a1|a1
        · exact False.elim (no (j.2.trans (a1.trans h)))
        exact False.elim (no (j.2.trans a1))
      exact ⟨⟨n,b1⟩,j.2.trans (.edge j.1 ⟨n,b1⟩)⟩) q m.1 ⟨m,.id _ _⟩ a (nineSub w c)
    exact g.1.2 c
  exact ⟨z,l,p,h⟩
#print axioms simultaneous
end Torque.Mask
