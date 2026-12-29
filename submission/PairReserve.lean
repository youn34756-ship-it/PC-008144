import PairSupply
namespace Torque.PairMoves
variable {U D : List Site} {a b x y : Site} {s : Bits}

theorem enough (z : Clear D) (bal : Balanced D) (hs : Reach (disk D) s)
    (a1 : WindowAt D a) (u : active a b s) :
    ∃ w, Safe (disk D) (active a b) s w ∧ active a b w ∧
      2 ≤ num (joint a b) w ∧ num (joint a b) w + 2 ≤ (joint a b).length := by
  have supply : ∃ t, Safe (disk D) (active a b) s t ∧ active a b t ∧
      ∀ i, many (joint a b) t i := by
    by_cases n : ∀ i, many (joint a b) s i
    · exact ⟨s,.stay u,u,n⟩
    push Not at n
    obtain ⟨i,t⟩ := n
    obtain ⟨x,p,q,v,flat⟩ := single u t
    obtain ⟨y,j,d,_⟩ := spare a x x x
    obtain ⟨w,_,r,e⟩ := fresh z bal hs (nineSub a1 p) v (nineSub a1 j) (flat y (memA j) d)
    exact firstChange z p q v flat r ⟨y,memA j,d,e⟩
  obtain ⟨w,p,q,r⟩ := supply
  refine ⟨w,p,q,?_,?_⟩
  · obtain ⟨x,i,y,j,k,c,d⟩ := r true
    exact pairExists (List.mem_filter.mpr ⟨i,c⟩) (List.mem_filter.mpr ⟨j,d⟩) k
  obtain ⟨x,i,y,j,k,c,d⟩ := r false
  have n : [x,y].Nodup := by simp [k]
  obtain ⟨R,m⟩ := pullList n (D:=joint a b) (by simp [List.cons_subset,i,j])
  unfold num
  rw [(m.filter w).length_eq,m.length_eq]
  have t := List.length_filter_le w R
  simp [c,d]
  omega

theorem sites (a b x y : Site) (k : x ≠ y) (i : x ∈ nine a) (j : y ∈ nine a) :
    ∃ z ∈ nine b, ∃ v ∈ nine b, ∃ R, (joint a b).Perm ([x,z,y,v] ++ R) := by
  obtain ⟨z,l,p,q,_⟩ := spare b x y x
  obtain ⟨v,m,u,r,t⟩ := spare b x y z
  have nd : [x,z,y,v].Nodup := by simp [p.symm,k,u.symm,q,t.symm,r.symm]
  refine ⟨z,l,v,m,pullList nd ?_⟩
  simp [List.cons_subset,memA (b:=b) i,memA (b:=b) j,memB (a:=a) l,memB (a:=a) m]

theorem target (a b : Site) (x y : Site) (k : x ≠ y) (i : x ∈ nine a) (j : y ∈ nine a)
    (lo : 2 ≤ num (joint a b) s) (hi : num (joint a b) s + 2 ≤ (joint a b).length) :
    ∃ w, active a b w ∧ total a b s = total a b w ∧
      (∀ v, ¬unionBoard a b v → s v = w v) ∧ w x = true ∧ w y = false := by
  obtain ⟨z,z1,v,v1,R,m⟩ := sites a b x y k i j
  have l := m.length_eq
  simp at l
  let n := num (joint a b) s - 2
  have p : (joint a b).Perm ((x :: z :: R.take n) ++ (y :: v :: R.drop n)) := by
    apply m.trans
    apply List.Perm.cons
    apply List.Perm.cons
    have e : ([y,v] ++ R.take n).Perm (R.take n ++ [y,v]) := List.perm_append_comm
    simpa [List.append_assoc] using e.append_right (R.drop n)
  obtain ⟨w,bw,c,d,o⟩ := plant s (jointND a b) p
  have cx := c x (by simp)
  have dy := d y (by simp)
  refine ⟨w,⟨⟨⟨x,i,cx⟩,y,j,dy⟩,⟨z,z1,c z (by simp)⟩,v,v1,d v (by simp)⟩,?_,
    fun v f => o v (mt memJoint.mp f),cx,dy⟩
  rw [← jointNum,← jointNum,bw]
  simp only [List.length_cons,List.length_take]
  unfold n
  omega
#print axioms enough
#print axioms target
end Torque.PairMoves
