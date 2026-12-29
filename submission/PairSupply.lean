import PairSquare
import CornerExist
namespace Torque.PairMoves
variable {U D : List Site} {a b x y : Site} {s w : Bits} {i : Bool}
def many (U : List Site) (s : Bits) (i : Bool) :=
  ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ s x = i ∧ s y = i

theorem spare (a x y z : Site) : ∃ v ∈ nine a, v ≠ x ∧ v ≠ y ∧ v ≠ z := by
  by_contra n
  have sub : nine a ⊆ [x,y,z] := by
    intro v h
    simp
    by_contra! k
    exact n ⟨v,h,k⟩
  have m := List.Nodup.length_le_of_subset (nineND a) sub
  exact (by decide : ¬ (9:ℕ) ≤ 3) m

theorem memA (j : x ∈ nine a) : x ∈ joint a b := memJoint.mpr (.inl (nineExact.mp j))
theorem memB (j : x ∈ nine b) : x ∈ joint a b := memJoint.mpr (.inr (nineExact.mp j))

theorem single (u : active a b s) (n : ¬many (joint a b) s i) :
    ∃ x ∈ nine a, x ∈ nine b ∧ s x = i ∧ ∀ y ∈ joint a b, y ≠ x → s y ≠ i := by
  have h {v : Site} (m : Mixed (disk (nine v)) s) : ∃ x ∈ nine v, s x = i := by
    cases i
    · exact m.2
    exact m.1
  obtain ⟨x,k,p⟩ := h u.1
  obtain ⟨y,l,q⟩ := h u.2
  have e : x=y := by
    by_contra r
    exact n ⟨_,memA k,_,memB l,r,p,q⟩
  subst y
  exact ⟨x,k,l,p,fun y m r j => n ⟨x,memA k,y,m,r.symm,p,j⟩⟩

theorem fresh (z : Clear D) (bal : Balanced D) (hs : Reach (disk D) s)
    (j : x ∈ D) (h : s x = i) (k : y ∈ D) (c : s y ≠ i) :
    ∃ t l, Route (disk (D.erase x)) s t l ∧ t y = i := by
  obtain ⟨l,r⟩ := hs
  have e := halfSize bal
  rw [r.count z.nd] at e
  have d := z.dozen bal
  have p := List.perm_cons_erase j
  have m := p.length_eq
  rw [List.length_cons] at m
  have q := (p.filter s).length_eq
  rw [q] at e
  have v := (Prune.eraseIff z.nd).mpr (show y ∈ D ∧ y ≠ x from ⟨k,fun t => c (t.symm ▸ h)⟩)
  apply prepare (z.nn.deleteOne z.nd z.conn z.nt j) v
  all_goals intro r;rw [r] at h;simp [h] at e;unfold num;omega

theorem firstChangeND {l : List Hop} (nd : D.Nodup)
    (p : x ∈ nine a) (q : x ∈ nine b) (v : s x = i)
    (flat : ∀ y ∈ joint a b, y ≠ x → s y ≠ i)
    (r : Route (disk (D.erase x)) s w l)
    (new : ∃ y ∈ joint a b, y ≠ x ∧ w y = i) :
    ∃ t, Safe (disk D) (active a b) s t ∧ active a b t ∧ ∀ j, many (joint a b) t j := by
  have make {u : Bits} (a : Site) (m : x ∈ nine a) (j : u x = i)
      (d : ∃ y ∈ nine a, u y ≠ i) : Mixed (disk (nine a)) u := by
    obtain ⟨y,l,h⟩ := d
    cases i
    · exact ⟨⟨y,l,by cases e : u y <;> simp_all⟩,x,m,j⟩
    exact ⟨⟨x,m,j⟩,y,l,by cases e : u y <;> simp_all⟩
  induction l generalizing s with
  | nil =>
    obtain ⟨y,k,e,h⟩ := new
    exact False.elim (flat y k e ((congrFun (show s=w from r.ends) y).trans h))
  | cons e l ih =>
    obtain ⟨j,g⟩ := cutRoute r
    obtain ⟨m,ne⟩ := (Prune.eraseIff nd).mp j.1
    obtain ⟨n,nf⟩ := (Prune.eraseIff nd).mp j.2.1
    have vx : step s e x = i := by simp [step,hit,ne,nf,v]
    have spareAt (t : Site) (sub : nine t ⊆ joint a b) :
        ∃ y ∈ nine t, s y ≠ i ∧ step s e y ≠ i := by
      obtain ⟨y,b,c,d,f⟩ := spare t x (src e) (dst e)
      have a := flat y (sub b) c
      exact ⟨y,b,a,by simp [step,hit,d.symm,f.symm,a]⟩
    obtain ⟨u,k,f,h⟩ := spareAt a (fun _ j => memA j)
    obtain ⟨o,bj,bk,bl⟩ := spareAt b (fun _ j => memB j)
    have i1 : active a b s := ⟨make a p v ⟨u,k,f⟩,make b q v ⟨o,bj,bk⟩⟩
    have i2 : active a b (step s e) := ⟨make a p vx ⟨u,k,h⟩,make b q vx ⟨o,bj,bl⟩⟩
    have hop : Safe (disk D) (active a b) s (step s e) := .hop ⟨m,n,j.2.2⟩ i1 i2
    by_cases t : ∀ y ∈ joint a b, y ≠ x → step s e y ≠ i
    · obtain ⟨w,r,a,b⟩ := ih vx t g
      exact ⟨w,hop.app r,a,b⟩
    push Not at t
    obtain ⟨y,c,d,f⟩ := t
    refine ⟨_,hop,i2,?_⟩
    intro j
    by_cases eq : j = i
    · exact ⟨x,memA p,y,c,d.symm,vx.trans eq.symm,f.trans eq.symm⟩
    have more : ∃ w ∈ nine a, w ≠ x ∧ w ≠ u ∧ w ≠ src e ∧ w ≠ dst e := by
      by_contra no
      have sub : nine a ⊆ [x,u,src e,dst e] := by
        intro w i
        simp
        by_contra! no'
        exact no ⟨w,i,no'⟩
      exact (by decide : ¬ (9:ℕ) ≤ 4) (List.Nodup.length_le_of_subset (nineND a) sub)
    obtain ⟨w,l,wx,wu,we,wf⟩ := more
    have tr : ∀ v, v ≠ i → v = j := by
      exact (by decide : ∀ i j : Bool, j ≠ i → ∀ v, v ≠ i → v = j) i j eq
    refine ⟨u,memA k,w,memA l,wu.symm,tr _ h,tr _ ?_⟩
    simp [step,hit,we.symm,wf.symm,flat _ (memA l) wx]

theorem firstChange {l : List Hop} (z : Clear D)
    (p : x ∈ nine a) (q : x ∈ nine b) (v : s x = i)
    (flat : ∀ y ∈ joint a b, y ≠ x → s y ≠ i)
    (r : Route (disk (D.erase x)) s w l)
    (new : ∃ y ∈ joint a b, y ≠ x ∧ w y = i) :
    ∃ t, Safe (disk D) (active a b) s t ∧ active a b t ∧ ∀ j, many (joint a b) t j :=
  firstChangeND z.nd p q v flat r new
#print axioms firstChange
end Torque.PairMoves
