import Peak
namespace Torque.Prune
variable {D : List Site} {x v : Site} {p : Hop}

theorem eraseIff (nd : D.Nodup) {x y : Site} : x ∈ D.erase y ↔ x ∈ D ∧ x ≠ y := by
  change disk (D.erase y) x ↔ cut (disk D) y x
  rw [cut_disk nd]

theorem faceAt (nd : D.Nodup) (h : Firm (disk D)) (n : 3 ≤ D.length)
    (i : src p ∈ D) (j : dst p ∈ D) :
    Full D (dualL p) ∨ Full D (dualR p) := by
  have s : ∃ v ∈ D, v ≠ src p ∧ v ≠ dst p := by
    by_contra t
    have l : D ⊆ [src p,dst p] := by
      intro v m
      simp;by_contra! g;exact t ⟨v,m,g⟩
    have z := List.Nodup.length_le_of_subset nd l
    simp at z;omega
  obtain ⟨v,m,r,t⟩ := s
  have k (w) : Connected (disk (D.erase w)) := by rw [← cut_disk nd];exact h.single w
  obtain ⟨q,a,_⟩ := firstArm (k (dst p)) ((eraseIff nd).mpr ⟨i,ends p⟩)
    ((eraseIff nd).mpr ⟨m,t⟩) r
  have u := (eraseIff nd).mp (show dst q ∈ D.erase (dst p) from a.tip)
  obtain ⟨l,g,c,d⟩ := closeArms (a:=p) (b:=q) (k (src p)) (fun _ l => List.mem_of_mem_erase l)
    i rfl a.root ((eraseIff nd).mpr ⟨j,(ends p).symm⟩) ((eraseIff nd).mpr ⟨u.1,a.ne.symm⟩)
  have no : src p ∉ D.erase (src p) := fun b => ((eraseIff nd).mp b).2 rfl
  have e : current l p = 1 := by
    rw [d p no]
    simp [direction,a.root,u.2,a.ne.symm,ends]
  have w := (dualDiff c p).trans e
  by_cases lft : winding l (dualL p) = 0
  · exact Or.inr (filled h.outer g c (by omega))
  exact Or.inl (filled h.outer g c lft)

theorem frontData (p : Hop) :
    adjacentTo (dst p) (dst (rightArm (rev p))) ∧
    adjacentTo (dst (leftArm p)) (dst (rightArm (rev p))) ∧
    src p ≠ dst (rightArm (rev p)) ∧
    adjacentTo (dst p) (dst (leftArm (rev p))) ∧
    adjacentTo (dst (rightArm p)) (dst (leftArm (rev p))) ∧
    src p ≠ dst (leftArm (rev p)) := by
  obtain ⟨i,j,d⟩ := p
  cases d <;> simp [nearOne,radius,src,dst,leftArm,rightArm,rev,dx,dy,opp]

theorem cornerOfPeak (nd : D.Nodup) (h : Firm (disk D)) (n : 3 ≤ D.length)
    (m : x ∈ D) (a : Extreme (disk D) x) :
    ∃ y z c, Corner (disk D) x y z c := by
  have t : ∃ v ∈ D, v ≠ x := by
    by_contra g
    have u : D ⊆ [x] := fun v l => by simp;by_contra b;exact g ⟨v,l,b⟩
    have k := List.Nodup.length_le_of_subset nd u
    simp at k;omega
  obtain ⟨v,i,j⟩ := t
  obtain ⟨p,b,_⟩ := firstArm h.conn m i j
  have u : adjacentTo x (dst p) := ⟨p,b.root,rfl⟩
  obtain ⟨f,g,k,l,r,t⟩ := frontData p
  rcases faceAt (p:=p) nd h n (b.root.symm ▸ m) b.tip with e|e
  · obtain ⟨_,_,w,z⟩ := front e
    have d : adjacentTo x (dst (leftArm p)) := ⟨leftArm p,b.root,rfl⟩
    have sep := (perpendicular p).1.symm
    exact ⟨_,_,_,m,b.tip,w,z,u,d,f,g,sep,b.root ▸ k,a.2 _ _ b.tip w u d sep,a.1⟩
  obtain ⟨w,z⟩ := back e
  have d : adjacentTo x (dst (rightArm p)) := ⟨rightArm p,b.root,rfl⟩
  have sep := (perpendicular p).2.1.symm
  exact ⟨_,_,_,m,b.tip,w,z,u,d,l,r,sep,b.root ▸ t,a.2 _ _ b.tip w u d sep,a.1⟩

theorem firstPocket (m : ∃ x, x ∈ D) : ∃ L e, Pocket D L e ∧ Minimal D L := by
  obtain ⟨a,h⟩ := beyond D
  apply minimize (S:=D) (e:=⟨a,0,.east⟩)
  refine ⟨m,fun _ i => i,?_,fun _ _ _ j _ => Or.inl j⟩
  intro v i
  have t := h v i
  rintro (rfl|rfl) <;> simp [src,dst,dx,dy] at t
#print axioms cornerOfPeak
end Torque.Prune
