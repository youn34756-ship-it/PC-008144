import Wing
namespace Torque.Prune
variable {D : List Site} {x y z o : Site} {p q : Hop}

theorem makesEntry (x y : Site) (i : x ∈ D) (j : y ∈ D)
    (s : adjacentTo (src p) x) (r : adjacentTo x y) (t : adjacentTo y (dst p))
    (u : dst p ≠ x) (v : src p ≠ y) : Entry D p x := by
  have a := nearNe s
  have b := nearNe r
  have c := nearNe t
  obtain ⟨s,f,g⟩ := s
  obtain ⟨r,h,k⟩ := r
  obtain ⟨t,l,m⟩ := t
  refine ⟨s,r,t,⟨f,g.trans h.symm,k.trans l.symm,m,?_,?_⟩,h,i,by rwa [k]⟩
  · simp only [apart,hit,h,k];grind
  have := ends p
  simp only [apart,hit,f,g,l,m];grind

theorem armEntry (solid : Solid D)
    (a : src p ∈ D) (b : dst p ∈ D) (j : src q = src p)
    (r : dst q ∈ wing D (src p) (dst p)) (n : dst q ≠ dst p) :
    ∃ w, Entry D p w := by
  have i := startWing b (ends p).symm
  obtain ⟨l,g,c,d⟩ := closeArms (a:=p) (b:=q) (wingConnected _ _ _) (wingSub _ _ _) a rfl j i r
  have z : src p ∉ wing D (src p) (dst p) := fun m => (inWing.mp m).2.1 rfl
  have u : src p ≠ dst q := j ▸ ends q
  have e : current l p = 1 := by
    rw [d p z];simp [direction,j,n,u.symm,ends]
  have w := (dualDiff c p).trans e
  obtain ⟨f,t,k,f',t',k'⟩ := frontData p
  by_cases left : winding l (dualL p) = 0
  · obtain ⟨i1,i2⟩ := back (p:=p) (filled solid g c (by omega))
    exact ⟨_,makesEntry _ _ i1 i2 ⟨rightArm p,rfl,rfl⟩ t' (nearSwap f')
      (perpendicular p).2.1.symm k'⟩
  obtain ⟨_,_,i1,i2⟩ := front (p:=p) (filled solid g c left)
  exact ⟨_,makesEntry _ _ i1 i2 ⟨leftArm p,rfl,rfl⟩ t (nearSwap f)
    (perpendicular p).1.symm k⟩

theorem visiblePart (nd : D.Nodup) (a : src p ∈ D) (b : dst p ∈ D) (v : Entry D p x) :
    (componentOff D p x).length < (wing D (src p) (dst p)).length := by
  have inc : x ∈ wing D (src p) (dst p) := by
    obtain ⟨r,t,g,k,rfl,i,j⟩ := v
    have l : dst t ≠ src p := fun z => k.opposite _ (.inl rfl) (.inr z)
    have h : src t ≠ src p := fun z => k.opposite _ (.inl rfl) (.inl z)
    have m : adjacentTo (dst p) (dst t) := nearSwap ⟨g,k.right.symm,k.finish⟩
    exact nextWing (nextWing (startWing b (ends p).symm) j l m) i h (nearSwap ⟨t,rfl,rfl⟩)
  have sub : componentOff D p x ⊆ wing D (src p) (dst p) := by
    intro y m
    have l := inPart_iff.mp (List.mem_filter.mp m).2
    clear m
    induction l with
    | start => exact inc
    | @extend q _ _ i z ih =>
      exact nextWing ih i (fun e => z _ (.inl rfl) (.inr e)) ⟨q,rfl,rfl⟩
  have no : dst p ∉ componentOff D p x := fun y =>
    ((remainIff nd a b).mp (List.mem_filter.mp y).1).2 (.inr rfl)
  have nd' : (componentOff D p x).Nodup :=
    (List.nodup_cons.mp (List.nodup_cons.mp (nd.perm (removeEnds a b))).2).2.filter _
  exact List.Nodup.length_le_of_subset (List.nodup_cons.mpr ⟨no,nd'⟩)
    (List.cons_subset.mpr ⟨startWing b (ends p).symm,sub⟩)

#print axioms visiblePart
end Torque.Prune
