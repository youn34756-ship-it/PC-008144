import Fan
namespace Torque
variable {D E : List Site} {o x y : Site} {a b p : Hop} {l : List Hop}

theorem groundPath (c : Connected (disk E)) (i : x ∈ E) (j : y ∈ E) :
    ∃ l, Ground E l ∧ ∀ f, flux f l = f y - f x := by
  let U := fun w => ∃ l, Ground E l ∧ ∀ f, flux f l = f w - f x
  apply c U _ _ i _ _ j
  · intro p h k r
    obtain ⟨l,t,u⟩ := r
    refine ⟨p::l,?_,fun f => by rw [flux,u];omega⟩
    intro q g
    rcases List.mem_cons.mp g with rfl|g
    · exact ⟨h,k⟩
    exact t q g
  exact ⟨[],by simp [Ground],by simp [flux]⟩

theorem closeArms (c : Connected (disk E)) (sub : E ⊆ D) (m : o ∈ D)
    (u : src a = o) (v : src b = o) (i : dst a ∈ E) (j : dst b ∈ E) :
    ∃ l, Ground D l ∧ Circulation l ∧
      ∀ p, src p ∉ E → current l p = direction p a + direction p (rev b) := by
  obtain ⟨l,h,t⟩ := groundPath c i j
  refine ⟨a::rev b::l,?_,?_,?_⟩
  · intro r k
    simp at k
    rcases k with rfl|rfl|k
    · exact ⟨u.symm ▸ m,sub i⟩
    · simp [v,m,sub j]
    exact ⟨sub (h r k).1,sub (h r k).2⟩
  · intro f
    rw [flux,flux,revSrc,revDst,t,u,v]
    omega
  intro p n
  have z := h.missing (p:=p) n
  simp only [current,List.map_cons,List.sum_cons] at *
  rw [z,add_zero]

theorem NoNeck.adjacentFaces (nn : NoNeck D) (nd : D.Nodup) (s : Solid D)
    (h : Full D (dualL p)) (k : Full D (dualR p)) :
    WindowAt D (src p) ∨ WindowAt D (dst p) := by
  obtain ⟨i,j,a,_⟩ := front h
  have b := (back k).1
  obtain ⟨u,v,w⟩ := perpendicular p
  have off (q) (g : src q = src p) (t : dst q ∈ D) (e : dst q ≠ dst p) :
      dst q ∈ remainder D p := by
    apply (remainIff nd i j).mpr
    exact ⟨t,fun z => z.elim (fun z => ends q (g.trans z)) e.symm⟩
  obtain ⟨l,g,c,d⟩ := closeArms (a:=leftArm p) (b:=rightArm p) (nn p i j)
    (fun _ m => ((remainIff nd i j).mp m).1) i rfl rfl
    (off (leftArm p) rfl a u) (off (rightArm p) rfl b v)
  have ns : src p ∉ remainder D p := fun z => ((remainIff nd i j).mp z).2 (.inl rfl)
  have nt : dst p ∉ remainder D p := fun z => ((remainIff nd i j).mp z).2 (.inr rfl)
  have e : src p ≠ dst (leftArm p) := ends (leftArm p)
  have f : src p ≠ dst (rightArm p) := ends (rightArm p)
  have x : current l p = 0 := by
    rw [d p ns]
    simp [direction,show src (leftArm p) = src p from rfl,show src (rightArm p) = src p from rfl,
      u,v,ends,e.symm,f.symm]
  have same := sub_eq_zero.mp ((dualDiff c p).trans x)
  by_cases z : winding l (dualL p) = 0
  · left
    have h1 := dualDiff c (leftArm p)
    have h2 := dualDiff c (rightArm p)
    rw [fanL,d (leftArm p) ns,z] at h1
    rw [fanR,d (rightArm p) ns,← same,z] at h2
    simp [direction,show src (leftArm p) = src p from rfl,show src (rightArm p) = src p from rfl,
      w,w.symm,e,e.symm,f,f.symm] at h1 h2
    exact windowOfFan h k (filled s g c (by omega)) (filled s g c (by omega))
  right
  have zero (q : Hop) (root : src q = dst p) : current l q = 0 := by
    rw [d q (by rwa [root])]
    simp [direction,root,show src (leftArm p) = src p from rfl,show src (rightArm p) = src p from rfl,
      u,v,ends]
  have h1 := dualDiff c (leftArm (rev p))
  have h2 := dualDiff c (rightArm (rev p))
  rw [fanL,zero _ rfl,show dualL (rev p) = dualR p from rfl] at h1
  rw [fanR,zero _ rfl,dualR,revInvol] at h2
  exact windowOfFan (p:=rev p) k (by simpa [dualR,revInvol] using h)
    (filled s g c (by omega)) (filled s g c (by omega))
#print axioms NoNeck.adjacentFaces
end Torque
