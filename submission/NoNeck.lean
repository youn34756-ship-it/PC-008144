import Uncut
namespace Torque
variable {D A : List Site} {q : Hop} {o x : Site}

theorem NoNeck.closed (nn : NoNeck D) (nd : D.Nodup) (a : src q ∈ D) (b : dst q ∈ D)
    (U : Site → Prop) (pass : ∀ f, src f ∈ D → dst f ∈ D → apart q f → U (src f) → U (dst f))
    (i : x ∈ remainder D q) (m : U x) : ∀ y ∈ remainder D q, U y := by
  apply nn q a b U _ x i m
  intro f u v
  obtain ⟨l,r⟩ := (remainIff nd a b).mp u
  obtain ⟨k,t⟩ := (remainIff nd a b).mp v
  apply pass f l k
  rintro z j (e|e) <;> subst z
  · exact r j
  exact t j

theorem NoNeck.notNarrow (nn : NoNeck D) (nd : D.Nodup) (bal : Balanced D) :
    ¬NeckFailure D q := by
  rintro ⟨a,b,⟨x,h⟩,sz⟩
  have full : componentOff D q x = remainder D q := by
    apply List.filter_eq_self.mpr
    intro y i
    exact inPart_iff.mpr (nn.closed nd a b (Away D q x)
      (fun _ l k w => (awayStep l k w).mp) (h.present a b nd) .start _ i)
  obtain ⟨r,t,p,e,w,i,j⟩ := h
  have n := sz x ⟨r,t,p,e,w,i,j⟩
  rw [full] at n
  have both : 2 ≤ (remainder D q).length :=
    pairExists ((remainIff nd a b).mpr ⟨w.symm ▸ i,fun z => e.opposite _ z (.inl rfl)⟩)
      ((remainIff nd a b).mpr ⟨j,fun z => e.opposite _ z (.inr rfl)⟩) (ends t)
  have l := (removeEnds a b).length_eq
  have k := halfSize bal
  simp only [List.length_cons] at l
  omega

theorem NoNeck.noSide (nn : NoNeck D) (nd : D.Nodup) {C : List Site} {t : Hop}
    (sp : OuterSplit D A C q t) (side : Side (disk D) q A) (n : 0 < A.length) : False := by
  obtain ⟨x,i⟩ := List.exists_mem_of_length_pos n
  have a : src q ∈ D := List.Perm.mem_iff sp |>.mpr (by simp)
  have b : dst q ∈ D := List.Perm.mem_iff sp |>.mpr (by simp)
  have y : x ∈ D := List.Perm.mem_iff sp |>.mpr (by simp [i])
  have v := List.nodup_cons.mp (nd.perm sp)
  have w := List.nodup_cons.mp v.2
  have j := (List.nodup_cons.mp w.2).1
  have m : src t ∈ remainder D q := by
    apply (remainIff nd a b).mpr
    refine ⟨List.Perm.mem_iff sp |>.mpr (by simp),?_⟩
    rintro (e|e)
    · exact v.1 (by simp [e])
    exact w.1 (by simp [e])
  have all := nn.closed nd a b (fun z => z ∈ A) (fun f l k h => (side.closed f l k h).mp)
    ((remainIff nd a b).mpr ⟨y,side.off _ i⟩) i
  exact j (List.mem_cons_of_mem _ (List.mem_append_left _ (all _ m)))

theorem NoNeck.passes (nn : NoNeck D) (nd : D.Nodup) (bal : Balanced D)
    (conn : Connected (disk D)) (nt : NontrivialBase (disk D)) : ¬Obstructed D := by
  intro h
  cases h with
  | fork k =>
    obtain ⟨m,x,i,y,j,_,_,l,r,_,z,_⟩ := k
    exact z (nn.allJoined nd conn nt m i j l r)
  | neck k => exact nn.notNarrow nd bal k
  | twin _ sp u _ _ k l h => exact nn.noSide nd sp u (by omega)
#print axioms NoNeck.passes
end Torque
