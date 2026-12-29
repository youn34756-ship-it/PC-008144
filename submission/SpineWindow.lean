import SpineBridge
namespace Torque.Spine
open Prune
variable {D E F : List Site} {o w x y z : Site} {p q r t : Hop}
variable {a b c f g : Site} {P : Site → Prop}

theorem mainPair (d : Passed D) (u : Centre D (dualL p)) (v : Centre D (dualR p)) :
    WindowAt D (src p) ∨ WindowAt D (dst p) := by
  have h := u.1
  have k := v.1
  have s := d.solid
  have nd := d.nd
  obtain ⟨i,j,a,b⟩ := front h
  obtain ⟨_,e,f,_⟩ := frontData p
  obtain ⟨l,r,w⟩ := perpendicular p
  have m : Entry D p (dst (leftArm p)) :=
    makesEntry _ _ a b ⟨leftArm p,rfl,rfl⟩ e (nearSwap (frontData p).1) l.symm f
  obtain ⟨y,o⟩ := existsHalf d i j m
  have a₁ : dst (leftArm p) ∈ componentOff D p y := by
    apply (u.site d ((faceVertices p _).1.mpr (.inr (.inr (.inl (leftSite p)))))).2 p y o |>.resolve_left
    exact fun t => t.elim (ends (leftArm p)) l.symm
  have b₁ : dst (rightArm p) ∈ componentOff D p y := by
    apply (v.site d ((faceVertices p _).2.mpr (.inr (.inr (.inl (rightSite p)))))).2 p y o |>.resolve_left
    exact fun t => t.elim (ends (rightArm p)) r.symm
  obtain ⟨l,g,c,d⟩ := closeArms (a:=leftArm p) (b:=rightArm p) (o.connected d.nd)
    (fun _ m => (o.member d.nd m).1) i rfl rfl a₁ b₁
  have ns : src p ∉ componentOff D p y := fun t => (o.member (by assumption) t).2 (.inl rfl)
  have nt : dst p ∉ componentOff D p y := fun t => (o.member (by assumption) t).2 (.inr rfl)
  have e : src p ≠ dst (leftArm p) := ends (leftArm p)
  have f : src p ≠ dst (rightArm p) := ends (rightArm p)
  obtain ⟨u,v,_⟩ := perpendicular p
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
#print axioms mainPair
end Torque.Spine
