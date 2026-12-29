import SpineGuard
namespace Torque.Spine
open Prune
variable {D E F : List Site} {o w x y z : Site} {p q r t : Hop}
variable {a b c f g : Site} {P : Site → Prop}
variable {base : Patch.Faces}
open PairMoves

def profile (D : List Site) (v : Site) := fun p x => Guard D p x ∧ v ∉ componentOff D p x
theorem hasProfile (D : List Site) (v : Site) : ∃ u, profile D u = profile D v := ⟨v,rfl⟩
noncomputable def tag (D : List Site) (v : Site) := (hasProfile D v).choose

theorem labels (d : Passed D) : Outer.Labels (disk D) (Hub D) (tag D) := by
  intro p i j a b
  have off (v) (l : ¬Hub D v) (q y) (m : Guard D q y) : ¬hit q v :=
    fun k => l (k.elim (fun e => e ▸ m.1) (fun e => e ▸ m.2.1))
  have eq : profile D (src p) = profile D (dst p) := by
    funext q y;apply propext
    constructor
    · rintro ⟨m,n⟩
      exact ⟨m,fun k => n (m.2.2.step d.nd k i (off _ a q y m) (nearSwap ⟨p,rfl,rfl⟩))⟩
    rintro ⟨m,n⟩
    exact ⟨m,fun k => n (m.2.2.step d.nd k j (off _ b q y m) ⟨p,rfl,rfl⟩)⟩
  unfold tag
  have r (a b : Hop → Site → Prop) (h : a=b) (i : ∃ x, profile D x = a) (j : ∃ x, profile D x = b) :
      i.choose = j.choose := by subst b;rfl
  exact r _ _ eq _ _

theorem bounded (d : Passed D) (cn : Connected (disk D)) (nt : NontrivialBase (disk D)) :
    Outer.Bounded D (Hub D) (tag D) := by
  intro i
  by_cases m : ∃ q x, profile D i q x
  · obtain ⟨q,x,g,n⟩ := m
    refine ⟨q,g.large d,?_⟩
    rintro y k ⟨p,⟨u,l,t⟩,rfl⟩
    have a : profile D i = profile D (src p) := by
      rw [← t];exact (hasProfile D _).choose_spec
    have v : profile D (src p) q x := a ▸ (show profile D i q x from ⟨g,n⟩)
    rcases (k.core d).2 q x g.2.2 with r|r
    · exact r
    exact False.elim (v.2 (g.2.2.step d.nd r u
      (fun a => l (a.elim (fun e => e ▸ g.1) (fun e => e ▸ g.2.1))) (nearSwap ⟨p,rfl,rfl⟩)))
  obtain ⟨f,c⟩ := centreExists d nt
  obtain ⟨_,_,h,_⟩ := guardAt d cn (show Hub D f from ⟨_,c,.inl rfl⟩)
  refine ⟨_,h.large d,?_⟩
  rintro y k ⟨p,⟨u,l,t⟩,rfl⟩
  obtain ⟨r,x,g,n⟩ := screened d cn nt (p:=rev p) k (by simpa using u) (by simpa using l)
  rw [revDst] at n
  have a : profile D i = profile D (src p) := by
    rw [← t];exact (hasProfile D _).choose_spec
  exact False.elim (m ⟨r,x,a.symm ▸ (show profile D (src p) r x from ⟨g,n⟩)⟩)

theorem cluster (d : Passed D) (cn : Connected (disk D)) (nt : NontrivialBase (disk D))
    (w : CentralWindow D o) : Nonempty (Mask.ClusterData D o) ∧ Patch.Exhausts D (Mask.Home D o) := by
  refine ⟨⟨⟨w.main d,edgeCover d cn w,tag D,?_,?_⟩⟩,
    exhausted d cn nt (fun _ => centralHome d cn w)⟩
  · rw [hubEq d cn w];exact labels d
  rw [hubEq d cn w];exact bounded d cn nt
#print axioms cluster
end Torque.Spine
