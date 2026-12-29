import WingGate
namespace Torque.Prune
variable {D E : List Site} {o x y z : Site}

structure Passed (D : List Site) : Prop where
  nd : D.Nodup
  solid : Solid D
  bal : Balanced D
  no : ¬Obstructed D

theorem Passed.one (d : Passed D) (i : o ∈ D) (j : x ∈ D) (h : adjacentTo o x)
    (m : (wing D o x).length ≤ (D.filter color).length)
    (n : y ∈ wing D o x) (a : adjacentTo o y) : y = x := by
  obtain ⟨p,rfl,rfl⟩ := h
  obtain ⟨q,f,rfl⟩ := a
  by_contra b
  exact d.no (.neck (q:=p) ⟨i,j,armEntry d.solid i j f n b,
    fun _ v => (visiblePart d.nd i j v).trans_le m⟩)

theorem Passed.retreat (d : Passed D) (i : o ∈ D) (j : x ∈ D) (h : adjacentTo o x)
    (m : (wing D o x).length ≤ (D.filter color).length)
    (k : y ∈ D) (a : adjacentTo x y) (b : y ≠ o) :
    (wing D x y).length < (wing D o x).length := by
  have sub : wing D x y ⊆ wing D o x := by
    intro v g
    have e := wingND d.nd o x
    refine List.mem_of_mem_erase (show v ∈ (wing D o x).erase x from ?_)
    apply joinedStays (inWing.mp g).2.2 ((eraseIff e).mpr
      ⟨nextWing (startWing j (nearNe h).symm) k b a,(nearNe a).symm⟩)
    intro z u t l n r
    obtain ⟨uz,zn⟩ := (eraseIff e).mp u
    apply (eraseIff e).mpr
    refine ⟨nextWing uz l ?_ r,n⟩
    intro eq
    subst t
    exact zn (d.one i j h m uz (nearSwap r))
  have nd := List.nodup_cons.mpr (And.intro
    (show x ∉ wing D x y from fun t => (inWing.mp t).2.1 rfl) (wingND d.nd x y))
  exact List.Nodup.length_le_of_subset nd (List.cons_subset.mpr ⟨startWing j (nearNe h).symm,sub⟩)

theorem Passed.large (d : Passed D) (sub : E ⊆ D) (reg : ∀ x ∈ E, ¬ EndSite E x)
    {o x : Site} (i : o ∈ E) (j : x ∈ E) (h : adjacentTo o x) :
    (D.filter color).length < (wing D o x).length := by
  by_contra! m
  have more : ∃ y ∈ E, adjacentTo x y ∧ y ≠ o := by
    by_contra z
    apply reg x j
    intro p q a b
    have same {e} (k : Arm (disk E) x e) : dst e = o := by
      by_contra w
      exact z ⟨_,k.tip,⟨_,k.root,rfl⟩,w⟩
    exact (same a).trans (same b).symm
  obtain ⟨y,k,a,b⟩ := more
  have f := d.retreat (sub i) (sub j) h m (sub k) a b
  exact (f.trans_le m).not_ge (d.large sub reg j k a).le
termination_by (wing D o x).length

theorem Passed.united (d : Passed D) (sub : E ⊆ D) (reg : ∀ x ∈ E, ¬ EndSite E x)
    (conn : Connected (disk E)) (i : o ∈ E) (j : x ∈ E) (k : y ∈ E)
    (r : x ≠ o) (s : y ≠ o) : Joined D o x y := by
  obtain ⟨p,a,l⟩ := firstArm conn i j r
  obtain ⟨q,b,g⟩ := firstArm conn i k s
  have lift {u v} (w : Joined E o u v) : Joined D o u v := by
    induction w with
    | here => exact .here
    | next _ f t e ih => exact .next ih (sub f) (sub t) e
  apply (lift l).symm.trans
  refine Joined.trans ?_ (lift g)
  by_contra n
  rcases little d.nd d.bal (sub i) n with m|m
  · exact m.not_gt (d.large sub reg i a.tip ⟨p,a.root,rfl⟩)
  exact m.not_gt (d.large sub reg i b.tip ⟨q,b.root,rfl⟩)
#print axioms Passed.united
end Torque.Prune
