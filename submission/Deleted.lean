import TwoLeaves
namespace Torque
variable {D : List Site} {o w x y z : Site} {p q r : Hop}

/-- Connectivity by grid paths in the deletion of one vertex.
Only vertices distinct from the deleted one are used below. -/
inductive Joined (D : List Site) (o : Site) (x : Site) : Site → Prop where
  | here : Joined D o x x
  | next {f : Hop} : Joined D o x (src f) → src f ∈ D → dst f ∈ D → ¬hit f o →
      Joined D o x (dst f)

theorem Joined.trans (a : Joined D o x y) (b : Joined D o y z) : Joined D o x z := by
  induction b with
  | here => exact a
  | next _ h i j ih => exact .next ih h i j

theorem Joined.symm (a : Joined D o x y) : Joined D o y x := by
  induction a with
  | here => exact .here
  | @next f _ h i j ih =>
    have e : Joined D o (dst f) (dst (rev f)) :=
      .next .here i (by rwa [revDst]) (fun k => j ((hitRev _ _).mp k))
    rw [revDst] at e
    exact e.trans ih

theorem firstArm (c : Connected (disk D)) (m : o ∈ D) (j : x ∈ D) (e : x ≠ o) :
    ∃ p, Arm (disk D) o p ∧ Joined D o (dst p) x := by
  let U := fun y => y=o ∨ ∃ p, Arm (disk D) o p ∧ Joined D o (dst p) y
  have z : ∀ f, src f ∈ D → dst f ∈ D → U (src f) → U (dst f) := by
    intro f h i k
    by_cases v : dst f = o
    · exact Or.inl v
    by_cases w : src f = o
    · exact Or.inr ⟨f,⟨w,m,i⟩,.here⟩
    obtain ⟨p,b,l⟩ := k.resolve_left w
    exact Or.inr ⟨p,b,.next l h i (by simp [hit,w,v])⟩
  exact (c U z o m (Or.inl rfl) x j).resolve_left e

open scoped Classical in
noncomputable def branchBit (D : List Site) (o x y : Site) : ℤ :=
  if y ≠ o ∧ Joined D o x y then 1 else 0

theorem bitCut (D o x) : cutAt D o (branchBit D o x) := by
  intro p a b h
  have i : src p ≠ o := fun e => h (Or.inl e)
  have j : dst p ≠ o := fun e => h (Or.inr e)
  have l : Joined D o (src p) (dst p) := .next .here a b h
  have k : Joined D o x (src p) ↔ Joined D o x (dst p) :=
    ⟨fun z => z.trans l,fun z => z.trans l.symm⟩
  have same : branchBit D o x (src p) = branchBit D o x (dst p) := by
    unfold branchBit
    by_cases w : Joined D o x (src p)
    · rw [ite_eq_left ⟨i,w⟩, ite_eq_left ⟨j,k.mp w⟩]
    rw [ite_eq_right (fun v => w v.2), ite_eq_right (fun v => w (k.mpr v.2))]
  unfold slope
  rw [same, sub_self]

theorem bitsExclusive (m : ¬ Joined D o x y) (h : src p ∈ D) (i : dst p ∈ D) :
    slope (branchBit D o x) p = 0 ∨ slope (branchBit D o y) p = 0 := by
  have e (w) : branchBit D o x w = 0 ∨ branchBit D o y w = 0 := by
    by_cases u : Joined D o x w
    · have z : ¬Joined D o y w := fun z => m (u.trans z.symm)
      exact Or.inr (by simp [branchBit,z])
    exact Or.inl (by simp [branchBit,u])
  by_cases l : hit p o
  · rcases l with a|a
    · simpa [slope,a,show branchBit D o x o = 0 by simp [branchBit],
        show branchBit D o y o = 0 by simp [branchBit]] using e (dst p)
    simpa [slope,a,show branchBit D o x o = 0 by simp [branchBit],
        show branchBit D o y o = 0 by simp [branchBit]] using e (src p)
  exact Or.inl (bitCut D o x p h i l)

structure Three (D : List Site) (o : Site) (p q r : Hop) : Prop where
  a : Arm (disk D) o p
  b : Arm (disk D) o q
  c : Arm (disk D) o r
  ab : ¬Joined D o (dst p) (dst q)
  bc : ¬Joined D o (dst q) (dst r)
  ca : ¬Joined D o (dst r) (dst p)

theorem separated {x y} (h : ¬Joined D o x y) : x ≠ y := by
  rintro rfl;exact h .here

theorem Three.rotate (h : Three D o p q r) : Three D o q r p :=
  ⟨h.b,h.c,h.a,h.bc,h.ca,h.ab⟩

theorem Three.branch (h : Three D o p q r) :
    Branch D o p q r (branchBit D o (dst p)) (branchBit D o (dst q)) := by
  have a : ¬ Joined D o (dst p) (dst r) := fun j => h.ca j.symm
  have b : ¬ Joined D o (dst q) (dst p) := fun j => h.ab j.symm
  refine ⟨⟨h.a,h.b,h.c,separated h.ab,separated h.bc,separated h.ca⟩,bitCut _ _ _,bitCut _ _ _,
    fun _ i j => bitsExclusive h.ab i j,?_,?_,?_,?_,?_,?_⟩ <;>
    simp [slope,branchBit,h.a.root,h.b.root,h.c.root,h.a.ne.symm,h.b.ne.symm,h.c.ne.symm,
      Joined.here,h.ab,h.bc,a,b]

#print axioms Three.branch
end Torque
