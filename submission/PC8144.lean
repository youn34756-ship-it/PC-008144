import SpineEnd
namespace Torque
variable {D A C : List Site} {e f r t p : Hop}

/-- The second distinguished edge of a twin certificate belongs to its displayed square. -/
theorem twinLocal (nd : D.Nodup) (b : Box e r t p) (sp : OuterSplit D A C e t)
    (m : Paired D A C e f) : Uses f e ∨ Uses f (rev t) ∨ Uses f r ∨ Uses f p := by
  have s := nd.perm sp
  have a : src e ∈ D := List.Perm.mem_iff sp |>.mpr (by simp)
  have u : dst e ∈ D := List.Perm.mem_iff sp |>.mpr (by simp)
  have i : dst (rev t) ∈ D := List.Perm.mem_iff sp |>.mpr (by simp)
  have j : src (rev t) ∈ D := List.Perm.mem_iff sp |>.mpr (by simp)
  have z : apart e (rev t) := fun x v w => b.opposite x v ((hitRev t _).mp w)
  have v := m e (rev t) r p a u j i z b.cross
  simp only [List.nodup_cons,List.mem_cons,List.mem_append,not_or] at s
  have k : curl e e (rev t) r p = 1 := by
    simp only [curl,direction,revSrc,revDst,b.left,b.start,← b.right,b.finish]
    split_ifs <;> grind
  have h : curl f e (rev t) r p ≠ 0 := by
    rcases v with ⟨l,_⟩|⟨_,g⟩
    · unfold Silent at l
      rw [k,revSrc] at l;grind
    omega
  by_contra! no
  have miss {q} (a : ¬Uses f q) : direction f q=0 := by
    rw [Uses,not_or] at a
    simp [direction,a.1,a.2]
  exact h (by simp [curl,miss no.1,miss no.2.1,miss no.2.2.1,miss no.2.2.2])

/-- Classification of balanced, solid grid disks by three finite obstruction tests. -/
theorem classification (nd : D.Nodup) (inh : ∃ x, x ∈ D) (bal : Balanced D)
    (cn : Connected (disk D)) (solid : Solid D) :
    Function.Bijective (twistHom nd) ↔ NontrivialBase (disk D) ∧ ¬Obstructed D := by
  constructor
  · intro h
    obtain ⟨x,i⟩ := inh
    exact ⟨(solid.required i nd bal cn h).1,fun v => v.fails nd bal cn h⟩
  rintro ⟨nt,no⟩
  exact (physicalTest nd).mpr (Spine.sufficesAll ⟨nd,solid,bal,no⟩ cn nt)

/-- The same criterion, stated directly with cylinder tilings and padded flips. -/
theorem classificationPhysical (nd : D.Nodup) (inh : ∃ x, x ∈ D) (bal : Balanced D)
    (cn : Connected (disk D)) (solid : Solid D) :
    ((∀ L R, Cylinder (disk D) L → Cylinder (disk D) R → twist L = twist R →
       Linked (disk D) L R) ∧ (∀ z : Int, ∃ L, Cylinder (disk D) L ∧ twist L = z))
      ↔ NontrivialBase (disk D) ∧ ¬Obstructed D :=
  (physicalTest nd).symm.trans (classification nd inh bal cn solid)

/-- On nontrivial boards the tests also classify the equal-height problem alone. -/
theorem classificationEqual (nd : D.Nodup) (bal : Balanced D) (cn : Connected (disk D))
    (solid : Solid D) (nt : NontrivialBase (disk D)) :
    (∀ L R, Cylinder (disk D) L → Cylinder (disk D) R → L.length = R.length →
      twist L = twist R → Linked (disk D) L R) ↔ ¬Obstructed D := by
  constructor
  · intro a m
    obtain ⟨L,R,i,j,l,r,e,h⟩ := m.tilings nd bal cn nt
    exact h (a L R i j (l.trans r.symm) e)
  intro no L R i j _ e
  exact (Spine.sufficesAll ⟨nd,solid,bal,no⟩ cn nt).1 L R i j e

#print axioms twinLocal
#print axioms classification
#print axioms classificationPhysical
#print axioms classificationEqual
#print axioms noNeckPhysical
end Torque
