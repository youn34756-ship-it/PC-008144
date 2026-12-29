import Trim
namespace Torque.Prune
variable {D E : List Site} {x y z w : Site}

theorem Leaf.lone (a : Leaf E x y) (h : Joined E y x z) : z=x := by
  induction h with
  | here => rfl
  | @next e _ _ v d ih => exact False.elim (d (.inr (a.only _ v ⟨e,ih,rfl⟩)))

theorem Trim.anchor (d : Passed D) (t : Trim D E) (a : Leaf E x y) :
    Connected (cut (cut (disk E) x) y) := by
  have join (z w) (i : z ∈ E.erase x) (j : w ∈ E.erase x) (r : z ≠ y) (s : w ≠ y) :
      Joined (E.erase x) y z w := by
    have l := (eraseIff t.nd).mp i
    have k := (eraseIff t.nd).mp j
    have g : Joined D y z w := by
      by_contra no
      have f : ThreeComponents D y :=
        ⟨t.sub a.j,x,t.sub a.i,z,t.sub l.1,w,t.sub k.1,nearNe a.edge,r,s,
          fun e => l.2 (a.lone (t.trace _ a.j _ a.i _ l.1 e)),no,
          fun e => k.2 (a.lone (t.trace _ a.j _ a.i _ k.1 e.symm))⟩
      exact d.no (.fork f)
    have u := a.squeeze t.nd l.2 (t.trace _ a.j _ l.1 _ k.1 g)
    rwa [ite_eq_right k.2] at u
  rw [cut_disk t.nd]
  exact viaJoined (fun z i w j => join z w i j)

theorem Trim.restoreLeaf (d : Passed D) (t : Trim D E) (a : Leaf E x y)
    (b : Assembly (E.erase x)) : Assembly E := by
  obtain ⟨p,i,j⟩ := nearSwap a.edge
  apply restore t.nd a.i a.j b (t.anchor d a) i j
  intro q m n
  have r := a.only _ (List.mem_of_mem_erase m) (nearSwap ⟨q,rfl,n.trans j⟩)
  exact Or.inl (byEnds (r.trans i.symm) n)

theorem buildTrim (d : Passed D) {E : List Site} (t : Trim D E) (m : ∃ v, v ∈ E) :
    Assembly E := by
  by_cases j : E.length < 3
  · exact smallBoard t.nd t.conn m j
  by_cases h : ∃ x ∈ E, EndSite E x
  · obtain ⟨v,i,e⟩ := h
    obtain ⟨w,a⟩ := pickLeaf t.conn i e (by omega) t.nd
    have l := (List.perm_cons_erase i).length_eq
    rw [List.length_cons] at l
    exact t.restoreLeaf d a (buildTrim d (t.remove a) ⟨w,
      (eraseIff t.nd).mpr ⟨a.j,(nearNe a.edge).symm⟩⟩)
  exact build t.nd (t.firm d (fun x i e => h ⟨x,i,e⟩)) m
termination_by E.length
decreasing_by
  simp only [List.length_cons] at *
  omega

theorem Passed.buildAll (d : Passed D) (conn : Connected (disk D)) (m : ∃ x, x ∈ D) :
    Assembly D :=
  buildTrim d ⟨d.nd,fun _ i => i,conn,d.solid,fun _ _ _ _ _ _ j => j⟩ m

/-- The global order hypothesis disappears for all boards passing the exclusions. -/
theorem diskCriterion (nd : D.Nodup) (bal : Balanced D) (conn : Connected (disk D))
    (sol : Solid D) (m : ∃ x, x ∈ D) :
    Complete nd ↔ ¬Obstructed D ∧ ∃ a : Motion (disk D), twistHom nd a = -1 ∧ Central a ∧
      RimCyclic (disk D) (detector (disk D)) a := by
  have criterion (no : ¬Obstructed D) :=
    (Passed.buildAll (D:=D) ⟨nd,sol,bal,no⟩ conn m).rimTest nd
  constructor
  · intro h
    have no : ¬Obstructed D := fun k => k.fails nd bal conn h
    exact ⟨no,(criterion no).mp h⟩
  rintro ⟨no,g⟩
  exact (criterion no).mpr g

#print axioms Passed.buildAll
#print axioms diskCriterion
end Torque.Prune
