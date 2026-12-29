import BuildDisk
namespace Torque.Prune
variable {D V : List Site} {x y z o : Site} {p : Hop} {P : Site → Prop}

open scoped Classical in
noncomputable def wing (D : List Site) (o x : Site) :=
  D.filter (fun v => decide (v ≠ o ∧ Joined D o x v))

theorem inWing : y ∈ wing D o x ↔ y ∈ D ∧ y ≠ o ∧ Joined D o x y := by
  simp [wing]

theorem startWing (i : x ∈ D) (n : x ≠ o) : x ∈ wing D o x :=
  inWing.mpr ⟨i,n,.here⟩

theorem wingSub (D o x) : wing D o x ⊆ D := fun _ i => (inWing.mp i).1
theorem wingND (nd : D.Nodup) (o x) : (wing D o x).Nodup := nd.filter _

theorem nextWing (i : y ∈ wing D o x) (j : z ∈ D) (n : z ≠ o)
    (e : adjacentTo y z) : z ∈ wing D o x := by
  obtain ⟨a,b,c⟩ := inWing.mp i
  obtain ⟨q,rfl,rfl⟩ := e
  exact inWing.mpr ⟨j,n,.next c a j (by simp [hit,b,n])⟩

theorem joinedStays (path : Joined D o x y)
    (init : x ∈ V) (closed : ∀ v ∈ V, ∀ w ∈ D, w ≠ o → adjacentTo v w → w ∈ V) :
    y ∈ V := by
  induction path with
  | here => exact init
  | @next e _ _ i a ih => exact closed _ ih _ i (fun d => a (.inr d)) ⟨e,rfl,rfl⟩

theorem wingConnected (D : List Site) (o x : Site) : Connected (disk (wing D o x)) := by
  apply connIff.mpr
  intro Q k
  have t (v) (m : v ∈ wing D o x) : Q x ↔ Q v := by
    have a := (inWing.mp m).2.2
    clear m
    induction a with
    | here => rfl
    | @next e w j l d ih =>
      have u := inWing.mpr (show src e ∈ D ∧ src e ≠ o ∧ Joined D o x (src e) from
        ⟨j,fun r => d (.inl r),w⟩)
      exact ih.trans (k u (nextWing u l (fun r => d (.inr r)) ⟨e,rfl,rfl⟩) ⟨e,rfl,rfl⟩)
  exact fun _ j _ l => (t _ j).symm.trans (t _ l)

theorem little (nd : D.Nodup) (bal : Balanced D) (a : o ∈ D)
    (e : ¬ Joined D o x y) :
    (wing D o x).length ≤ (D.filter color).length ∨
    (wing D o y).length ≤ (D.filter color).length := by
  have z : (o :: (wing D o x ++ wing D o y)).Nodup := by
    refine List.nodup_cons.mpr ⟨by simp [inWing],List.nodup_append.mpr
      ⟨wingND nd _ _,wingND nd _ _,?_⟩⟩
    intro v i w j h
    subst w
    exact e ((inWing.mp i).2.2.trans (inWing.mp j).2.2.symm)
  have t := List.Nodup.length_le_of_subset z (List.cons_subset.mpr
    ⟨a,List.append_subset.mpr ⟨wingSub D _ _,wingSub D _ _⟩⟩)
  rw [List.length_cons,List.length_append] at t
  have := halfSize bal
  omega
#print axioms little
end Torque.Prune
