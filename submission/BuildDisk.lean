import Restore
namespace Torque.Prune

theorem smallBoard {D : List Site} (nd : D.Nodup) (h : Connected (disk D))
    (m : ∃ x, x ∈ D) (k : D.length < 3) : Assembly D := by
  cases D with
  | nil => simp at m
  | cons x L =>
    cases L with
    | nil => exact .point x
    | cons y L =>
      cases L with
      | cons => simp at k;omega
      | nil =>
        have n := (List.nodup_cons.mp nd).1
        obtain ⟨q,a,_⟩ := firstArm (o:=y) (x:=x) h (by simp) (by simp)
          (fun e => n (by simp [e]))
        have j : dst q = x := (List.mem_cons.mp (show dst q ∈ [x,y] from a.tip)).resolve_right
          (fun t => a.ne (List.mem_singleton.mp t).symm)
        have z : Connected (disk []) := by intro P f v i; simp [disk] at i
        have c : Closes [src q] q := fun _ u w => Or.inl (byEnds (List.mem_singleton.mp u) w)
        have r := Assembly.join (p:=q) (D:=[]) (.point _) (by simp) (by simp [(ends q).symm]) z c
        rwa [a.root,j] at r

theorem build {D : List Site} (nd : D.Nodup) (h : Firm (disk D)) (m : ∃ x, x ∈ D) :
    Assembly D := by
  by_cases k : D.length < 3
  · exact smallBoard nd h.conn m k
  obtain ⟨S,e,o,g⟩ := firstPocket m
  obtain ⟨x,u,r⟩ := o.extreme
  obtain ⟨y,z,c,a⟩ := cornerOfPeak nd h (by omega) (o.inside u) r
  have i : x ∈ D := a.i
  have n := (List.nodup_cons.mp (nd.perm (List.perm_cons_erase i))).2
  have d : (D.erase x).length < D.length := by
    have f := (List.perm_cons_erase i).length_eq
    rw [List.length_cons] at f;omega
  have two {v w} (b : Corner (disk D) x v w c) (tip : Tip (disk D) x v c)
      (rec : ∀ E : List Site, E.length < D.length → E.Nodup → Firm (disk E) →
        (∃ t, t ∈ E) → Assembly E) : Assembly D := by
    have t := b.double h tip
    rw [cut_disk nd,cut_disk n] at t
    have f := (eraseIff nd).mpr (show v ∈ D ∧ v ≠ x from ⟨b.j,(nearNe b.xy).symm⟩)
    have j := List.perm_cons_erase f
    apply restoreDouble nd h b tip
    apply rec _ _ (List.nodup_cons.mp (n.perm j)).2 t
    · exact ⟨c,(eraseIff n).mpr ⟨(eraseIff nd).mpr ⟨a.l,a.xc.symm⟩,(nearNe b.yc).symm⟩⟩
    have z' := j.length_eq
    rw [List.length_cons] at z'
    omega
  rcases pruneChoice o g u a h with f|t|t
  · rw [cut_disk nd] at f
    exact restoreCorner nd h a (build n f ⟨y,(eraseIff nd).mpr ⟨a.j,(nearNe a.xy).symm⟩⟩)
  · exact two a t (fun _ _ nn hh mm => build nn hh mm)
  exact two a.swap t (fun _ _ nn hh mm => build nn hh mm)
termination_by D.length
decreasing_by all_goals assumption

end Torque.Prune
namespace Torque
theorem Clear.order {D : List Site} (z : Clear D) : Assembly D := by
  obtain ⟨o,_,_,_,k⟩ := z.nt
  apply Prune.build z.nd _ ⟨o,k.a.start⟩
  refine ⟨z.conn,?_,z.solid⟩
  intro v
  rw [Prune.cut_disk z.nd]
  by_cases t : v ∈ D
  · exact z.nn.deleteOne z.nd z.conn z.nt t
  rw [List.erase_of_not_mem t]
  exact z.conn

theorem Clear.reduce {D : List Site} (z : Clear D) :
    Complete z.nd ↔ ∃ a : Motion (disk D), twistHom z.nd a = -1 ∧ Central a ∧
      RimCyclic (disk D) (detector (disk D)) a :=
  z.order.rimTest z.nd
#print axioms Prune.build
#print axioms Clear.reduce
end Torque
