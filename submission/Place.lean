import Sides
namespace Torque
variable {D L R A C : List Site} {e : Hop} {x y : Site}

theorem splitPlace (nd : D.Nodup) (conn : Connected (disk D))
    (m : D.Perm (L ++ R)) (n : L.length = (D.filter color).length) :
    ∃ s, Reach (disk D) s ∧ Uniform L true s ∧ Uniform R false s := by
  let s := fun x => if x ∈ D then decide (x ∈ L) else color x
  have l : Uniform L true s := by
    intro x i
    have t := m.mem_iff.mpr (List.mem_append_left R i)
    simp [s,t,i]
  have r : Uniform R false s := by
    intro x i
    have t := m.mem_iff.mpr (List.mem_append_right L i)
    have b : x ∉ L := fun h => (List.nodup_append.mp (nd.perm m)).2.2 x h x i rfl
    simp [s,t,b]
  have num : (D.filter color).length = (D.filter s).length := by
    rw [(m.filter s).length_eq,List.filter_append,← n]
    have h : L.filter s = L := List.filter_eq_self.mpr l
    have k : R.filter s = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro v j
      obtain ⟨a,b⟩ := List.mem_filter.mp j
      rw [r _ a] at b;contradiction
    rw [h,k,List.append_nil]
  obtain ⟨p,h,_⟩ := diameter nd conn num (by intro v i;simp [s,i])
  exact ⟨s,⟨p,h⟩,l,r⟩

theorem halfSize (bal : Balanced D) : D.length = 2 * (D.filter color).length := by
  unfold Balanced at bal
  have z : ∀ U : List Site, U.length = (U.filter color).length + (U.filter (fun v => !color v)).length := by
    intro U
    induction U with
    | nil => rfl
    | cons x l ih => cases a : color x <;> simp [a] <;> omega
  specialize z D
  omega

theorem arrange (nd : D.Nodup) (bal : Balanced D) (conn : Connected (disk D))
    (m : D.Perm (src e :: dst e :: (A ++ C ++ R)))
    (a : A.length < (D.filter color).length) (c : C.length < (D.filter color).length) :
    ∃ s, Reach (disk D) s ∧ live (disk D) s e ∧ Uniform A true s ∧ Uniform C false s := by
  let n := (D.filter color).length - 1 - A.length
  have len := m.length_eq
  simp only [List.length_cons,List.length_append] at len
  have z := halfSize bal
  have bound : n ≤ R.length := by unfold n;omega
  have e1 : D.Perm ((src e :: (A ++ R.take n)) ++ (dst e :: (C ++ R.drop n))) := by
    have u : (A ++ C ++ R).Perm ((A ++ R.take n) ++ (C ++ R.drop n)) := by
      rw [List.append_assoc,List.append_assoc,← List.append_assoc (R.take n)]
      apply List.Perm.append_left
      have j := (List.perm_append_comm (l₁:=C) (l₂:=R.take n)).append_right (R.drop n)
      rw [List.append_assoc,List.take_append_drop] at j
      exact j
    apply m.trans
    rw [List.cons_append]
    apply List.Perm.cons
    exact (u.cons _).trans List.perm_middle.symm
  obtain ⟨s,h,k,l⟩ := splitPlace nd conn e1 (by
    rw [List.length_cons,List.length_append,List.length_take,Nat.min_eq_left bound]
    unfold n;omega)
  have i : src e ∈ D := m.mem_iff.mpr (by simp)
  have j : dst e ∈ D := m.mem_iff.mpr (by simp)
  exact ⟨s,h,⟨i,j,k _ (by simp),l _ (by simp)⟩,
    fun x v => k _ (by simp [v]),fun x v => l _ (by simp [v])⟩
#print axioms arrange
end Torque
