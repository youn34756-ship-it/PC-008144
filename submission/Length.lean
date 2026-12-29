import ShortLoops
namespace Torque
variable {B : Board} {D : List Site} {l : List Hop}
theorem potentialBound (p : Hop) (x : Site) : (pot p x).natAbs ≤ 1 := by
  obtain ⟨u,v,d⟩ := p
  cases d <;> simp only [pot,dy,side,atRow] <;> split_ifs <;> omega

theorem rowBound (p : Hop) (s : List Site) : (mass (pot p) s).natAbs ≤ s.length := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons x s ih =>
    rw [mass,List.length_cons]
    have := potentialBound p x
    omega

theorem pathBound (D : List Site) (s : Bits) (l : List Hop) :
    (path (weight D) s l).natAbs ≤ l.length * (2 * D.length) := by
  induction l generalizing s with
  | nil => simp [path]
  | cons p r ih =>
    have g := ih (step s p)
    have a := Nat.le_trans (rowBound p _) (List.length_filter_le color D)
    have b := Nat.le_trans (rowBound p _) (List.length_filter_le s D)
    rw [path,weight,List.length_cons,Nat.succ_mul];omega

theorem homBound (nd : D.Nodup) (a : Route (disk D) color color l) :
    (twistHom nd (cl a)).natAbs ≤ l.length * D.length := by
  change (path (weight D) color l / 2).natAbs ≤ _
  have h := pathBound D color l
  rw [Nat.mul_left_comm] at h
  omega

theorem inverseClass (a : Route B color color l) : cl a.back = -cl a := rfl
theorem multiples (a : Route B color color l) (z : Int) :
    ∃ r, ∃ b : Route B color color r, cl b = z • cl a ∧ r.length = z.natAbs * l.length := by
  have aux {m} (v : Route B color color m) (n : Nat) :
      ∃ r, ∃ b : Route B color color r, cl b = (n:Int) • cl v ∧ r.length = n*m.length := by
    induction n with
    | zero => exact ⟨[],.nil _ _,by simp;rfl,by simp⟩
    | succ n ih =>
      obtain ⟨_,b,e,h⟩ := ih
      exact ⟨_,b.app v,by rw [← clAdd b v,e,Int.natCast_succ,add_zsmul,one_zsmul],
        by rw [List.length_append,h,Nat.succ_mul]⟩
  by_cases u : 0 ≤ z
  · obtain ⟨r,b,e,w⟩ := aux a z.natAbs
    rw [Int.natAbs_of_nonneg u] at e
    exact ⟨r,b,e,w⟩
  · obtain ⟨r,b,e,w⟩ := aux a.back z.natAbs
    have h : (z.natAbs:Int) = -z := by omega
    rw [h,inverseClass a,neg_zsmul,zsmul_neg,neg_neg] at e
    rw [backLength] at w
    exact ⟨r,b,e,w⟩

theorem padHeight (n) : (pads n).length = 2*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pads,ih];omega

theorem fixedRepresentative (a : Route B color color l) {n} (h : l.length ≤ n) :
    ∃ L, ∃ b : Cylinder B L, element b = cl a ∧ L.length = 2*n := by
  have len (l : List Hop) : (schedule l).length = 2*l.length := by
    induction l with
    | nil => rfl
    | cons p t ih =>
      cases c : color (src p) <;> simp [schedule,c,ih] <;> omega
  let m := n-l.length
  have j := (Run.sched a).app (Run.pad B color true m)
  refine ⟨_,j.cylinder,?_,?_⟩
  · apply clEq.mpr
    rw [List.flatten_append,padsFlat,List.append_nil,(timetable l).1];exact .same a
  · rw [List.length_append,padHeight,len];unfold m;omega
#print axioms fixedRepresentative
end Torque
