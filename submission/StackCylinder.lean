import Comparison
import Stack

namespace Torque

theorem oneStep {D : List Site} (nd : D.Nodup) {s p}
    (h : live (fun x => x ∈ D) s p) :
    ∃ a : List Site, (D.filter s).Perm (src p::a) ∧
      (D.filter (step s p)).Perm (dst p::a) ∧ dst p ∉ a := by
  have start := List.perm_cons_erase h.1
  have other := (List.mem_erase_of_ne (ends p).symm).mpr h.2.1
  let T := (D.erase (src p)).erase (dst p)
  have e : D.Perm (src p :: dst p :: T) :=
    start.trans ((List.perm_cons_erase other).cons _)
  have d := nd.perm e
  simp only [List.nodup_cons,List.mem_cons,not_or] at d
  have st : List.filter (step s p) T = T.filter s := by
    apply List.filter_congr
    intro v hv
    have f : ¬ hit p v := by
      rintro (rfl|rfl)
      · exact d.1.2 hv
      exact d.2.1 hv
    simp [step,f]
  refine ⟨T.filter s,?_,?_,?_⟩
  · simpa [h.2.2.1,h.2.2.2] using e.filter s
  · have a : step s p (src p) = false := by simp [step,hit,h.2.2.1]
    have b : step s p (dst p) = true := by simp [step,hit,h.2.2.2]
    simpa [a,b,st] using e.filter (step s p)
  · exact fun k => d.2.1 (List.mem_filter.mp k).1

theorem readWord {D : List Site} (nd : D.Nodup) {s l}
    (h : ready (fun x => x ∈ D) s l) {u r} (w : Walk u r (D.filter s)) :
    Walk u (l.reverse ++ r) (D.filter (go s l)) := by
  induction l generalizing s r with
  | nil => exact w
  | cons p t ih =>
    rw [ready] at h
    obtain ⟨a,take,put,empty⟩ := oneStep nd h.1
    have m := ih h.2 (Walk.hop p w take put empty)
    simpa only [go,List.foldl_cons,List.reverse_cons,List.append_assoc,List.singleton_append] using m

abbrev disk (D : List Site) : Board := fun v => v ∈ D

theorem traceCylinder {D : List Site} (nd : D.Nodup) {L}
    (h : Cylinder (disk D) L) :
    Walk (D.filter color) L.flatten.reverse (D.filter color) := by
  obtain ⟨a,b⟩ := flattenLoop h
  have t := readWord nd a (Walk.stop _)
  rw [List.append_nil,List.filter_congr (show ∀ x ∈ D, go color L.flatten x = color x from b)] at t
  exact t

def quarters (L : List (List Hop)) := score L.flatten.reverse

theorem stackCylinder {D : List Site} (nd : D.Nodup) {L R}
    (h : Cylinder (disk D) L) (k : Cylinder (disk D) R) :
    quarters (L ++ R) = quarters L + quarters R := by
  unfold quarters
  rw [List.flatten_append,List.reverse_append,stack (traceCylinder nd h) (traceCylinder nd k),
    Int.add_comm]

#print axioms stackCylinder
end Torque
