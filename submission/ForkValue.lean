import Spectators
namespace Torque
variable {D : List Site} {s : Bits} {o : Site} {p q r : Hop}

theorem pullList {L D : List Site} (nd : L.Nodup) (sub : L ⊆ D) :
    ∃ W, D.Perm (L ++ W) := by
  induction L generalizing D with
  | nil => exact ⟨D, List.Perm.refl _⟩
  | cons a l ih =>
    have t := List.perm_cons_erase (sub (List.mem_cons_self ..))
    have h : l ⊆ D.erase a := by
      intro x i
      have u := t.mem_iff.mp (sub (List.mem_cons_of_mem a i))
      exact (List.mem_cons.mp u).resolve_left (fun e => (List.nodup_cons.mp nd).1 (e ▸ i))
    obtain ⟨W,m⟩ := ih (List.nodup_cons.mp nd).2 h
    exact ⟨W,t.trans (m.cons _)⟩

theorem Fork.accessible (h : Fork (disk D) o p q r) (nd : D.Nodup)
    (bal : Balanced D) (conn : Connected (disk D)) :
    ∃ s, Reach (disk D) s ∧ Route (disk D) s s (exchange p q r) := by
  have j : [o,dst p,dst q,dst r].Nodup := by
    simp [h.a.ne,h.b.ne,h.c.ne,h.ab,h.bc,h.ca.symm]
  have u : [o,dst p,dst q,dst r] ⊆ D := by
    intro x i
    simp at i
    rcases i with rfl|rfl|rfl|rfl
    · exact h.a.start
    · exact h.a.tip
    · exact h.b.tip
    exact h.c.tip
  obtain ⟨W,m⟩ := pullList j u
  let n := (D.filter color).length - 2
  have z := m.length_eq
  simp at z
  have size := halfSize bal
  have perm : D.Perm ((o::dst p::W.take n) ++ (dst q::dst r::W.drop n)) := by
    have t : ([dst q,dst r] ++ W).Perm (W.take n ++ ([dst q,dst r] ++ W.drop n)) := by
      rw [← List.append_assoc]
      have b := (List.perm_append_comm (l₁:=[dst q,dst r]) (l₂:=W.take n)).append_right (W.drop n)
      rw [List.append_assoc,List.take_append_drop] at b;exact b
    exact m.trans ((t.cons _).cons _)
  obtain ⟨s,k,a,b⟩ := splitPlace nd conn perm (by simp [n];omega)
  exact ⟨s,k,exchangeRoute h (a _ (by simp)) (a _ (by simp)) (b _ (by simp)) (b _ (by simp))⟩

theorem Fork.nonzero (h : Fork (disk D) o p q r) (nd : D.Nodup)
    (u : Reach (disk D) s) (v : Route (disk D) s s (exchange p q r)) :
    path (weight D) s (exchange p q r) ≠ 0 := by
  obtain ⟨l,z⟩ := u
  have j := (z.app v).app z.back
  have k := fieldLoop nd (show Loop (disk D) _ from
    ⟨j.valid,by rw [j.ends];exact fun _ _ => rfl⟩)
  have e := closeValue (fieldLaws nd) z v
  change path (weight D) color ((l++exchange p q r)++retrace l) = _ at e
  have a : (retrace l).reverse = retrace (l.reverse) := by simp [retrace,List.map_reverse]
  rw [e,List.reverse_append,List.reverse_append,a,conjugate] at k
  have c : cross (exchange p q r).reverse l.reverse = 0 := by
    simp only [exchange,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,
      cross,revAg];omega
  have m := turnSix h
  omega
#print axioms Fork.nonzero
end Torque
