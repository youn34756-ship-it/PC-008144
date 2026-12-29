import Relocate
namespace Torque
variable {s t u : Bits} {D : List Site} {l : List Hop}
theorem Route.count (nd : D.Nodup) (a : Route (disk D) s t l) :
    (D.filter s).length = (D.filter t).length := by
  induction l generalizing s with
  | nil => rw [show s=t from a.ends]
  | cons p r ih =>
    obtain ⟨x,y⟩ := cutRoute a
    obtain ⟨_,v,w,_⟩ := oneStep nd x
    exact v.length_eq.trans (w.length_eq.symm.trans (ih y))

theorem Route.outside {B : Board} (a : Route B s t l) (x) (h : ¬B x) : s x = t x := by
  induction l generalizing s with
  | nil => rw [show s=t from a.ends]
  | cons p r ih =>
    obtain ⟨v,w⟩ := cutRoute a
    have n : ¬hit p x := by
      rintro (e|e) <;> subst x
      · exact h v.1
      · exact h v.2.1
    rw [← ih w];simp [step,n]

theorem miss (q : (D.filter s).length = (D.filter t).length)
    (z : ∀ v, v ∉ D → s v = t v) (n : s ≠ t) :
    ∃ x ∈ D, s x = true ∧ t x = false := by
  by_contra h
  have l (x) (a : x ∈ D) (b : s x = true) : t x = true := by
    cases c : t x
    · exact False.elim (h ⟨x,a,b,c⟩)
    · rfl
  apply n;funext x
  by_cases m : x ∈ D
  · cases i : s x <;> cases j : t x
    · rfl
    · have e := strictCount l m i j;omega
    · have e := l _ m i;rw [j] at e;contradiction
    · rfl
  exact z _ m

def gap (D : List Site) (s t : Bits) := (D.filter (fun v => s v && !t v)).length
theorem reduceGap {x y : Site} (a : x ∈ D) (i : s x = true) (j : t x = false)
    (k : t y = true) (b : Shifted s u x y) : gap D u t < gap D s t := by
  apply strictCount _ a (by simp [b.1]) (by simp [i,j])
  intro v _ h
  by_cases p : v=x
  · subst v;simp [b.1] at h
  by_cases q : v=y
  · subst v;simp [k] at h
  rw [b.2.2 _ p q] at h;exact h

theorem connectBudget (nd : D.Nodup) (c : Connected (disk D)) {m}
    (q : (D.filter s).length = (D.filter t).length)
    (z : ∀ v, v ∉ D → s v = t v) (a : gap D s t ≤ m) :
    ∃ l, Route (disk D) s t l ∧ l.length ≤ m * D.length := by
  induction m generalizing s with
  | zero =>
    by_cases e : s=t
    · subst t;exact ⟨[],.nil _ _,by simp⟩
    obtain ⟨x,r,i,j⟩ := miss q z e
    have f : x ∈ D.filter (fun v => s v && !t v) := List.mem_filter.mpr ⟨r,by simp [i,j]⟩
    have u := List.length_pos_of_mem f
    unfold gap at a;omega
  | succ m ih =>
    by_cases e : s=t
    · subst t;exact ⟨[],.nil _ _,by simp⟩
    obtain ⟨x,r,i,j⟩ := miss q z e
    obtain ⟨y,w,f,g⟩ := miss q.symm (fun _ h => (z _ h).symm) (Ne.symm e)
    obtain ⟨u,l,h,k,b⟩ := relocate c r w s i g
    have v := reduceGap r i j f b
    obtain ⟨m',p,d⟩ := ih ((h.count nd).symm.trans q)
      (fun _ n => (h.outside _ n).symm.trans (z _ n)) (by omega)
    refine ⟨_,h.app p,?_⟩
    rw [List.length_append,Nat.succ_mul];omega

theorem diameter (nd : D.Nodup) (c : Connected (disk D))
    (q : (D.filter s).length = (D.filter t).length)
    (z : ∀ v, v ∉ D → s v = t v) :
    ∃ l, Route (disk D) s t l ∧ l.length ≤ D.length * D.length :=
  connectBudget nd c q z (List.length_filter_le _ _)

theorem shortLead (nd : D.Nodup) (c : Connected (disk D)) (a : Reach (disk D) s) :
    ∃ l, Route (disk D) color s l ∧ l.length ≤ D.length * D.length := by
  obtain ⟨_,h⟩ := a
  exact diameter nd c (h.count nd) (fun v m => h.outside v m)

#print axioms diameter
end Torque
