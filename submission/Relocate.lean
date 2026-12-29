import Unit
namespace Torque

theorem strictCount {P Q : Bits} {D : List Site} (le : ∀ x ∈ D, P x = true → Q x = true)
    {y : Site} (a : y ∈ D) (b : P y = false) (c : Q y = true) :
    (D.filter P).length < (D.filter Q).length := by
  have h : (D.filter Q).filter P = D.filter P := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro x m
    cases e : P x
    · simp
    · simp [le x m e]
  have k : (D.filter P).Sublist (D.filter Q) := h ▸ List.filter_sublist (l:=D.filter Q) (p:=P)
  by_contra q
  have w := k.eq_of_length_le (by omega)
  have r : y ∈ D.filter P := w.symm ▸ (List.mem_filter.mpr ⟨a,c⟩ : y ∈ D.filter Q)
  simp [b] at r

def Shifted (s t : Bits) (x y : Site) :=
  t x = false ∧ t y = true ∧ ∀ u, u ≠ x → u ≠ y → t u = s u
def Can (B : Board) (x y : Site) (n : Nat) :=
  ∀ s : Bits, s x = true → s y = false →
    ∃ t l, Route B s t l ∧ l.length ≤ n ∧ Shifted s t x y
variable {B : Board} {x y z : Site} {n : Nat} {p : Hop} {D : List Site}
theorem Can.up (h : Can B x y n) : Can B x y (n+1) := by
  intro s a b
  obtain ⟨t,l,v,g,k⟩ := h s a b
  exact ⟨_,_,v,by omega,k⟩
theorem Can.self (B x n) : Can B x x n := by
  intro s a b;rw [a] at b;contradiction
theorem canHop (a : B (src p)) (b : B (dst p)) : Can B (src p) (dst p) 1 := by
  intro s u v
  refine ⟨_,_,.single (p:=p) ⟨a,b,u,v⟩,by simp,?_,?_,?_⟩
  · simp [step,hit,u]
  · simp [step,hit,v]
  · intro w l r;simp [step,hit,l.symm,r.symm]

theorem Can.join {m} (a : Can B x y n) (b : Can B y z m) (xy : x ≠ y) (yz : y ≠ z) :
    Can B x z (n+m) := by
  intro s i j
  cases h : s y with
  | false =>
    obtain ⟨t,l,u,v,r,w,e⟩ := a s i h
    by_cases c : z=x
    · subst z;rw [i] at j;contradiction
    obtain ⟨q,k,d,f,g,p,o⟩ := b t w ((e z c yz.symm).trans j)
    refine ⟨_,_,u.app d,by rw [List.length_append];omega,(o x xy (Ne.symm c)).trans r,p,?_⟩
    intro m a b
    by_cases n : m=y
    · subst m;exact g.trans h.symm
    exact (o _ n b).trans (e _ a n)
  | true =>
    obtain ⟨t,l,u,v,r,w,e⟩ := b s h j
    by_cases c : z=x
    · subst z;rw [i] at j;contradiction
    obtain ⟨q,k,d,f,g,p,o⟩ := a t ((e x xy (Ne.symm c)).trans i) r
    refine ⟨_,_,u.app d,by rw [List.length_append];omega,g,(o z c yz.symm).trans w,?_⟩
    intro m a b
    by_cases n : m=y
    · subst m;exact p.trans h.symm
    exact (o _ a n).trans (e _ n b)

theorem Can.extend (h : Can B x (src p) n) (a : B (src p)) (b : B (dst p)) :
    Can B x (dst p) (n+1) := by
  by_cases e : x=src p
  · subst x
    intro s i j
    obtain ⟨_,_,v,k,f⟩ := canHop (p:=p) a b s i j
    exact ⟨_,_,v,by omega,f⟩
  exact h.join (canHop a b) e (ends p)

open scoped Classical in
theorem relocate (a : Connected (disk D)) (i : x ∈ D) (j : y ∈ D) :
    Can (disk D) x y D.length := by
  let U := fun n v => Can (disk D) x v n
  let S := fun n => D.filter (fun v => decide (U n v))
  have g (n : Nat) : ¬ U n y → n < (S n).length := by
    induction n with
    | zero =>
      intro _
      have t : x ∈ S 0 := List.mem_filter.mpr ⟨i,decide_eq_true (Can.self _ _ _)⟩
      exact List.length_pos_of_mem t
    | succ n ih =>
      intro h
      have l : ¬U n y := fun e => h (Can.up e)
      have e : ∃ p, src p ∈ D ∧ dst p ∈ D ∧ U n (src p) ∧ ¬U n (dst p) := by
        by_contra f
        apply l
        exact a (U n) (fun p u v m => by by_contra w;exact f ⟨p,u,v,m,w⟩) x i (.self _ _ _) y j
      obtain ⟨p,r,s,t,w⟩ := e
      have k : (S n).length < (S (n+1)).length := by
        apply strictCount _ s (decide_eq_false w) (decide_eq_true (Can.extend t r s))
        exact fun _ _ o => decide_eq_true (Can.up (of_decide_eq_true o))
      exact Nat.lt_of_le_of_lt (ih l) k
  by_contra h
  exact (Nat.not_lt_of_ge (List.length_filter_le _ D)) (g D.length h)
#print axioms relocate
end Torque
