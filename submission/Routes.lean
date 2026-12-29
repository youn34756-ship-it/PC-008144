import Law

namespace Torque
structure Route (B : Board) (s t : Bits) (l : List Hop) : Prop where
  valid : ready B s l
  ends : go s l = t

section
variable {B : Board} {s t z : Bits} {p q : Hop} {l r m n : List Hop}

theorem Route.nil (B : Board) (s : Bits) : Route B s s [] := ⟨trivial,rfl⟩
theorem Route.single (a : live B s p) : Route B s (step s p) [p] := ⟨⟨a,trivial⟩,rfl⟩
theorem Route.app (a : Route B s t l) (b : Route B t z r) : Route B s z (l++r) := by
  have j := a.ends
  subst t
  exact ⟨(readyAppend _ _ _ _).mpr ⟨a.valid,b.valid⟩,by simpa [go] using b.ends⟩

theorem Route.loop (h : Loop B l) : Route B color color l := by
  refine ⟨h.1,?_⟩
  funext x
  by_cases a : B x
  · exact h.2 x a
  have b : ¬ used l x := by
    have m : ∀ {s l}, ready B s l → ¬ used l x := by
      intro s r
      induction r generalizing s with
      | nil => simp [used]
      | cons p r ih =>
        intro g
        rw [ready] at g
        rintro ⟨q,k,u⟩
        rcases List.mem_cons.mp k with eq|eq
        · subst q
          rcases u with e|e <;> subst x
          · exact a g.1.1
          · exact a g.1.2.1
        · exact ih g.2 ⟨q,eq,u⟩
    exact m h.1
  exact skip b color

theorem cutRoute (a : Route B s t (p::l)) : live B s p ∧ Route B (step s p) t l := by
  have m := a.valid
  rw [ready] at m
  exact ⟨m.1,m.2,a.ends⟩

theorem revInvol (p : Hop) : rev (rev p) = p := by
  obtain ⟨x,y,d⟩ := p
  cases d <;> simp [rev,opp,dx,dy]

theorem backApp (l r) : retrace (l++r) = retrace r ++ retrace l := by
  simp [retrace]

theorem backHead (p : Hop) (l) : retrace (p::l) = retrace l ++ [rev p] := by
  simp [retrace]

theorem doubleBack (l) : retrace (retrace l) = l := by
  induction l with
  | nil => rfl
  | cons p t ih =>
    rw [backHead,backApp,ih,backHead,revInvol];rfl

theorem Route.back (a : Route B s t l) : Route B t s (retrace l) := by
  induction l generalizing s with
  | nil =>
    have j : s=t := a.ends
    subst t;exact .nil _ _
  | cons p l ih =>
    obtain ⟨u,v⟩ := cutRoute a
    rw [backHead]
    have m := Route.single (reverseLive u)
    rw [undoStep] at m
    exact (ih v).app m

end
/-- Generated path relations with specified initial and terminal occupations. -/
inductive Change (B : Board) : Bits → Bits → List Hop → List Hop → Prop where
  | same {s t l} : Route B s t l → Change B s t l l
  | symm {s t l r} : Change B s t l r → Change B s t r l
  | trans {s t l m r} : Change B s t l m → Change B s t m r → Change B s t l r
  | app {s t z l r m n} : Change B s t l r → Change B t z m n →
      Change B s z (l++m) (r++n)
  | erase {s p} : live B s p → Change B s s [p,rev p] []
  | swap {s p q} : live B s p → live B s q → apart p q →
      Change B s (step (step s p) q) [p,q] [q,p]
  | face {s b p q u v} : layer B b [p,q] → layer B b [u,v] →
      ready B s [p,q] → ready B s [u,v] → rewired p q u v →
      Change B s (step (step s p) q) [p,q] [u,v]

variable {B : Board} {s t : Bits} {l r : List Hop}
theorem Change.valid (h : Change B s t l r) : Route B s t l ∧ Route B s t r := by
  induction h with
  | same a => exact ⟨a,a⟩
  | symm _ ih => exact ih.symm
  | trans _ _ a b => exact ⟨a.1,b.2⟩
  | app _ _ a b => exact ⟨a.1.app b.1,a.2.app b.2⟩
  | erase a => exact ⟨⟨⟨a,reverseLive a,trivial⟩,undoStep _ _⟩,.nil _ _⟩
  | swap a b d =>
    exact ⟨⟨⟨a,d.other b,trivial⟩,rfl⟩,⟨⟨b,d.symm.other a,trivial⟩,swapStep _ _ _⟩⟩
  | face _ _ a b e => exact ⟨⟨a,rfl⟩,⟨b,(endSame e _).symm⟩⟩

theorem Change.sound {A : Type} [AddGroup A] {f : Bits → Hop → A}
    (u : TokenLaws B f) (h : Change B s t l r) : path f s l = path f s r := by
  induction h with
  | same => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ a b => exact a.trans b
  | app h _ a b =>
    rw [pathApp,pathApp,h.valid.1.ends,h.valid.2.ends,a,b]
  | erase a => simp [path,u.undo a]
  | swap a b d => simp only [path,add_zero,u.commute a b d]
  | face l r c d e => simp only [path,add_zero,u.square l r c d e]

theorem Change.cancel (a : Route B s t l) : Change B s s (l++retrace l) [] := by
  induction l generalizing s with
  | nil => exact .same (.nil _ _)
  | cons p r ih =>
    obtain ⟨u,v⟩ := cutRoute a
    have w := Route.single (reverseLive u)
    rw [undoStep] at w
    have c := ((Change.same (Route.single u)).app (ih v)).app (.same w)
    rw [backHead]
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using c.trans (.erase u)

theorem Change.flip (h : Change B s t l r) : Change B t s (retrace l) (retrace r) := by
  have a := Change.cancel h.valid.1.back
  rw [doubleBack] at a
  have b := ((Change.same h.valid.1.back).app h).symm.trans a
  have c := b.app (.same h.valid.2.back)
  have d := (Change.same h.valid.1.back).app (Change.cancel h.valid.2)
  rw [List.append_assoc,List.nil_append] at c
  rw [List.append_nil] at d
  exact d.symm.trans c
#print axioms Change.flip
end Torque
