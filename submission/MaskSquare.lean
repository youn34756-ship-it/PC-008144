import PanelRaise
import Local
namespace Torque.Mask
variable {B : Board} {s : Bits} {p q r t : Hop} {G : Type} [AddGroup G]
    {f : Bits → Hop → G}

theorem changed (s : Bits) (p : Hop) (x : Site) :
    step s p x ≠ s x ↔ hit p x := by
  unfold step
  split <;> simp_all

theorem singleUnique (a : live B s p) (b : live B s q) (e : step s p = step s q) : p=q := by
  have h (x) (k : hit p x) : hit q x := (changed _ _ _).mp (by
    rw [← e];exact (changed _ _ _).mpr k)
  have m := h (src p) (.inl rfl)
  have n := h (dst p) (.inr rfl)
  apply byEnds
  · rcases m with r|r
    · exact r.symm
    have u := a.2.2.1
    rw [← r,b.2.2.2] at u;contradiction
  rcases n with r|r
  · have u := a.2.2.2
    rw [← r,b.2.2.1] at u;contradiction
  exact r.symm

theorem bothChanged (d : apart p q) (s : Bits) (x : Site) :
    step (step s p) q x ≠ s x ↔ hit p x ∨ hit q x := by
  by_cases a : hit p x
  · simp [step,a,d x a]
  simp [step,a]

theorem align (a : live B s p) (b : live B s q) (c : live B s r) (e : live B s t)
    (d : apart p q) (k : apart r t)
    (m : step (step s p) q = step (step s r) t) :
    (src p = src r ∧ src q = src t ∨ src p = src t ∧ src q = src r) ∧
    (dst p = dst r ∧ dst q = dst t ∨ dst p = dst t ∧ dst q = dst r) := by
  have sub (x) (j : hit p x ∨ hit q x) : hit r x ∨ hit t x := by
    rw [← bothChanged k s,← m,bothChanged d]
    exact j
  have l := sub _ (.inl (.inl rfl))
  have u := sub _ (.inl (.inr rfl))
  have v := sub _ (.inr (.inl rfl))
  have w := sub _ (.inr (.inr rfl))
  have i : src p ≠ src q := fun h => d _ (.inl h) (.inl rfl)
  have j : dst p ≠ dst q := fun h => d _ (.inr h) (.inr rfl)
  simp only [hit] at l u v w
  simp only [live] at a b c e
  grind

theorem rewritePair (h : TokenLaws B f) (a : live B s p) (b : live B s q)
    (c : live B s r) (e : live B s t) (d : apart p q) (k : apart r t)
    (w : rewired p q r t) :
    f s p + f (step s p) q = f s r + f (step s r) t := by
  have l : color (src p) = color (src q) := by
    have i := colors p
    rw [w.2.2.1,colors t,← w.2.1] at i
    simpa using i.symm
  have u := twoLive a b d l
  have v := twoLive c e k (by rw [← w.1,← w.2.1,l])
  rw [← w.1] at v
  exact h.square u.1 v.1 u.2 v.2 w

theorem diamond (h : TokenLaws B f) (a : live B s p) (b : live B s q)
    (c : live B s r) (e : live B s t) (d : apart p q) (k : apart r t)
    (m : step (step s p) q = step (step s r) t) :
    f s p + f (step s p) q = f s r + f (step s r) t := by
  obtain ⟨u,v⟩ := align a b c e d k m
  rcases u with ⟨u₁,u₂⟩|⟨u₁,u₂⟩ <;> rcases v with ⟨v₁,v₂⟩|⟨v₁,v₂⟩
  · rw [byEnds u₁ v₁,byEnds u₂ v₂]
  · exact rewritePair h a b c e d k ⟨u₁,u₂,v₁,v₂⟩
  · rw [h.commute c e k]
    exact rewritePair h a b e c d k.symm ⟨u₁,u₂,v₁,v₂⟩
  rw [byEnds u₁ v₁,byEnds u₂ v₂,h.commute e c k.symm]
#print axioms diamond
end Torque.Mask
