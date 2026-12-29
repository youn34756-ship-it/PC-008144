import Diameter
namespace Torque
variable {A : Type} [AddGroup A] {B : Board} {s t : Bits} {D : List Site} {p q : Hop}
    {f : Bits → Hop → A} {g : Bits → A}

def Within (D : List Site) (s t : Bits) := ∃ l, Route (disk D) s t l
theorem Within.self (D s) : Within D s s := ⟨[],.nil _ _⟩
theorem Within.symm (h : Within D s t) : Within D t s := by
  obtain ⟨l,k⟩ := h; exact ⟨_,k.back⟩
theorem Within.trans {u} (h : Within D s t) (j : Within D t u) : Within D s u := by
  obtain ⟨_,k⟩ := h;obtain ⟨_,r⟩ := j;exact ⟨_,k.app r⟩

theorem puncture {x : Site} (nd : (x::D).Nodup) (c : Connected (disk D))
    (h : Within (x::D) s t) (a : s x = t x) : Within D s t := by
  obtain ⟨_,r⟩ := h
  have e := r.count nd
  simp [List.filter_cons,a] at e
  have w : (D.filter s).length = (D.filter t).length := by
    cases b : t x <;> simpa [b] using e
  have z : ∀ v, v ∉ D → s v = t v := by
    intro v n
    by_cases j : v=x
    · exact j.symm ▸ a
    exact r.outside v (by simp [disk,j,n])
  obtain ⟨l,k,_⟩ := diameter (List.nodup_cons.mp nd).2 c w z
  exact ⟨l,k⟩

def ExactStep (B : Board) (f : Bits → Hop → A) (g : Bits → A) (p : Hop) :=
  ∀ s, Reach B s → live B s p → g s + f s p = g (step s p)

def ExactOn (B : Board) (f : Bits → Hop → A) (g : Bits → A) (D : List Site) :=
  ∀ p, src p ∈ D → dst p ∈ D → ExactStep B f g p

theorem ExactStep.reverse (w : TokenLaws B f) (h : ExactStep B f g p) :
    ExactStep B f g (rev p) := by
  intro s u a
  have b := reverseLive a
  have e := w.undo a
  rw [revInvol] at b e
  have r := h _ ((Route.single a).reach.mp u) b
  have j := undoStep s (rev p)
  rw [revInvol] at j
  rw [e,j] at r
  rw [← r, neg_add_cancel_right]

def jump (f : Bits → Hop → A) (g : Bits → A) (p : Hop) (s : Bits) :=
  g (step s p) + -(g s + f s p)

theorem jumpSquare (w : TokenLaws B f) (h : ExactStep B f g q) (u : Reach B s)
    (a : live B s p) (b : live B s q) (d : apart p q) :
    jump f g p (step s q) = jump f g p s := by
  have e := h _ ((Route.single a).reach.mp u) (d.other b)
  unfold jump
  rw [swapStep,← e,← h _ u b,add_assoc (g s),← w.commute a b d,
    ← add_assoc (g s),neg_add_rev,← add_assoc,add_neg_cancel_right]

theorem jumpPath (w : TokenLaws B f) (h : ExactOn B f g D) (u : Reach B s)
    (a : live B s p) (inside : ∀ v ∈ D, B v)
    (x : src p ∉ D) (y : dst p ∉ D) (r : Within D s t) :
    jump f g p t = jump f g p s := by
  obtain ⟨l,z⟩ := r
  induction l generalizing s with
  | nil => rw [show s=t from z.ends]
  | cons q l ih =>
    obtain ⟨b,c⟩ := cutRoute z
    have v : live B s q := ⟨inside _ b.1,inside _ b.2.1,b.2.2⟩
    have d : apart p q := by
      intro e i j
      have m : e ∈ D := by rcases j with j|j <;> subst e; exact b.1; exact b.2.1
      rcases i with i|i <;> subst e
      · contradiction
      · contradiction
    rw [ih ((Route.single v).reach.mp u) (d.symm.other a) c]
    exact jumpSquare w (h q b.1 b.2.1) u a v d

theorem jumpConst (w : TokenLaws B f) (h : ExactOn B f g (src p::D)) (u : Reach B s)
    (a : live B s p) (b : live B t p) (inside : ∀ v ∈ D, B v)
    (nd : (src p::D).Nodup) (y : dst p ∉ D) (c : Connected (disk D))
    (r : Within (src p::D) s t) : jump f g p t = jump f g p s := by
  have g' : ExactOn B f g D := fun q e k =>
    h q (List.mem_cons_of_mem _ e) (List.mem_cons_of_mem _ k)
  exact jumpPath w g' u a inside (List.nodup_cons.mp nd).1 y
    (puncture nd c r (a.2.2.1.trans b.2.2.1.symm))
#print axioms jumpConst
end Torque
