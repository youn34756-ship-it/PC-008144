import PanelFree
namespace Torque.PairMoves
variable {A B : Board} {s w : Bits} {e : Hop} {l : List Hop}

theorem subroute (h : Route A s w l) (i : ∀ x, A x → B x) : Route B s w l := by
  induction l generalizing s with
  | nil => exact ⟨trivial,h.ends⟩
  | cons p l ih =>
    obtain ⟨v,r⟩ := cutRoute h
    exact ⟨⟨⟨i _ v.1,i _ v.2.1,v.2.2⟩,(ih r).valid⟩,h.ends⟩

theorem separate {p : Hop} (n : ∀ x, A x → ¬hit e x) (v : live A s p) : apart e p := by
  intro x i j
  rcases j with rfl|rfl
  · exact n _ v.1 i
  exact n _ v.2.1 i

theorem shift (h : Route A s w l) (n : ∀ x, A x → ¬hit e x) (i : ∀ x, A x → B x)
    (v : live B s e) : Route A (step s e) (step w e) l ∧
    path (detector B) s l + detector B w e = detector B s e + path (detector B) (step s e) l := by
  induction l generalizing s with
  | nil =>
    rw [show s=w from h.ends]
    exact ⟨.nil _ _,by simp [path]⟩
  | cons p l ih =>
    obtain ⟨b,c⟩ := cutRoute h
    have a := separate n b
    have j : live B s p := ⟨i _ b.1,i _ b.2.1,b.2.2⟩
    obtain ⟨k,m⟩ := ih c (a.symm.other v)
    constructor
    · rw [← swapStep] at k
      exact ⟨⟨a.other b,k.valid⟩,k.ends⟩
    simp only [path]
    rw [add_assoc,m,← add_assoc,
      (detectorLaws B).commute j v a.symm,add_assoc,swapStep s p e]

theorem diamond {G : Type} [AddGroup G] {a b c d u v x y : G}
    (α : Core.Carries x a c) (β : Core.Carries y b d)
    (k : Core.Carries v c d) (m : x + v = u + y) : Core.Carries u a b := by
  unfold Core.Carries at *
  apply add_right_cancel (b:=y)
  rw [add_assoc,← m,← add_assoc,α,add_assoc,k,← add_assoc,m,add_assoc,
    ← β,← add_assoc]

theorem unsign {G : Type} [AddGroup G] (q t : Hop) (i : Bool) {x a b : G}
    (k : Core.Carries x (signed q t i a) (signed q t i b)) : Core.Carries x a b := by
  unfold Core.Carries signed at *
  split at k
  · exact k
  have e := congrArg (fun z => a + z + b) k
  simpa [add_assoc] using e.symm
#print axioms shift
end Torque.PairMoves
