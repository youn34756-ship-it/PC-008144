import Atlas
namespace Torque
variable {B P : Board} {s : Bits} {p q r t : Hop} {I : Type}

def Mixed (P : Board) (s : Bits) :=
  (∃ x, P x ∧ s x = true) ∧ ∃ y, P y ∧ s y = false

theorem canMove (nt : NontrivialBase B) (u : Reach B s) : ∃ p, live B s p := by
  obtain ⟨l,h⟩ := u
  have b := h.back
  cases k : retrace l with
  | nil =>
    rw [k] at b
    have e : s=color := b.ends
    subst s
    obtain ⟨o,p,q,r,j⟩ := nt
    have v : B (src p) := j.a.root.symm ▸ j.a.start
    cases m : color (src p)
    · exact ⟨rev p,by simp [live,colors,m,j.a.tip,v]⟩
    exact ⟨p,v,j.a.tip,m,by simp [colors,m]⟩
  | cons p t =>
    rw [k] at b
    exact ⟨p,(cutRoute b).1⟩

theorem mixedEdge (v : live B s p) (a : P (src p)) (b : P (dst p)) :
    Mixed P s ∧ Mixed P (step s p) :=
  ⟨⟨⟨_,a,v.2.2.1⟩,⟨_,b,v.2.2.2⟩⟩,
   ⟨⟨_,b,by simp [step,hit,v.2.2.2]⟩,⟨_,a,by simp [step,hit,v.2.2.1]⟩⟩⟩

def OnPanel (P : Board) (l : List Hop) :=
  ∀ p ∈ l, P (src p) ∧ P (dst p)

theorem boxSites (b : Box q r t p) (a : P (src q)) (d : P (dst q))
    (i : P (src t)) (j : P (dst t)) :
    OnPanel P [r,t,p,rev q] ∧ OnPanel P [p,t,r,rev q] := by
  simp [OnPanel,b.start,b.left,← b.right,b.finish,a,d,i,j]

theorem boxInside (_b : Box q r t p)
    (h : ready B s [r,t,p] ∨ ready B s [p,t,r]) : B (src t) ∧ B (dst t) := by
  rcases h with h|h <;> exact ⟨h.2.1.1,h.2.1.2.1⟩

theorem rimRoute (s : Bits) (b : Box q r t p) (v : live B s q)
    (d : ready B s [r,t,p] ) : Route B s s [r,t,p,rev q] := by
  have e : Route B s (step s q) [r,t,p] := ⟨d,b.toggles s⟩
  exact e.app (Route.single v).back

theorem holeRoute (s : Bits) (b : Box q r t p) (v : live B s q)
    (d : ready B s [p,t,r]) : Route B s s [p,t,r,rev q] := by
  have e : Route B s (step s q) [p,t,r] := ⟨d,b.backToggles s⟩
  exact e.app (Route.single v).back

#print axioms canMove
end Torque
