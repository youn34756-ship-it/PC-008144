import OuterVisit
namespace Torque.Outer
open PairMoves
variable {B K : Board} {s : Bits} {p : Hop} {L : Bits → Motion B}
    {I : Type} {tag : Site → I}

def Labels (B K : Board) (tag : Site → I) :=
  ∀ p, B (src p) → B (dst p) → ¬K (src p) → ¬K (dst p) → tag (src p) = tag (dst p)

theorem preserve (h : Mixed K s) (i : ¬K (src p)) (j : ¬K (dst p)) : Mixed K (step s p) := by
  obtain ⟨⟨x,m,n⟩,y,t,r⟩ := h
  have same (x) (e : K x) : step s p x = s x := by
    have k : ¬hit p x := by rintro (rfl|rfl) <;> contradiction
    simp [step,k]
  exact ⟨⟨x,m,(same _ m).trans n⟩,y,t,(same _ t).trans r⟩

theorem exterior (k : rich K) (g : OnMixed B K L) (r : Reach B s) (h : blank K s)
    (e : Escape B K tag) (z : Labels B K tag) (a : live B s p)
    (i : ¬K (src p)) (j : ¬K (dst p)) :
    Core.Carries (detector B s p) (extend K tag L s) (extend K tag L (step s p)) := by
  obtain ⟨v,f⟩ := e r h (tag (src p))
  have ne : v.comp ≠ tag (src p) := fun x => f v x rfl
  have nx : ¬ v.region (src p) := fun x =>
    ne (x.2.resolve_right (fun q => i (q.symm ▸ v.mem))).2.symm
  have ny : ¬ v.region (dst p) := fun x =>
    ne ((x.2.resolve_right (fun q => j (q.symm ▸ v.mem))).2.symm.trans (z p a.1 a.2.1 i j).symm)
  have d : ∀ x, v.region x → ¬hit p x := by
    rintro x m (rfl|rfl) <;> contradiction
  obtain ⟨u,b⟩ := shift v.valid d v.sub a
  let w : Visit B K tag (step s p) :=
    ⟨v.comp,v.gate,v.mem,_,_,u,preserve v.mixed i j⟩
  have a1 : live B v.target p :=
    ⟨a.1,a.2.1,(v.valid.outside _ nx).symm.trans a.2.2.1,(v.valid.outside _ ny).symm.trans a.2.2.2⟩
  have h' : blank K (step s p) := by
    have same (x) (m : K x) : step s p x = s x := by
      have l : ¬hit p x := by rintro (rfl|rfl) <;> contradiction
      simp [step,l]
    intro x m y n
    rw [same _ m,same _ n,h x m y n]
  exact diamond (entering k g r h e v) (entering k g ((Route.single a).reach.mp r) h' e w)
    (g ((subroute v.valid v.sub).reach.mp r) a1 v.mixed w.mixed) b

theorem fromBlank (k : rich K) (g : OnMixed B K L) (r : Reach B s) (h : blank K s)
    (e : Escape B K tag) (z : Labels B K tag) (a : live B s p) :
    Core.Carries (detector B s p) (extend K tag L s) (extend K tag L (step s p)) := by
  have no : ¬ (K (src p) ∧ K (dst p)) := by
    rintro ⟨i,j⟩
    have eq := h _ i _ j
    rw [a.2.2.1,a.2.2.2] at eq;contradiction
  by_cases out : ¬ K (src p) ∧ ¬ K (dst p)
  · exact exterior k g r h e z a out.1 out.2
  have y : ∃ x, K x ∧ hit p x ∧ ∃ c, sector B K tag c x (src p) ∧ sector B K tag c x (dst p) := by
    by_cases i : K (src p)
    · exact ⟨_,i,.inl rfl,tag (dst p),⟨a.1,.inr rfl⟩,a.2.1,.inl ⟨fun j => no ⟨i,j⟩,rfl⟩⟩
    exact ⟨_,by by_contra j;exact out ⟨i,j⟩,.inr rfl,tag (src p),⟨a.1,.inl ⟨i,rfl⟩⟩,a.2.1,.inr rfl⟩
  obtain ⟨x,m,n,c,i,j⟩ := y
  obtain ⟨y,o,v,w⟩ := k (src p) (dst p)
  have mixed : Mixed K (step s p) := by
    apply Mask.diffMixed m o
    have l : step s p y = s y := by simp [step,hit,v.symm,w.symm]
    rw [l,← h _ m _ o]
    exact (Mask.changed _ _ _).mpr n
  let t : Visit B K tag s := ⟨c,x,m,_,_,.single (p:=p) ⟨i,j,a.2.2⟩,mixed⟩
  have q := entering k g r h e t
  have eq : extend K tag L (step s p) = L (step s p) := by rw [extend,ite_eq_left mixed]
  rw [eq]
  simpa [Visit.weight,t,path] using q

theorem transport (k : rich K) (g : OnMixed B K L) (e : Escape B K tag)
    (z : Labels B K tag) : Carries B (detector B) (extend K tag L) := by
  intro s r p a
  by_cases h : Mixed K s
  · by_cases t : Mixed K (step s p)
    · rw [extend,ite_eq_left h,extend,ite_eq_left t]
      exact g r a h t
    have q := fromBlank k g ((Route.single a).reach.mp r) (blankOf t) e z (reverseLive a)
    unfold Core.Carries at q
    rw [undoStep,(detectorLaws _).undo a] at q
    have eq := congrArg (fun x => detector B s p + (x + detector B s p)) q.symm
    simpa [add_assoc] using eq
  exact fromBlank k g r (blankOf h) e z a
#print axioms transport
end Torque.Outer
