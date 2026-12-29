import StarOffer
namespace Torque.Star
open PairMoves
variable {B : Board} {S : Shape} {A : Type} [AddGroup A] {f : Bits → Hop → A}
  {n u v i j k : ℕ} {s t w : Bits} {b : Bool} {p e : Hop} {l : List Hop}
  {E : Patch.Frame B n} {c : Fin n}

def out (E : Patch.Frame B n) : Board := fun x => B x ∧ ¬∃ i, E.pt i=x
def Slot (E : Patch.Frame B n) (c : Fin n) (e : Hop) :=
  out E (src e) ∧ dst e=E.pt c

theorem slide (law : TokenLaws B f) (m : Patch.Act E s b u v p)
    (h : live B (Patch.get E s b u) e) (d : apart p e)
    (y : step (Patch.get E s b u) e = Patch.get E w b i)
    (z : step (Patch.get E s b v) e = Patch.get E w b j) :
    Patch.lab E f s b u v + f (Patch.get E s b v) e =
      f (Patch.get E s b u) e + Patch.lab E f w b i j := by
  have r : Patch.Act E w b i j p := by
    exact ⟨by rw [← y];exact d.symm.other m.ok,by rw [← y,swapStep _ e p,m.eq,z]⟩
  unfold Patch.lab
  rw [m.weight,r.weight,← m.eq,← y,law.commute m.ok h d]

theorem put (s : Bits) (b : Bool) (u : ℕ) (h : Slot E c e) :
    step (Patch.get E s b u) (Mask.inward e b) =
      Patch.get E (step s e) b (addAt c.val u) := by
  have r : step (Patch.get E s b u) (Mask.inward e b) = step (Patch.get E s b u) e := by
    cases b
    · rfl
    exact stepReverse _ _
  rw [r]
  funext x
  by_cases m : ∃ i, E.pt i=x
  · have g : src e ≠ x := by rintro rfl;exact h.1.2 m
    obtain ⟨a,rfl⟩ := m
    simp only [step,Patch.atNode,hit,g,h.2,E.inj.eq_iff,false_or,addAt,Nat.testBit_xor,
      Nat.testBit_two_pow,Fin.val_inj]
    by_cases d : c=a <;> simp [d]
  simp only [step,Patch.fixed m]

theorem allowed (h : Slot E c e) (a : s (src e) = !b) (d : u.testBit c.val=false) :
    live B (Patch.get E s b u) (Mask.inward e b) := by
  cases b <;> simp [live,Mask.inward,Patch.fixed h.1.2,h.2,Patch.atNode,h.1.1,E.sub,d,a]

theorem outerStep (b : Bool) (u : ℕ) (h : live (out E) s e) :
    step (Patch.get E s b u) e = Patch.get E (step s e) b u := by
  funext x
  by_cases m : ∃ i, E.pt i=x
  · have g : ¬hit e x := by
      rintro (rfl|rfl)
      · exact h.1.2 m
      exact h.2.1.2 m
    obtain ⟨i,rfl⟩ := m
    simp [step,Patch.atNode,g]
  simp only [step,Patch.fixed m]

variable {E' : Patch.Frame B S.n} {c' : Fin S.n}
theorem insert (law : TokenLaws B f) (emb : Patch.Embeds E' S.edges)
    (h : Slot E' c' e) (a : s (src e)= !b) :
    Sheet S (Patch.lab E' f s b) (Patch.lab E' f (step s e) b)
      (fun u => f (Patch.get E' s b u) (Mask.inward e b)) c'.val := by
  intro u v m d t
  obtain ⟨p,y⟩ := emb.move s b m
  have r : apart p e := by
    intro x n
    obtain ⟨i,g,l⟩ := y.mark n
    rintro (rfl|rfl)
    · exact h.1.2 ⟨i,g⟩
    have j := E'.inj (g.trans h.2)
    subst i
    exact (Mask.diff _ _ _).mp l (d.trans t.symm)
  have z : apart p (Mask.inward e b) := by
    cases b
    · exact r
    exact fun x i q => r x i ((hitRev e x).mp q)
  exact slide law y (allowed h a d) z (put s b u h) (put s b v h)

theorem outside (law : TokenLaws B f) (emb : Patch.Embeds E' S.edges) (b : Bool)
    (h : live (out E') s e) (m : Patch.Step S.edges u v) :
    Patch.lab E' f s b u v + f (Patch.get E' s b v) e =
      f (Patch.get E' s b u) e + Patch.lab E' f (step s e) b u v := by
  obtain ⟨p,y⟩ := emb.move s b m
  have d : apart p e := by
    intro x n
    obtain ⟨i,g,_⟩ := y.mark n
    rintro (rfl|rfl)
    · exact h.1.2 ⟨i,g⟩
    exact h.2.1.2 ⟨i,g⟩
  have i : live B (Patch.get E' s b u) e := by
    rw [live,Patch.fixed h.1.2,Patch.fixed h.2.1.2]
    exact ⟨h.1.1,h.2.1.1,h.2.2⟩
  exact slide law y i d (outerStep b u h) (outerStep b v h)

theorem supply (law : TokenLaws B f) (emb : Patch.Embeds E' S.edges)
    (r : Route (out E') s t l) (h : Slot E' c' e) (a : t (src e)= !b) :
    ∃ y, Sheet S (Patch.lab E' f s b) (Patch.lab E' f (step t e) b) y c'.val := by
  induction l generalizing s with
  | nil =>
    rw [show s=t from r.ends]
    exact ⟨_,insert law emb h a⟩
  | cons p l ih =>
    obtain ⟨x,z⟩ := cutRoute r
    obtain ⟨y,d⟩ := ih z
    refine ⟨fun u => f (Patch.get E' s b u) p + y u,?_⟩
    intro u v w i j
    rw [← add_assoc,outside law emb b x w,add_assoc,d _ _ w i j,add_assoc]
#print axioms supply
end Torque.Star
