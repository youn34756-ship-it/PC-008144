import StarTwin
namespace Torque.Star
open PairMoves
variable {B : Board} {S : Shape} {A : Type} [AddGroup A] {f : Bits → Hop → A}
  {n u v i j k : ℕ} {s t w : Bits} {b : Bool} {p e : Hop} {l : List Hop}
  {E : Patch.Frame B n} {c : Fin n}
variable {L : List Site} {H : ℕ} {P : ℕ → Prop} {E' : Patch.Frame B S.n}

def Separate (E : Patch.Frame B n) (i j : ℕ) :=
  ∀ x, contact E x i → ¬contact E x j

theorem pairSupply (g : available E L s b i) (h : available E L s b j)
    (d : Separate E i j) (r : i ≠ j) :
    ∃ t l, ∃ c a : Fin n, ∃ p q, c.val=i ∧ a.val=j ∧ Slot E c p ∧ Slot E a q ∧ apart p q ∧
      Route (out E) s t l ∧ t (src p)= !b ∧ t (src q)= !b := by
  obtain ⟨_,_,v,c,p,rfl,k,x⟩ := g
  obtain ⟨_,_,w,a,q,rfl,m,y⟩ := h
  have no : ¬Mask.access (out E) (src p) (src q) :=
    fun u => d _ ⟨c,p,rfl,k,.id _ _⟩ ⟨a,q,rfl,m,u⟩
  have ne : src q ≠ src p := fun e => no (e.symm ▸ Mask.access.id _ _)
  have dis : apart p q := by
    intro z
    rintro (rfl|rfl) (e|e)
    · exact ne e
    · exact k.1.2 ⟨a,m.2.symm.trans e⟩
    · exact m.1.2 ⟨c,k.2.symm.trans e.symm⟩
    exact r (congrArg Fin.val (E.inj (k.2.symm.trans (e.symm.trans m.2))))
  obtain ⟨s₁,_,a₁,g₁⟩ := prepare x v
  obtain ⟨s₂,_,a₂,g₂⟩ := prepare y w
  obtain ⟨z,_,u,t⟩ := Mask.traceBack (a₁.back.app a₂) m.1 g₂
  have nz : z ≠ src p := by rintro rfl;exact no t
  obtain ⟨_,_,rr,o,l⟩ := t.bring u g₁ nz ne
  exact ⟨_,_,_,_,_,_,rfl,rfl,k,m,dis,a₁.app rr,l,o⟩

theorem restore (law : TokenLaws B f) (emb : Patch.Embeds E' S.edges)
    (pr : Proper S) (r : Route (out E') s t l) (b : Bool)
    (u v w z i j k : ℕ) (m : (v,w,z) ∈ turns S u) (n : (i,j,k) ∈ turns S u)
    (q : Window.circuit (Patch.lab E' f t b) u v w z = Window.circuit (Patch.lab E' f t b) u i j k) :
    Window.circuit (Patch.lab E' f s b) u v w z = Window.circuit (Patch.lab E' f s b) u i j k := by
  induction l generalizing s with
  | nil => rw [show s=t from r.ends,q]
  | cons p l ih =>
    obtain ⟨a,d⟩ := cutRoute r
    have carry (v w z) (h : (v,w,z) ∈ turns S u) :
        Core.Carries (f (Patch.get E' s b u) p) (Window.circuit (Patch.lab E' f s b) u v w z)
          (Window.circuit (Patch.lab E' f (step s p) b) u v w z) := by
      obtain ⟨o,i,j,k⟩ := tourEdges pr h
      exact Window.thru _ _ _ _ _ _ _ _ _ _ _ _ (outside law emb b a o) (outside law emb b a i)
        (outside law emb b a j) (outside law emb b a k)
    have y := carry v w z m
    rw [ih d] at y
    exact Core.pull y (carry i j k n)

variable {Z : Patch.Frame B S9.n}
theorem actualBridge (law : TokenLaws B f) (emb : Patch.Embeds Z S9.edges)
    (h : Exterior Z L) (m : Account L s b 1 H)
    (two : Layer S9 Z L H 2 f) (three : Layer S9 Z L H 3 f)
    (u : i=1 ∨ i=4) (x : available Z L s b i) (y : available Z L s b 6)
    (sep : Separate Z i 6) : Bridge (Patch.lab Z f s b) := by
  obtain ⟨t,l,c,a,p,q,rfl,ha,o,d,dis,r,v,w⟩ := pairSupply x y sep (by omega)
  apply restore law emb proper9 r b 4 2 16 32 32 64 8 (by decide) (by decide)
  have acc := accountMove h m r
  have j : step t p (src q) = !b := by
    rw [step,ite_eq_right (show ¬hit p (src q) from fun l => dis _ l (.inl rfl)),w]
  have k : step t q (src p) = !b := by
    rw [step,ite_eq_right (dis _ (.inl rfl)),v]
  have h₁ := insert law emb o v
  have h₂ := insert law emb d w
  have h₃ := insert law emb d j
  have h₄ := insert law emb o k
  rw [ha] at h₂ h₃
  rw [swapStep t q p] at h₄
  apply together u h₁ h₃ h₂ h₄ (two _ _ (debit h acc o v)) (two _ _ (debit h acc d w))
    (three _ _ (debit h (debit h acc o v) d j))
  have ap : apart (Mask.inward p b) (Mask.inward q b) := by
    cases b
    · exact dis
    exact fun z i l => dis z ((hitRev p z).mp i) ((hitRev q z).mp l)
  have e := law.commute (allowed (u:=4) o v (by rcases u with u|u <;> rw [u] <;> decide))
    (allowed d w (by rw [ha];decide)) ap
  rw [put _ _ _ o,put _ _ _ d,ha] at e
  exact e
#print axioms actualBridge
end Torque.Star
