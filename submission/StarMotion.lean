import StarBuffer
namespace Torque.Star
open PairMoves
variable {B : Board} {S : Shape} {A : Type} [AddGroup A] {f : Bits → Hop → A}
  {n u v i j k : ℕ} {s t w : Bits} {b : Bool} {p e : Hop} {l : List Hop}
  {E : Patch.Frame B n} {c : Fin n}
variable {L : List Site} {H : ℕ} {P : ℕ → Prop} {E' : Patch.Frame B S.n}
variable {D : List Site} {x y z w : Site}

def Prepared (S : Shape) (E : Patch.Frame B S.n) (f : Bits → Hop → A) :=
  ∀ {s}, Reach B s → Mixed (disk (sites E)) s → Ready S E f s

theorem cross (r : Prepared S E' f) (m : Induced S E') (h : Buffer S E') (law : TokenLaws B f)
    (a : Reach B s) (v : live B s p) (b : Mixed (disk (sites E')) s)
    (d : Mixed (disk (sites E')) (step s p)) :
    Core.Carries (f s p) (value S E' f s) (value S E' f (step s p)) := by
  by_cases i : src p ∈ sites E' ∧ dst p ∈ sites E'
  · exact carry m ⟨i.1,i.2,v.2.2⟩ (r a b)
  obtain ⟨L,no,nd,cn,len,x,y,z,w,o,g,n,q⟩ := h p v.1 v.2.1 i
  have on : ∀ x, disk L x → disk (sites E') x := fun x j => ((no x).mp j).1
  have off : ∀ x, disk L x → ¬hit p x := fun x j => ((no x).mp j).2
  obtain ⟨t,l,rt,x,y,z,w,o,g,n,q⟩ := arrange nd cn len (remains v i b d no) o g n q
  induction l generalizing s with
  | nil =>
    rw [← show s=t from rt.ends] at n
    have l₁ := off x (q (by simp))
    have l₂ := off y (q (by simp))
    have l₃ := off z (q (by simp))
    have l₄ := off w (q (by simp))
    have n' : Mask.special (step s p) x y z w := by
      simpa [Mask.special,step,l₁,l₂,l₃,l₄] using n
    rw [← turn (r a b) o n,← turn (r ((Route.single v).reach.mp a) d) o n']
    exact Patch.tourShift g n v l₁ l₂ l₃ l₄ law
  | cons e l ih =>
    obtain ⟨k,z⟩ := cutRoute rt
    have sep := separate off k
    have j₁ : live (disk (sites E')) s e := ⟨on _ k.1,on _ k.2.1,k.2.2⟩
    have j₂ : live B s e := ⟨sub E' _ j₁.1,sub E' _ j₁.2.1,k.2.2⟩
    have j₃ := sep.other j₁
    have α := carry m j₁ (r a b)
    have β := carry m j₃ (r ((Route.single v).reach.mp a) d)
    rw [swapStep s p e] at β
    have k' := ih ((Route.single j₂).reach.mp a) (sep.symm.other v)
      (mixedEdge (P:=disk (sites E')) j₁ j₁.1 j₁.2.1).2
      (by rw [swapStep s e p];exact (mixedEdge (P:=disk (sites E')) j₃ j₃.1 j₃.2.1).2) z
    exact PairMoves.diamond α β k' (law.commute j₂ v sep.symm)

variable {Z : Patch.Frame (disk D) S.n}
theorem usable (nd : D.Nodup) (bal : Balanced D) (perm : D.Perm (sites Z ++ L))
    (layers : ∀ k, 0<k → k≤S.n/2 → Layer S Z L (D.filter color).length k f) :
    Prepared S Z f := by
  intro s r h
  obtain ⟨a,b⟩ := bounds h
  exact layers _ a b _ _ (balance nd bal perm r)
#print axioms cross
#print axioms usable
end Torque.Star
