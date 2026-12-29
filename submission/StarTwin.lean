import StarAccount
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000
namespace Torque.Star
open Window
variable {A : Type} [AddGroup A] {f F K H : Label A} {a b c d g r t : ℕ → A}
    {S : Shape} {k i j u v w z : ℕ}
def Cert (S : Shape) (k : ℕ) (f : Label A) (g : ℕ → A) :=
  (∀ u ∈ states S k, ∀ e ∈ turns S u, circuit f u e.1 e.2.1 e.2.2 = g u) ∧
    ∀ u ∈ states S k, ∀ v ∈ moves S u, Core.Carries (f u v) (g u) (g v)

theorem raiseTurn (p : Proper S) (h : Sheet S f F a i) (m : Cert S k F g)
    (u v w z : ℕ) (l : (v,w,z) ∈ turns S u ∧ u.testBit i=false ∧
      Window.avoids (v,w,z) i ∧ addAt i u < 2^S.n ∧ weight S (addAt i u)=k) :
    Core.Carries (a u) (circuit f u v w z) (g (addAt i u)) := by
  obtain ⟨x,y,j,n⟩ := l
  obtain ⟨d,e,b,c⟩ := tourEdges p x
  have eq := Window.thru _ _ _ _ _ _ _ _ _ _ _ _
    (h _ _ d y j.1) (h _ _ e j.1 j.2.1) (h _ _ b j.2.1 j.2.2) (h _ _ c j.2.2 y)
  have t := m.1 _ (List.mem_filter.mpr ⟨List.mem_range.mpr n.1,beq_iff_eq.mpr n.2⟩) _ (addCircle p x y j)
  simp only [addTurn] at t
  rw [t] at eq
  exact eq

def Bridge (f : Label A) := circuit f 4 2 16 32 = circuit f 4 32 64 8
theorem transformedBridge (h : Bridge f) (a : ℕ → A) : Bridge (change f a) := by
  unfold Bridge at *
  rw [transform,transform,h]

theorem rightBridge (m : i=1 ∨ i=4) (h : Sheet S9 f F a 6) (q : Sheet S9 F H b i)
    (x : Cert S9 2 F g) (y : Cert S9 3 H r) :
    Core.Carries (a 4 + b 68) (circuit f 4 2 16 32) (r (addAt i 68)) := by
  have l := raiseTurn proper9 h x 4 2 16 32 (by decide)
  have e := raiseTurn proper9 q y 68 36 132 260 (by rcases m with rfl|rfl <;> decide)
  rw [show circuit F 68 36 132 260 = g 68 from x.1 68 (List.mem_filter.mpr ⟨List.mem_range.mpr (by decide),beq_iff_eq.mpr (by decide)⟩) (36,132,260) (by decide)] at e
  exact Core.compose l e

theorem leftBridge (m : i=1 ∨ i=4) (h : Sheet S9 f F a i) (q : Sheet S9 F H b 6)
    (x : Cert S9 2 F g) (y : Cert S9 3 H r) :
    Core.Carries (a 4 + b (addAt i 4)) (circuit f 4 32 64 8) (r (addAt i 68)) := by
  have l := raiseTurn proper9 h x 4 32 64 8 (by rcases m with rfl|rfl <;> decide)
  apply Core.compose l
  rcases m with rfl|rfl
  · have e := raiseTurn proper9 q y 10 24 40 12 (by decide)
    rw [show circuit F 10 24 40 12 = g 10 from x.1 10 (List.mem_filter.mpr ⟨List.mem_range.mpr (by decide),beq_iff_eq.mpr (by decide)⟩) (24,40,12) (by decide)] at e
    exact PairMoves.diamond (x.2 6 (List.mem_filter.mpr ⟨List.mem_range.mpr (by decide),beq_iff_eq.mpr (by decide)⟩) 10 (by decide)) (y.2 70 (List.mem_filter.mpr ⟨List.mem_range.mpr (by decide),beq_iff_eq.mpr (by decide)⟩) 74 (by decide))
      e (q 6 10 (by decide) (by decide) (by decide))
  have e := raiseTurn proper9 q y 24 40 12 10 (by decide)
  rw [show circuit F 24 40 12 10 = g 24 from x.1 24 (List.mem_filter.mpr ⟨List.mem_range.mpr (by decide),beq_iff_eq.mpr (by decide)⟩) (40,12,10) (by decide)] at e
  exact PairMoves.diamond (x.2 20 (List.mem_filter.mpr ⟨List.mem_range.mpr (by decide),beq_iff_eq.mpr (by decide)⟩) 24 (by decide)) (y.2 84 (List.mem_filter.mpr ⟨List.mem_range.mpr (by decide),beq_iff_eq.mpr (by decide)⟩) 88 (by decide))
    e (q 20 24 (by decide) (by decide) (by decide))

theorem together (m : i=1 ∨ i=4) (h : Sheet S9 f F a i) (q : Sheet S9 F H b 6)
    (l : Sheet S9 f K c 6) (z : Sheet S9 K H d i)
    (x : Result S9 2 F) (y : Result S9 2 K) (o : Result S9 3 H)
    (cross : a 4 + b (addAt i 4) = c 4 + d 68) : Bridge f := by
  obtain ⟨_,x⟩ := x
  obtain ⟨_,y⟩ := y
  obtain ⟨_,o⟩ := o
  have eq := leftBridge m h q x o
  rw [cross] at eq
  exact Core.pull (rightBridge m l z y o) eq
#print axioms together
end Torque.Star
