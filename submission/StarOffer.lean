import StarPath
namespace Torque.Star
open Mask
variable {A : Type} [AddGroup A] {S : Shape} {c u v k : ℕ} {f F : Window.Label A}
    {a : ℕ → A}

theorem rankUp (h : c<S.n) (d : u.testBit c=false) :
    weight S (addAt c u) = weight S u + 1 := by
  have r := List.perm_cons_erase (List.mem_range.mpr h)
  have e : ((List.range S.n).erase c).filter (addAt c u).testBit =
      ((List.range S.n).erase c).filter u.testBit := by
    apply List.filter_congr
    intro i j
    have m : c≠i := by
      intro o
      subst i
      exact (List.nodup_cons.mp (List.nodup_range.perm r)).1 j
    simp [addAt,Nat.testBit_xor,Nat.testBit_two_pow,m]
  have y : (addAt c u).testBit c = true := by simp [addAt,Nat.testBit_xor,Nat.testBit_two_pow,d]
  unfold weight
  rw [(r.filter (addAt c u).testBit).length_eq,(r.filter u.testBit).length_eq]
  simp [y,d,e]

theorem liftedState (h : c<S.n) (d : u.testBit c=false) (m : weight S u=k) (n : u<2^S.n) :
    addAt c u ∈ states S (k+1) := by
  apply List.mem_filter.mpr
  exact ⟨List.mem_range.mpr (Nat.xor_lt_two_pow n (Nat.pow_lt_pow_right (by decide) h)),
    beq_iff_eq.mpr (by rw [rankUp h d,m])⟩

theorem liftedStep (d : u.testBit c=false) (j : v.testBit c=false) (m : Patch.Step S.edges u v) :
    addAt c v ∈ moves S (addAt c u) := by
  rw [moveIff]
  have x : addAt c u ^^^ addAt c v = u ^^^ v := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [addAt,Nat.testBit_xor]
    cases u.testBit i <;> cases v.testBit i <;> cases (2^c:ℕ).testBit i <;> decide
  have r : addAt c u &&& (u ^^^ v) = u &&& (u ^^^ v) := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases p : c=i
    · subst i;simp [Nat.testBit_and,Nat.testBit_xor,d,j]
    simp [addAt,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow,p]
  rw [Patch.Step,x,Window.hop,r]
  exact m

def Sheet (S : Shape) (f F : Window.Label A) (a : ℕ → A) (c : ℕ) :=
  ∀ u v, Patch.Step S.edges u v → u.testBit c=false → v.testBit c=false →
    f u v + a v = a u + F (addAt c u) (addAt c v)

theorem offer (p : Proper S) (h : c<S.n) (q : Sheet S f F a c)
    (y : Result S (k+1) F) : Offer S k c f := by
  obtain ⟨g,t,r⟩ := y
  let b := fun u => a u + g (addAt c u) + -a u
  have bridge (u) : Core.Carries (a u) (b u) (g (addAt c u)) := by simp [Core.Carries,b,add_assoc]
  refine ⟨b,?_⟩
  constructor
  · intro u i n e m d v
    obtain ⟨l,j,k1,o⟩ := tourEdges p m
    have eq := Window.thru _ _ _ _ _ _ _ _ _ _ _ _
      (q _ _ l d v.1) (q _ _ j v.1 v.2.1) (q _ _ k1 v.2.1 v.2.2) (q _ _ o v.2.2 d)
    have y1 := t _ (liftedState h d i n) _ (addCircle p m d v)
    simp only [addTurn] at y1
    rw [y1] at eq
    exact Core.pull eq (bridge u)
  intro u v i n j d e
  have t1 := r _ (liftedState h d i n) _ (liftedStep d e j)
  exact PairMoves.diamond (bridge u) (bridge v) t1 (q _ _ j d e).symm
#print axioms offer
end Torque.Star
