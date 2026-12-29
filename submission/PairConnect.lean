import PairMatch
namespace Torque.PairMoves
variable {low high : ℕ}
variable {D : List Site} {a b : Site} {s w : Bits}
def unionBoard (a b : Site) : Board := fun x => InWindow a x ∨ InWindow b x

theorem Safe.extend {B C : Board} {P : Bits → Prop} (i : ∀ x, B x → C x)
    (h : Safe B P s w) : Safe C P s w := by
  induction h with
  | stay u => exact .stay u
  | hop v p q => exact .hop ⟨i _ v.1,i _ v.2.1,v.2.2⟩ p q
  | app _ _ p q => exact .app p q

/-- Every intermediate hop is confined to the two windows. -/
theorem pairConnected (a1 : WindowAt D a) (b1 : WindowAt D b) (h : a ≠ b)
    (pos : 0 < (region a b).length)
    (u : occupied low high a s) (v : occupied low high b s) (i : occupied low high a w) (j : occupied low high b w)
    (eq : total a b s = total a b w)
    (outside : ∀ x, ¬unionBoard a b x → s x = w x) :
    Safe (unionBoard a b) (fun r => occupied low high a r ∧ occupied low high b r) s w ∧ travel low high D a b s w := by
  have g := windowLayout a1 b1 h pos
  have f : Layout (unionBoard a b) (privateSites a b) (region a b) (privateSites b a) :=
    ⟨⟨g.l.nd,g.l.conn,fun _ m => Or.inl (privateExact.mp m).1⟩,
     ⟨g.m.nd,g.m.conn,fun _ m => Or.inl (exactRegion.mp m).1⟩,
     ⟨g.r.nd,g.r.conn,fun _ m => Or.inr (privateExact.mp m).1⟩,
     g.intoL,g.intoR,g.lm,g.lr,g.mr,g.left,g.right⟩
  have target := countStart i j
  rw [← eq] at target
  obtain ⟨z,l,k⟩ := liftWalk (P:=fun r => occupied low high a r ∧ occupied low high b r) f
    (fun _ _ m _ n => countRules m n) (connected pos (countStart u v) target)
    (s:=s) (by unfold AtCounts total;omega)
  have e : num (region a b) z = num (region a b) w := by
    rw [k.2.1,eq]
    unfold total
    omega
  have path : Safe (unionBoard a b) (fun r => occupied low high a r ∧ occupied low high b r) z w := by
    apply finish f k.1 e k.2.2
    · intro x r t y
      have n : ¬unionBoard a b x := by
        rw [privateExact] at r y
        rw [exactRegion] at t
        unfold unionBoard
        tauto
      exact (l.run.choose_spec.outside x n).symm.trans (outside x n)
    intro z p q r
    apply countRules (countStart i j)
    unfold AtCounts total
    omega
  have result := l.app path
  exact ⟨result,result.extend fun x d => d.elim a1.includes b1.includes⟩
#print axioms pairConnected
end Torque.PairMoves
