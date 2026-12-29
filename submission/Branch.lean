import CutFlow
namespace Torque
variable {D : List Site} {o : Site} {s t : Bits} {p q r : Hop} {a b : Site → ℤ}

structure Branch (D : List Site) (o : Site) (p q r : Hop) (a b : Site → ℤ) : Prop where
  star : Fork (disk D) o p q r
  first : cutAt D o a
  second : cutAt D o b
  exc : ∀ u, src u ∈ D → dst u ∈ D → slope a u = 0 ∨ slope b u = 0
  ap : slope a p = 1
  aq : slope a q = 0
  ar : slope a r = 0
  bp : slope b p = 0
  bq : slope b q = 1
  br : slope b r = 0

theorem slopeRev (m : Site → ℤ) (h : Hop) : slope m (rev h) = -slope m h := by simp [slope]

theorem branchSum (nd : D.Nodup) (m : Branch D o p q r a b)
    (h : Route (disk D) s s (exchange p q r)) (H : ℤ → ℤ) :
    path (flowLabel D a b H) s (exchange p q r) =
      H (level D b s) - H (level D b s + 1) := by
  have k := h.valid
  simp only [exchange,ready] at k
  obtain ⟨i,j,l,n,_⟩ := k
  simp only [exchange,path,flowLabel,slopeRev,m.ap,m.aq,m.ar,neg_zero,
    Int.zero_mul,Int.neg_mul,Int.one_mul,zero_add,add_zero,
    levelStep nd n,levelStep nd l,levelStep nd j,levelStep nd i,m.bp,m.bq,m.br]
  rw [Int.add_neg_cancel_right];omega

def threshold (n m : ℤ) : ℤ := if n < m then 1 else 0
theorem crossing (n m : ℤ) : threshold n m - threshold n (m+1) = if n=m then -1 else 0 := by
  unfold threshold;split_ifs <;> omega

theorem branchObstruction (nd : D.Nodup) (m : Branch D o p q r a b)
    (x : Reach (disk D) s) (y : Reach (disk D) t)
    (h : Route (disk D) s s (exchange p q r))
    (k : Route (disk D) t t (exchange p q r))
    (ne : level D b s ≠ level D b t) : ¬Complete nd := by
  have w := fun n => flowLaws nd m.first m.second m.exc (threshold n)
  apply obstruction nd (w (level D b s)) (w (level D b t)) x y h k
  · rw [branchSum nd m h,crossing];simp
  · rw [branchSum nd m k,crossing,ite_eq_right ne]
  · rw [branchSum nd m k,crossing];simp

#print axioms branchObstruction
end Torque
