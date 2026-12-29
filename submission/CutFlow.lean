import RankTwo
namespace Torque
variable {D : List Site} {o : Site} {s : Bits} {p q u v : Hop} {a b : Site → ℤ}

def slope (a : Site → ℤ) (p : Hop) := a (dst p) - a (src p)
def cutAt (D : List Site) (o : Site) (a : Site → ℤ) :=
  ∀ p, src p ∈ D → dst p ∈ D → ¬ hit p o → slope a p = 0
def level (D : List Site) (b : Site → ℤ) (s : Bits) := mass b (D.filter s)
def flowLabel (D : List Site) (a b : Site → ℤ) (H : ℤ → ℤ) (s : Bits) (p : Hop) :=
  slope a p * H (level D b s)

theorem levelStep (nd : D.Nodup) (r : live (disk D) s p) (b : Site → ℤ) :
    level D b (step s p) = level D b s + slope b p := by
  unfold level slope
  have k := one_mass nd r b
  omega

theorem flowStill (nd : D.Nodup) (x : cutAt D o a) (y : cutAt D o b)
    (H : ℤ → ℤ) (r : live (disk D) s p) (t : live (disk D) s q) (d : apart p q) :
    flowLabel D a b H (step s p) q = flowLabel D a b H s q := by
  unfold flowLabel
  by_cases h : hit p o
  · rw [x q t.1 t.2.1 (d _ h),Int.zero_mul,Int.zero_mul]
  rw [levelStep nd r,y p r.1 r.2.1 h,add_zero]

theorem flowLaws (nd : D.Nodup) (x : cutAt D o a) (y : cutAt D o b)
    (exc : ∀ p, src p ∈ D → dst p ∈ D → slope a p = 0 ∨ slope b p = 0)
    (H : ℤ → ℤ) : TokenLaws (disk D) (flowLabel D a b H) := by
  constructor
  · intro s p r
    have e : slope a (rev p) = -slope a p := by simp [slope]
    unfold flowLabel
    rw [e,Int.neg_mul]
    rcases exc p r.1 r.2.1 with h|h
    · rw [h,Int.zero_mul,Int.zero_mul]
    rw [levelStep nd r,h,add_zero]
  · intro s p q r t d
    rw [flowStill nd x y H r t d,flowStill nd x y H t r d.symm,add_comm]
  · intro s i p q u v h k l m z
    have r := (prepare h.1).mp l
    have t := (prepare k.1).mp m
    rw [flowStill nd x y H l.1 (r q (by simp)) (List.pairwise_pair.mp h.1),
        flowStill nd x y H m.1 (t v (by simp)) (List.pairwise_pair.mp k.1)]
    have e : slope a p + slope a q = slope a u + slope a v := by
      simp only [slope,z.1,z.2.1,z.2.2.1,z.2.2.2];omega
    unfold flowLabel
    rw [← Int.add_mul,← Int.add_mul,e]

#print axioms flowLaws
end Torque
