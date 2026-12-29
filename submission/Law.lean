import SquareField
namespace Torque
variable {D : List Site} {s : Bits} {p q u v : Hop}
theorem massIndicator {x : Site} (nd : D.Nodup) (m : x ∈ D) (s : Bits) :
    mass (atSite x) (D.filter s) = if s x then 1 else 0 := by
  have a := List.perm_cons_erase m
  have e := (List.nodup_cons.mp (nd.perm a)).1
  have z (l : List Site) (k : x ∉ l) : mass (atSite x) l = 0 := by
    induction l with
    | nil => rfl
    | cons w r ih =>
      simp only [List.mem_cons,not_or] at k
      simp [mass,atSite,k.1,ih k.2]
  have b := z ((D.erase x).filter s) (fun t => e (List.mem_filter.mp t).1)
  rw [mass_perm _ (a.filter s)]
  cases f : s x <;> simp [f,b,mass,atSite]

theorem addMass (f g : Site → Int) (l : List Site) :
    mass (fun x => f x + g x) l = mass f l + mass g l := by
  induction l with
  | nil => rfl
  | cons x t ih => rw [mass,mass,mass,ih];omega

theorem countEnds (nd : D.Nodup) (a : src p ∈ D) (b : dst p ∈ D)
    (c : s (dst p) = !s (src p)) : mass (endsAt p) (D.filter s) = 1 := by
  unfold endsAt
  rw [addMass,massIndicator nd a,massIndicator nd b,c]
  cases s (src p) <;> rfl

theorem sumMass {z : Int} (e : ∀ w, pot p w + pot q w = z * (endsAt p w + endsAt q w))
    (l : List Site) : mass (pot p) l + mass (pot q) l =
      z * (mass (endsAt p) l + mass (endsAt q) l) := by
  induction l with
  | nil => simp [mass]
  | cons x t ih =>
    simp only [mass,Int.mul_add] at *
    have a := e x
    omega

theorem zeroSide (nd : D.Nodup) (h : live (disk D) s p) (k : live (disk D) s q)
    (a : apart p q) (e : rewired p q u v) :
    weight D s p + weight D (step s p) q = 0 := by
  obtain ⟨m,z,t⟩ := squareField a e
  have u := sumMass t (D.filter color)
  have w := sumMass t (D.filter s)
  have r := one_mass nd h (pot q)
  rw [countEnds nd h.1 h.2.1 (colors p),countEnds nd k.1 k.2.1 (colors q)] at u
  rw [countEnds nd h.1 h.2.1 (by rw [h.2.2.1,h.2.2.2];rfl),
    countEnds nd k.1 k.2.1 (by rw [k.2.2.1,k.2.2.2];rfl)] at w
  unfold weight;omega

theorem potReverse (p : Hop) (l : List Site) : mass (pot (rev p)) l = -mass (pot p) l := by
  have e (v : Site) : pot (rev p) v = -pot p v := by
    obtain ⟨x,y,d⟩ := p
    cases d <;> simp [pot,rev,opp,dy,dx,add_comm,side] <;> split_ifs <;> omega
  induction l with
  | nil => rfl
  | cons x r ih => rw [mass,mass,ih,e];omega

theorem fieldLaws (nd : D.Nodup) : TokenLaws (disk D) (weight D) := by
  constructor
  · intro s p h
    have r := one_mass nd h (pot p)
    rw [(rowEndpoints p).1,(rowEndpoints p).2] at r
    unfold weight
    rw [potReverse,potReverse];omega
  · intro s p q h k a
    have m := one_mass nd h (pot q)
    have n := one_mass nd k (pot p)
    have e : ¬common p q := by
      have c (t : Site) : touches q t.1 t.2 ↔ hit q t := by
        simp [touches,hit,src,dst,Prod.ext_iff]
      rintro (i|i)
      · exact a _ (Or.inl rfl) ((c (src p)).mp i)
      · exact a _ (Or.inr rfl) ((c (dst p)).mp i)
    have z := partialGradient [q] p
    simp only [potential,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
      against,flux,det,e,ite_false] at z
    unfold weight;omega
  · intro s b p q u v l r c d e
    have f := (prepare l.1).mp c
    have g := (prepare r.1).mp d
    have a := zeroSide nd (f p (by simp)) (f q (by simp)) (List.pairwise_pair.mp l.1) e
    have m : rewired u v p q := ⟨e.1.symm,e.2.1.symm,e.2.2.2.symm,e.2.2.1.symm⟩
    exact a.trans (zeroSide nd (g u (by simp)) (g v (by simp))
      (List.pairwise_pair.mp r.1) m).symm

theorem agreeTwist (nd : D.Nodup) {L R} (h : Cylinder (disk D) L) (k : Cylinder (disk D) R)
    (e : FloorAgree (disk D) L R) : twist L = twist R := by
  have t := (compare h k).mp e Int (weight D) (fieldLaws nd)
  unfold twist quarters
  rw [fieldLoop nd (flattenLoop h),fieldLoop nd (flattenLoop k),t]
#print axioms agreeTwist
end Torque
