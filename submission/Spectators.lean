import Branch
import Place
namespace Torque
variable {D L R W : List Site} {s : Bits} {o x y : Site} {p q r : Hop} {a b : Site → ℤ}

theorem chosenMass (m : D.Perm (L ++ R)) (l : Uniform L true s) (u : Uniform R false s)
    (b : Site → ℤ) : level D b s = mass b L := by
  have h : L.filter s = L := List.filter_eq_self.mpr l
  have k : R.filter s = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro v j
    obtain ⟨a,c⟩ := List.mem_filter.mp j
    rw [u _ a] at c;contradiction
  rw [level,mass_perm b (m.filter s),List.filter_append,h,k,List.append_nil]

theorem chooseStar (nd : D.Nodup) (conn : Connected (disk D))
    (fork : Fork (disk D) o p q r)
    (space : D.Perm (o::dst p::x::dst q::dst r::y::(L++R)))
    (n : L.length + 3 = (D.filter color).length) (b : Site → ℤ) :
    ∃ s, Reach (disk D) s ∧ Route (disk D) s s (exchange p q r) ∧
      level D b s = b o + (b (dst p) + (b x + mass b L)) := by
  have m : D.Perm ((o::dst p::x::L) ++ (dst q::dst r::y::R)) := by
    apply space.trans
    have z : ([dst q,dst r,y] ++ (L ++ R)).Perm (L ++ ([dst q,dst r,y] ++ R)) := by
      rw [← List.append_assoc,← List.append_assoc]
      exact List.perm_append_comm.append_right _
    exact (((z.cons x).cons _).cons _)
  obtain ⟨s,h,k,w⟩ := splitPlace nd conn m (by simpa using n)
  refine ⟨s,h,exchangeRoute fork (k _ (by simp)) (k _ (by simp)) (w _ (by simp)) (w _ (by simp)),?_⟩
  rw [chosenMass m k w];rfl

theorem branchSites (nd : D.Nodup) (bal : Balanced D) (conn : Connected (disk D))
    (m : Branch D o p q r a b)
    (space : D.Perm (o::dst p::x::dst q::dst r::y::W)) (ne : b x ≠ b y) : ¬Complete nd := by
  let n := (D.filter color).length - 3
  have len := space.length_eq
  simp only [List.length_cons] at len
  have k := halfSize bal
  have l : (W.take n).length + 3 = (D.filter color).length := by
    rw [List.length_take];unfold n;omega
  have j : (o::dst p::x::dst q::dst r::y::W).Perm (o::dst p::y::dst q::dst r::x::W) := by
    apply List.Perm.cons
    apply List.Perm.cons
    have z : ([dst q,dst r] ++ y::W).Perm (y::dst q::dst r::W) := List.perm_middle
    have u : ([dst q,dst r] ++ x::W).Perm (x::dst q::dst r::W) := List.perm_middle
    exact (z.cons x).trans ((List.Perm.swap _ _ _).trans (u.symm.cons y))
  have id : W = W.take n ++ W.drop n := (List.take_append_drop _ _).symm
  obtain ⟨s,h,g,i⟩ := chooseStar (L:=W.take n) (R:=W.drop n) (x:=x) (y:=y) nd conn m.star
    (by rw [← id];exact space) l b
  obtain ⟨t,u,v,w⟩ := chooseStar (L:=W.take n) (R:=W.drop n) (x:=y) (y:=x) nd conn m.star
    (by rw [← id];exact space.trans j) l b
  exact branchObstruction nd m h u g v (by omega)
#print axioms branchSites
end Torque
