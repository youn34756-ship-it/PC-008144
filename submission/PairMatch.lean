import PairActual
namespace Torque.PairMoves
variable {B : Board} {s w : Bits} {L M R : List Site} {P : Bits → Prop}

theorem adjust (a : Zone B L) (eq : num L s = num L w)
    (keep : ∀ r, Within L s r → P r) :
    ∃ v, Safe B P s v ∧ Within L s v ∧ ∀ x ∈ L, v x = w x := by
  let v := fun x => if x ∈ L then w x else s x
  have k : ∀ x ∈ L, v x = w x := fun x h => ite_eq_left h
  have n : L.filter v = L.filter w := List.filter_congr k
  obtain ⟨l,r,_⟩ := diameter a.nd a.conn (s:=s) (t:=v)
    (by rw [n];exact eq) (by intro x h;simp [v,h])
  exact ⟨v,safeInside a.sub keep r,⟨_,r⟩,k⟩

theorem finish (g : Layout B L M R) (l : num L s = num L w) (m : num M s = num M w)
    (r : num R s = num R w)
    (outside : ∀ x, x ∉ L → x ∉ M → x ∉ R → s x = w x)
    (ok : ∀ v, num L v = num L w → num M v = num M w → num R v = num R w → P v) :
    Safe B P s w := by
  obtain ⟨u,a,b,c⟩ := adjust (P:=P) g.l l (fun v k => ok _
    ((k.choose_spec.count g.l.nd).symm.trans l)
    ((g.lm.fixed k).symm.trans m) ((g.lr.fixed k).symm.trans r))
  have uL := (b.choose_spec.count g.l.nd).symm.trans l
  have uM := (g.lm.fixed b).symm.trans m
  have uR := (g.lr.fixed b).symm.trans r
  obtain ⟨v,d,e,f⟩ := adjust (P:=P) g.m uM (fun v k => ok _
    ((g.lm.sym.fixed k).symm.trans uL) ((k.choose_spec.count g.m.nd).symm.trans uM)
    ((g.mr.fixed k).symm.trans uR))
  have vL := (g.lm.sym.fixed e).symm.trans uL
  have vM := (e.choose_spec.count g.m.nd).symm.trans uM
  have vR := (g.mr.fixed e).symm.trans uR
  obtain ⟨z,i,j,k⟩ := adjust (P:=P) g.r vR (fun v h => ok _
    ((g.lr.sym.fixed h).symm.trans vL) ((g.mr.sym.fixed h).symm.trans vM)
    ((h.choose_spec.count g.r.nd).symm.trans vR))
  have zw : z=w := by
    funext x
    by_cases hi : x ∈ R
    · exact k _ hi
    rw [← j.choose_spec.outside x hi]
    by_cases hj : x ∈ M
    · exact f _ hj
    rw [← e.choose_spec.outside x hj]
    by_cases hk : x ∈ L
    · exact c _ hk
    rw [← b.choose_spec.outside x hk]
    exact outside x hk hj hi
  exact zw ▸ ((a.app d).app i)
#print axioms finish
end Torque.PairMoves
