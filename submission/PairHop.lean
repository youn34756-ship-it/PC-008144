import PairSafe
namespace Torque.PairMoves
variable {L M R : List Site} {s : Bits} {B : Board}

structure Zone (B : Board) (L : List Site) : Prop where
  nd : L.Nodup
  conn : Connected (disk L)
  sub : ∀ x ∈ L, B x

def Gate (L M : List Site) := ∃ e, src e ∈ L ∧ dst e ∈ M
theorem Gate.revGate (h : Gate L M) : Gate M L := by
  obtain ⟨e,i,j⟩ := h
  exact ⟨rev e,by simpa using j,by simpa using i⟩

theorem pass (a : Zone B L) (b : Zone B M) (g : Gate L M)
    (k : Sep L M) (f : Sep L R) (d : Sep M R)
    (x : 0 < num L s) (y : num M s < M.length)
    {P : Bits → Prop}
    (before : ∀ w, num L w = num L s → num M w = num M s → num R w = num R s → P w)
    (after : ∀ w, num L w+1 = num L s → num M w = num M s+1 → num R w = num R s → P w) :
    ∃ w, Safe B P s w ∧ num L w+1 = num L s ∧ num M w = num M s+1 ∧ num R w = num R s := by
  obtain ⟨e,i,j⟩ := g
  obtain ⟨t,l,u,h⟩ := prepare (s:=s) a.conn i true (fun _ => x) (by simp)
  have keep (z) (r : Within L s z) : P z :=
    before z (r.choose_spec.count a.nd).symm (k.fixed r).symm (f.fixed r).symm
  have r : Within L s t := ⟨_,u⟩
  have q := k.fixed r
  obtain ⟨v,m,w,p⟩ := prepare (s:=t) b.conn j false (by simp) (fun _ => q ▸ y)
  have safe (z) (o : Within M t z) : P z :=
    before z ((u.count a.nd).trans (k.sym.fixed o)).symm (q.trans (o.choose_spec.count b.nd)).symm
      ((f.fixed r).trans (d.fixed o)).symm
  have z : Within M t v := ⟨_,w⟩
  have lft := (w.outside _ (k _ i)).symm.trans h
  have a1 := (lose a.nd i (k.sym _ j) lft).trans ((u.count a.nd).trans (k.sym.fixed z)).symm
  have b1 := (takeOne b.nd (k _ i) j p).trans (congrArg (· + 1) (q.trans (w.count b.nd)).symm)
  have r1 : num R (step v e) = num R s := by
    apply Eq.trans _ ((f.fixed r).trans (d.fixed z)).symm
    apply congrArg List.length
    apply List.filter_congr
    intro c n
    have t1 : src e ≠ c := fun eq => f _ i (eq.symm ▸ n)
    have t2 : dst e ≠ c := fun eq => d _ j (eq.symm ▸ n)
    simp [step,hit,t1,t2]
  have legal : live B v e := ⟨a.sub _ i,b.sub _ j,lft,p⟩
  exact ⟨_,((safeInside a.sub keep u).app (safeInside b.sub safe w)).app
    (.hop legal (safe v z) (after _ a1 b1 r1)),a1,b1,r1⟩
#print axioms pass
end Torque.PairMoves
