import PanelShift
namespace Torque.PairMoves
variable {D : List Site} {a : Site} {s w : Bits} {e : Hop}
    {L : Bits → Site → Motion (disk D)}

/-- The only steps to check are internal to a single window. -/
structure InsideLaw (D : List Site) (L : Bits → Site → Motion (disk D)) : Prop where
  carry : ∀ {a s e}, WindowAt D a → Reach (disk D) s → live (disk (nine a)) s e →
    Core.Carries (detector (disk D) s e) (L s a) (L (step s e) a)
  turn : ∀ {a s q r t p i}, WindowAt D a → Reach (disk D) s →
    Box q r t p → Route (disk (nine a)) s s (around i q r t p) →
    path (detector (disk D)) s (around i q r t p) = signed q t i (L s a)

theorem InsideLaw.cross (u : InsideLaw D L) (a1 : WindowAt D a)
    (h : Reach (disk D) s) (v : live (disk D) s e)
    (b : Mixed (disk (nine a)) s) (d : Mixed (disk (nine a)) (step s e)) :
    Core.Carries (detector (disk D) s e) (L s a) (L (step s e) a) := by
  by_cases i : src e ∈ nine a ∧ dst e ∈ nine a
  · exact u.carry a1 h ⟨i.1,i.2,v.2.2⟩
  obtain ⟨y,n,m⟩ := avoidChoice i
  have sub : ∀ x, disk (rem a y) x → disk (nine a) x := fun _ k => ((m _).mp k).1
  have onD : ∀ x, disk (rem a y) x → disk D x := fun x k => nineSub a1 (sub x k)
  have no : ∀ x, disk (rem a y) x → ¬hit e x := fun _ k => ((m _).mp k).2
  obtain ⟨w,q,r,t,p,i,⟨l,g⟩,box,route⟩ := findTurn a1 n (keepBoth m v b d)
  induction l generalizing s with
  | nil =>
    rw [← show s=w from g.ends] at route
    obtain ⟨other,eq⟩ := shift route no onD v
    rw [u.turn a1 h box (subroute route sub),
      u.turn a1 ((Route.single v).reach.mp h) box (subroute other sub)] at eq
    exact unsign q t i eq
  | cons j l ih =>
    obtain ⟨k,z⟩ := cutRoute g
    have sep := separate no k
    have j1 : live (disk (nine a)) s j := ⟨sub _ k.1,sub _ k.2.1,k.2.2⟩
    have j2 : live (disk D) s j := ⟨onD _ k.1,onD _ k.2.1,k.2.2⟩
    have j3 := sep.other j1
    have α := u.carry a1 h j1
    have β := u.carry a1 ((Route.single v).reach.mp h) j3
    rw [swapStep s e j] at β
    have k' := ih ((Route.single j2).reach.mp h) (sep.symm.other v)
      (mixedEdge (P:=disk (nine a)) j1 j1.1 j1.2.1).2
      (by rw [swapStep s j e];exact (mixedEdge (P:=disk (nine a)) j3 j3.1 j3.2.1).2) z
    exact diamond α β k' ((detectorLaws _).commute j2 v sep.symm)

theorem InsideLaw.complete (u : InsideLaw D L) (z : Clear D) (bal : Balanced D) :
    Complete z.nd := WindowLaw.complete (L:=L) ⟨u.cross,u.turn⟩ z bal
#print axioms InsideLaw.complete
end Torque.PairMoves
