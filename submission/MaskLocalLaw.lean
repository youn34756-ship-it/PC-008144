import MaskHeavy
namespace Torque.Mask
open PairMoves
variable {D : List Site} {a : Site} {s : Bits} {e : Hop}
    {L : Bits → Site → Motion (disk D)}

theorem heavyReady (nd : D.Nodup) (cn : Connected (disk D)) (bal : Balanced D)
    (w : WindowAt D a) (hw : HeavyWindow D a)
    (u : Reach (disk D) s) (d : Mixed (disk (nine a)) s) :
    Ready (detector (disk D)) s a := by
  have n := mixedIff.mp d
  by_cases j : occupied 2 7 a s
  · exact looseGood nd cn bal w u j
  unfold occupied at n j
  have k : num (nine a) s = 1 ∨ num (nine a) s = 8 := by omega
  have solve {b} (x : sparse a s b) :=
    sparseOpen nd cn bal w u x (heavyAvoid nd bal w u x hw)
  rcases k with x|x
  · exact solve (b:=false) x
  exact solve (b:=true) x

structure LocalLaw (D : List Site) (a : Site) (L : Bits → Site → Motion (disk D)) : Prop where
  carry : ∀ {s e}, Reach (disk D) s → live (disk (nine a)) s e →
    Core.Carries (detector (disk D) s e) (L s a) (L (step s e) a)
  turn : ∀ {s q r t p i}, Reach (disk D) s →
    Box q r t p → Route (disk (nine a)) s s (around i q r t p) →
    path (detector (disk D)) s (around i q r t p) = signed q t i (L s a)

theorem heavyLaw (nd : D.Nodup) (cn : Connected (disk D)) (bal : Balanced D)
    (w : WindowAt D a) (hw : HeavyWindow D a) :
    LocalLaw D a (value (detector (disk D))) := by
  constructor
  · intro s e u h
    have d := (mixedEdge (P:=disk (nine a)) h h.1 h.2.1).1
    simpa [path] using carry (heavyReady nd cn bal w hw u d) (Route.single h) (mixedIff.mp d).1
  intro s q r t p i u k h
  have d : Mixed (disk (nine a)) s := by
    cases i
    · have y := (cutRoute (show Route _ _ _ [r,t,p,rev q] from h)).1
      exact (mixedEdge y y.1 y.2.1).1
    have y := (cutRoute (show Route _ _ _ [p,t,r,rev q] from h)).1
    exact (mixedEdge y y.1 y.2.1).1
  exact turn (detectorLaws _) (fun _ i => nineSub w i) (heavyReady nd cn bal w hw u d) k h

theorem LocalLaw.cross (u : LocalLaw D a L) (a1 : WindowAt D a)
    (h : Reach (disk D) s) (v : live (disk D) s e)
    (b : Mixed (disk (nine a)) s) (d : Mixed (disk (nine a)) (step s e)) :
    Core.Carries (detector (disk D) s e) (L s a) (L (step s e) a) := by
  by_cases i : src e ∈ nine a ∧ dst e ∈ nine a
  · exact u.carry h ⟨i.1,i.2,v.2.2⟩
  obtain ⟨y,n,m⟩ := avoidChoice i
  have sub : ∀ x, disk (rem a y) x → disk (nine a) x := fun _ k => ((m _).mp k).1
  have onD : ∀ x, disk (rem a y) x → disk D x := fun x k => nineSub a1 (sub x k)
  have no : ∀ x, disk (rem a y) x → ¬hit e x := fun _ k => ((m _).mp k).2
  obtain ⟨w,q,r,t,p,i,⟨l,g⟩,box,route⟩ := findTurn a1 n (keepBoth m v b d)
  induction l generalizing s with
  | nil =>
    rw [← show s=w from g.ends] at route
    obtain ⟨other,eq⟩ := shift route no onD v
    rw [u.turn h box (subroute route sub),
      u.turn ((Route.single v).reach.mp h) box (subroute other sub)] at eq
    exact unsign q t i eq
  | cons j l ih =>
    obtain ⟨k,z⟩ := cutRoute g
    have sep := separate no k
    have j1 : live (disk (nine a)) s j := ⟨sub _ k.1,sub _ k.2.1,k.2.2⟩
    have j2 : live (disk D) s j := ⟨onD _ k.1,onD _ k.2.1,k.2.2⟩
    have j3 := sep.other j1
    have α := u.carry h j1
    have β := u.carry ((Route.single v).reach.mp h) j3
    rw [swapStep s e j] at β
    have k' := ih ((Route.single j2).reach.mp h) (sep.symm.other v)
      (mixedEdge (P:=disk (nine a)) j1 j1.1 j1.2.1).2
      (by rw [swapStep s j e];exact (mixedEdge (P:=disk (nine a)) j3 j3.1 j3.2.1).2) z
    exact PairMoves.diamond α β k' ((detectorLaws _).commute j2 v sep.symm)

#print axioms heavyLaw
#print axioms LocalLaw.cross
end Torque.Mask
