import PanelBox
namespace Torque.PairMoves
variable {D : List Site} {L : Bits → Site → Motion (disk D)}

theorem WindowLaw.power (u : WindowLaw D L) {a : Site} {s : Bits} {q r t p : Hop}
    (i : Bool) (a1 : WindowAt D a) (h : Reach (disk D) s) (b : Box q r t p)
    (route : Route (disk (nine a)) s s (around i q r t p)) :
    Multiple (L s a) (path (detector (disk D)) s (around i q r t p)) := by
  rw [u.turn a1 h b route]
  unfold signed
  split
  · exact ⟨1,by simp⟩
  exact ⟨-1,by simp⟩

def WindowLaw.atlas (u : WindowLaw D L) (z : Clear D) (bal : Balanced D) :
    Atlas (disk D) Site where
  on s a := WindowAt D a ∧ Reach (disk D) s ∧ Mixed (disk (nine a)) s
  loop := L
  dist _ _ := 0
  states := by
    intro s h
    obtain ⟨e,v⟩ := canMove z.nt h
    obtain ⟨w,i,j,k⟩ := z.windows.2.2.1 e v.1 v.2.1
    exact ⟨w,i,h,(mixedEdge (P:=disk (nine w)) v (nineExact.mpr j) (nineExact.mpr k)).1⟩
  near := by
    intro s a b i j _
    have eq := u.agree z bal i.1 j.1 i.2.1 ⟨i.2.2,j.2.2⟩
    exact ⟨0,L s a,by simp [Core.Carries,eq]⟩
  bridge := by intro s a b i j; simp
  transfer := by
    intro s h e v
    obtain ⟨w,i,j,k⟩ := z.windows.2.2.1 e v.1 v.2.1
    obtain ⟨m,n⟩ := mixedEdge (P:=disk (nine w)) v (nineExact.mpr j) (nineExact.mpr k)
    exact ⟨w,w,⟨i,h,m⟩,⟨i,(Route.single v).reach.mp h,n⟩,u.carry i h v m n⟩
  rim := by
    intro s q r t p h b v
    constructor
    · intro f
      obtain ⟨l,k⟩ := boxInside b (Or.inl f)
      obtain ⟨w,i,x,y,g,d⟩ := covered z b v.1 v.2.1 l k
      have m := (mixedEdge (P:=disk (nine w)) v x y).1
      have a := (boxSites (P:=disk (nine w)) b x y g d).1
      exact ⟨w,⟨i,h,m⟩,u.power false i h b (localize (rimRoute s b v f) a)⟩
    intro f
    obtain ⟨l,k⟩ := boxInside b (Or.inr f)
    obtain ⟨w,i,x,y,g,d⟩ := covered z b v.1 v.2.1 l k
    have m := (mixedEdge (P:=disk (nine w)) v x y).1
    have a := (boxSites (P:=disk (nine w)) b x y g d).2
    exact ⟨w,⟨i,h,m⟩,u.power true i h b (localize (holeRoute s b v f) a)⟩

theorem WindowLaw.complete (u : WindowLaw D L) (z : Clear D) (bal : Balanced D) :
    Complete z.nd := (u.atlas z bal).complete z.order z.nd bal z.conn z.nt
#print axioms WindowLaw.complete
end Torque.PairMoves
