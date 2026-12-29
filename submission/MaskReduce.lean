import MaskEscape
namespace Torque.Mask
open PairMoves
variable {D : List Site} {a : Site} {s : Bits} {b : Bool}

def LastTurn (D : List Site) := ∀ {a s b}, WindowAt D a → Reach (disk D) s → sparse a s b →
  ∀ e ∈ Window.turns 16, ¬free D a s b e →
  ∃ t ∈ Window.turns 16, free D a s b t ∧
    Window.central (centered D a s b) e = Window.central (centered D a s b) t

theorem single (z : Clear D) (bal : Balanced D) (m : LastTurn D)
    (w : WindowAt D a) (u : Reach (disk D) s) (d : sparse a s b) :
    Ready (detector (disk D)) s a := by
  obtain ⟨g,k⟩ := easyTurns z bal w u d
  have h : Window.Four (centered D a s b) g := by
    intro e i
    by_cases j : free D a s b e
    · exact k _ i j
    obtain ⟨t,r,y,v⟩ := m w u d _ i j
    exact v.trans (k _ r y)
  have c := Window.one (raw (detectorLaws _) (fun _ i => nineSub w i) _ _) h
  unfold Ready
  unfold sparse at d
  simp only [d]
  cases b <;> exact c

theorem allReady (z : Clear D) (bal : Balanced D) (m : LastTurn D)
    (w : WindowAt D a) (u : Reach (disk D) s) (d : Mixed (disk (nine a)) s) :
    Ready (detector (disk D)) s a := by
  have n := mixedIff.mp d
  by_cases j : occupied 2 7 a s
  · exact good z bal w u j
  unfold occupied at n j
  have k : num (nine a) s = 1 ∨ num (nine a) s = 8 := by omega
  rcases k with x|x
  · exact single (b:=false) z bal m w u x
  exact single (b:=true) z bal m w u x

theorem insideLaw (z : Clear D) (bal : Balanced D) (m : LastTurn D) :
    InsideLaw D (value (detector (disk D))) := by
  constructor
  · intro a s e w u h
    have d := (mixedEdge (P:=disk (nine a)) h h.1 h.2.1).1
    simpa [path] using carry (allReady z bal m w u d) (Route.single h) (mixedIff.mp d).1
  intro a s q r t p i w u k h
  have d : Mixed (disk (nine a)) s := by
    cases i
    · have y := (cutRoute (show Route _ _ _ [r,t,p,rev q] from h)).1
      exact (mixedEdge y y.1 y.2.1).1
    have y := (cutRoute (show Route _ _ _ [p,t,r,rev q] from h)).1
    exact (mixedEdge y y.1 y.2.1).1
  exact turn (detectorLaws _) (fun _ i => nineSub w i) (allReady z bal m w u d) k h

theorem complete (z : Clear D) (bal : Balanced D) (m : LastTurn D) : Complete z.nd :=
  (insideLaw z bal m).complete z bal
#print axioms complete
end Torque.Mask
