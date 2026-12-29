import OddPhysical
namespace Torque
variable {D : List Site} {L R : Levels}

/-- Equality of the unscaled determinant sums compares twists without any rounding. -/
theorem everyHeight (nd : D.Nodup) (sol : Solid D) (c : Complete nd)
    (h : Tiled (disk D) L) (k : Tiled (disk D) R) (m : L.length=R.length) :
    quarters L = quarters R ↔ AfterPadding (disk D) L R := by
  have a : Run (disk D) color true (go color L.flatten) (finish true L) L :=
    ⟨h.1,rfl,(Odd.trace h).1,rfl⟩
  have b : Run (disk D) color true (go color L.flatten) (finish true L) R :=
    ⟨k.1,(Odd.phase m true).symm,(Odd.trace k).1,(Odd.commonEnd h k m).symm⟩
  refine ⟨fun e => Odd.convert a b (Odd.cancelPaths nd sol c a.route b.route (Odd.endOf h) e),?_⟩
  intro v
  have e := Padded.sound v (fieldLaws nd)
  have g := Odd.labels nd sol a.route b.route (Odd.endOf h)
  unfold quarters;omega

/-- The full classification for comparisons at a given height, even or odd. -/
theorem allHeights (nd : D.Nodup) (bal : Balanced D) (cn : Connected (disk D))
    (solid : Solid D) (nt : NontrivialBase (disk D)) :
    (∀ L R, Tiled (disk D) L → Tiled (disk D) R → L.length = R.length →
      (quarters L = quarters R ↔ AfterPadding (disk D) L R)) ↔ ¬Obstructed D := by
  constructor
  · intro a
    apply (classificationEqual nd bal cn solid nt).mp
    intro L R i j e q
    have v := (a L R ⟨i.1,i.2.2⟩ ⟨j.1,j.2.2⟩ e).mp
      (by rw [integralTwist nd i,integralTwist nd j,q])
    rw [AfterPadding,(Run.actual i).route.ends,i.2.1] at v
    exact v
  intro no L R
  obtain ⟨x,p,q,r,h⟩ := nt
  exact everyHeight nd solid ((classification nd ⟨x,h.a.start⟩ bal cn solid).mpr
    ⟨⟨x,p,q,r,h⟩,no⟩)

theorem noNeckEveryHeight (nd : D.Nodup) (bal : Balanced D) (cn : Connected (disk D))
    (solid : Solid D) (nt : NontrivialBase (disk D)) (nn : NoNeck D)
    (h : Tiled (disk D) L) (k : Tiled (disk D) R) (m : L.length=R.length) :
    quarters L = quarters R ↔ AfterPadding (disk D) L R :=
  everyHeight nd solid (Mask.clearComplete ⟨nd,cn,nt,solid,nn⟩ bal) h k m
#print axioms everyHeight
#print axioms allHeights
#print axioms noNeckEveryHeight
end Torque
