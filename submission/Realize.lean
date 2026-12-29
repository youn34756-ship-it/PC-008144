import Normal
namespace Torque

variable {B : Board} {s t u : Bits} {b : Bool} {l r m : List Hop} {p q : Hop}

def Related (B : Board) (s t : Bits) (l r : List Hop) :=
  Padded B s true t true (schedule l) (schedule r)
theorem Related.refl (a : Route B s t l) : Related B s t l l := Padded.refl (Run.sched a)
theorem Related.symm (a : Related B s t l r) : Related B s t r l := Padded.symm a
theorem Related.trans (a : Related B s t l r) (k : Related B s t r m) :
    Related B s t l m := Padded.trans a k
theorem Related.app {n} (a : Related B s t l r) (k : Related B t u m n) :
    Related B s u (l++m) (r++n) := by
  unfold Related
  rw [schedApp,schedApp]
  exact Padded.app a k

theorem pairStep (x : Run B s b t (!b) [l]) (y : Run B s b t (!b) [r])
    (k : TileStep [l] [r]) : Related B s t l r := by
  have a := (Fixed.basic x y k).pad.frame
  have h := (normalizeRun x).symm.trans (a.trans (normalizeRun y))
  simpa [Related] using h

theorem Related.erase (h : live B s p) : Related B s s [p,rev p] [] := by
  let b := color (src p)
  have w := Run.one (singleton h) (.single h)
  have q := singleton (reverseLive h)
  rw [revSrc,colors] at q
  have z := Route.single (reverseLive h)
  rw [undoStep] at z
  have y : Run B (step s p) (!b) s b [[rev p]] := by
    simpa using Run.one q z
  have j : Fixed B s b s b [[p],[rev p]] [[],[]] :=
    .basic (w.app y) (blank2 B s b) (.upright (l:=[]) (r:=[]) p)
  have a := j.pad.trans (.idle _ _ _)
  have x := (normalizeRun a.valid.1).symm.trans (a.frame.trans (normalizeRun a.valid.2))
  simpa [Related] using x

theorem Related.like (h : live B s p) (k : live B s q) (d : apart p q)
    (e : color (src p) = color (src q)) :
    Related B s (step (step s p) q) [p,q] [q,p] := by
  have m := (twoLive h k d e).1
  have n := (twoLive k h d.symm e.symm).1
  rw [← e] at n
  obtain ⟨a,b⟩ := (Change.swap h k d).valid
  exact pairStep (.one m a) (.one n b) (.order (List.Perm.swap _ _ []))

theorem Related.swap (h : live B s p) (k : live B s q) (d : apart p q) :
    Related B s (step (step s p) q) [p,q] [q,p] := by
  by_cases e : color (src p) = color (src q)
  · exact Related.like h k d e
  have i : color (src (rev p)) = color (src q) := by
    rw [revSrc,colors]
    cases a : color (src p) <;> cases b : color (src q) <;> simp_all
  have j : apart (rev p) q := fun x hx => d x ((hitRev p x).mp hx)
  have m := Related.like (reverseLive h) (d.other k) j i
  rw [undoStep] at m
  have r := (Related.refl (.single h)).app (m.app (.refl (.single (d.symm.other h))))
  have l := (Related.erase h).app (.refl ((Change.swap h k d).valid.2))
  have a := Related.erase (reverseLive (d.symm.other h))
  rw [revInvol,swapStep s q p] at a
  have v := (Related.refl (Route.single h)).app ((Related.refl (.single (d.other k))).app a)
  rw [swapStep s q p] at r
  exact v.symm.trans (r.symm.trans l)

theorem Change.realize (e : Change B s t l r) : Related B s t l r := by
  induction e with
  | same a => exact .refl a
  | symm _ ih => exact .symm ih
  | trans _ _ a b => exact .trans a b
  | app _ _ a b => exact .app a b
  | erase h => exact .erase h
  | swap h k d => exact .swap h k d
  | face a b h k d =>
    have m := (Change.face a b h k d).valid
    exact pairStep (.one a m.1) (.one b m.2) (.plane d)

theorem physical {L R} (h : Cylinder B L) (k : Cylinder B R) (u : FloorAgree B L R) :
    Padded B color true color true L R := by
  have e := ((floorCriterion h k).mp u).realize
  exact (normalized (.actual h)).trans (Padded.trans e (normalized (.actual k)).symm)

#print axioms physical
end Torque
