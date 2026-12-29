import Delay
namespace Torque
def cap : Bool → Levels
  | true => []
  | false => [[]]
def framed (b : Bool) (L : Levels) (c : Bool) := cap b ++ L ++ cap c

variable {B : Board} {s t u : Bits} {b c d : Bool} {L R M N : Levels} {l r : List Hop}

theorem before (B s b) : Run B s true s b (cap b) := by
  cases b
  · exact .blank _ _ _
  · exact .idle _ _ _
theorem after (B s b) : Run B s b s true (cap b) := by
  cases b
  · exact .blank _ _ _
  · exact .idle _ _ _
theorem caps (B s b) : Padded B s b s b (cap b ++ cap b) [] := by
  cases b
  · exact .idle _ _ _
  · exact .refl (.idle _ _ _)

theorem Padded.frame (a : Padded B s b t c L R) :
    Padded B s true t true (framed b L c) (framed b R c) :=
  ((Padded.refl (before B s b)).app a).app (.refl (after B t c))
theorem frameJoin (a : Run B s b t c L) (k : Run B t c u d M) :
    Padded B s true u true (framed b L c ++ framed c M d) (framed b (L++M) d) := by
  have m := ((Padded.refl a).app (caps B t c)).app (.refl k)
  simpa only [framed,List.append_assoc,List.nil_append] using m.frame

theorem schedApp (l r) : schedule (l++r) = schedule l ++ schedule r := by
  induction l with
  | nil => rfl
  | cons p t ih =>
    cases c : color (src p) <;> simp [schedule,c,ih]
theorem Run.sched (a : Route B s t l) : Run B s true t true (schedule l) :=
  ⟨scheduled a.valid,(timetable l).2,by rw [(timetable l).1];exact a⟩

theorem normalizeOne (a : layer B b l) (x : Route B s t l) :
    Padded B s true t true (framed b [l] (!b)) (schedule l) := by
  induction l generalizing s with
  | nil =>
    have j : s=t := x.ends
    subst t
    cases b <;> exact Padded.idle B s true
  | cons p l ih =>
    have v := layerCut (l:=[p]) (r:=l) a
    obtain ⟨i,j⟩ := cutRoute x
    have c := (a.2 p (by simp)).2.2
    have w : framed b [[p]] (!b) = schedule [p] := by
      cases b <;> simp [framed,cap,schedule,c]
    have y := (delayPart (l:=[p]) (r:=l) a x).pad
    have z := (Padded.idle B s b).app (.refl (Run.one a x))
    have e := (y.trans z).symm.frame
    have f := ih v.2 j
    have q := (Padded.refl (Run.sched (Route.single i))).app f
    have h : framed b [[p],[],l] (!b) = framed b [[p]] (!b) ++ framed b [l] (!b) := by
      cases b <;> rfl
    change Padded B s true t true (framed b [p::l] (!b)) (schedule ([p]++l))
    rw [schedApp]
    exact e.trans (by rw [h,w];exact q)

theorem normalizeRun (a : Run B s b t c L) :
    Padded B s true t true (framed b L c) (schedule L.flatten) := by
  induction L generalizing b s with
  | nil =>
    have h : s=t := a.route.ends
    have k : b=c := a.phase
    subst t;subst c
    cases b
    · exact .idle _ _ _
    · exact .refl (.idle _ _ _)
  | cons l m ih =>
    obtain ⟨x,y,z⟩ := cutRun a
    have h := frameJoin (.one x y) z
    have j := (normalizeOne x y).app (ih z)
    rw [List.flatten_cons,schedApp]
    exact h.symm.trans j

theorem normalized (a : Run B s true t true L) :
    Padded B s true t true L (schedule L.flatten) := by
  simpa [framed,cap] using normalizeRun a
#print axioms normalized
end Torque
