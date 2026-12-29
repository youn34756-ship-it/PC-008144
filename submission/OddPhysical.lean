import OddLoop
namespace Torque
def Tiled (B : Board) (L : Levels) := matchings B true L ∧ fill B noneV L noneV
def AfterPadding (B : Board) (L R : Levels) :=
  Padded B color true (go color L.flatten) (finish true L) L R

namespace Odd
variable {D : List Site} {s t : Bits} {l r : List Hop} {L R : Levels} {B : Board} {b : Bool}
theorem trace (h : Tiled B L) :
    ready B color L.flatten ∧ same B (plug (finish true L) (go color L.flatten)) noneV := by
  have start : plug true color = noneV := by
    funext v;unfold plug noneV;cases color v <;> decide
  exact (cylinder h.1 color noneV).mp (by rw [start];exact h.2)

theorem endOf (h : Tiled (disk D) L) : Ending D (go color L.flatten) := by
  have t := (trace h).2
  cases e : finish true L
  · right;apply List.filter_congr
    intro v i
    have a := t v i
    unfold plug noneV at a
    rw [e] at a
    cases u : color v <;> cases b : go color L.flatten v <;> simp [u,b] at a ⊢
  left;apply List.filter_congr
  exact ((evenCylinder h.1 e).mp h.2).2

theorem phase {L R : Levels} (e : L.length=R.length) (b : Bool) :
    finish b L=finish b R := by
  induction L generalizing R b with
  | nil => cases R <;> simp_all
  | cons u l ih =>
    cases R with
    | nil => simp at e
    | cons v r => exact ih (by simpa using e) _

theorem commonEnd (h : Tiled B L) (k : Tiled B R) (m : L.length=R.length) :
    go color L.flatten = go color R.flatten := by
  funext x
  by_cases u : B x
  · have a := (trace h).2 x u
    have b := (trace k).2 x u
    rw [phase m true] at a
    unfold plug noneV at a b
    have f := a.trans b.symm
    generalize decide (color x=finish true R) = u' at f
    cases u' <;> cases i : go color L.flatten x <;> cases j : go color R.flatten x <;>
      simp [i,j] at f ⊢
  have idle {m} (t : ready B color m) : go color m x=color x := by
    apply skip
    suffices ∀ {s l}, ready B s l → ¬used l x from this t
    intro s l
    induction l generalizing s with
    | nil => simp [used]
    | cons p l ih =>
      rintro g ⟨q,i,r⟩
      rcases List.mem_cons.mp i with rfl|i
      · exact r.elim (fun v => u (v ▸ g.1.1)) (fun v => u (v ▸ g.1.2.1))
      exact ih g.2 ⟨q,i,r⟩
  rw [idle (trace h).1,idle (trace k).1]

theorem convert (a : Run B color true t b L) (u : Run B color true t b R)
    (v : Change B color t L.flatten R.flatten) : Padded B color true t b L R := by
  have i := (normalizeRun a).trans (Padded.trans v.realize (normalizeRun u).symm)
  have p := i.app (Padded.refl (before B t b))
  have g := (Padded.refl a).app (caps B t b)
  have h := (Padded.refl u).app (caps B t b)
  simp only [framed,show cap true=[] from rfl,List.nil_append,List.append_assoc,List.append_nil] at p g h
  exact g.symm.trans (p.trans h)

theorem cancelPaths (nd : D.Nodup) (sol : Solid D) (c : Complete nd)
    (a : Route (disk D) color t l) (b : Route (disk D) color t r) (h : Ending D t)
    (e : score l.reverse = score r.reverse) : Change (disk D) color t l r := by
  have q := labels nd sol a b h
  have i : cl (a.app b.back) = cl (b.app b.back) := by
    apply c.1
    change path (weight D) color (l ++ retrace r) / 2 =
      path (weight D) color (r ++ retrace r) / 2
    rw [pathApp,pathApp,a.ends,b.ends];omega
  have k := (clEq.mp i).app (Change.same b)
  have w := Change.cancel b.back
  rw [doubleBack] at w
  rw [List.append_assoc,List.append_assoc] at k
  simpa using (((Change.same a).app w).symm.trans (k.trans ((Change.same b).app w)))
#print axioms cancelPaths
end Odd
end Torque
