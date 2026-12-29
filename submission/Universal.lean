import Routes
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Data.Quot

namespace Torque
def Based (B : Board) := {l // Route B color color l}
variable {B : Board}
instance rel (B : Board) : Setoid (Based B) where
  r l r := Change B color color l.val r.val
  iseqv := ⟨fun l => .same l.property,fun h => Change.symm h,fun a b => Change.trans a b⟩

def Motion (B : Board) := Quotient (rel B)
def cl {l} (a : Route B color color l) : Motion B := Quotient.mk (rel B) ⟨l,a⟩
instance (B : Board) : Zero (Motion B) := ⟨cl (Route.nil B color)⟩
instance (B : Board) : Neg (Motion B) where
  neg := Quotient.map (sa:=rel B) (sb:=rel B) (fun a => ⟨_,a.property.back⟩)
    (fun _ _ h => Change.flip h)
instance (B : Board) : Add (Motion B) where
  add := Quotient.map₂ (sa:=rel B) (sb:=rel B) (sc:=rel B)
    (fun a b => ⟨_,a.property.app b.property⟩) (fun _ _ h _ _ k => Change.app h k)

theorem clEq {l r} {a : Route B color color l} {b : Route B color color r} :
    cl a = cl b ↔ Change B color color l r :=
  ⟨fun e => Quotient.exact e,fun h => Quotient.sound h⟩
theorem clAdd {l r} (a : Route B color color l) (b : Route B color color r) :
    cl a + cl b = cl (a.app b) := rfl

instance (B : Board) : AddGroup (Motion B) := by
  apply AddGroup.ofLeftAxioms
  · intro a b c
    refine Quotient.inductionOn₃ (s₁:=rel B) (s₂:=rel B) (s₃:=rel B) a b c ?_
    intro u v w
    change cl ((u.property.app v.property).app w.property) = cl (u.property.app (v.property.app w.property))
    apply clEq.mpr
    rw [List.append_assoc]
    exact .same (u.property.app (v.property.app w.property))
  · intro a
    refine Quotient.inductionOn (s:=rel B) a ?_
    intro u;rfl
  · intro a
    refine Quotient.inductionOn (s:=rel B) a ?_
    intro u
    change cl (u.property.back.app u.property) = cl (Route.nil B color)
    apply clEq.mpr
    have k := Change.cancel u.property.back
    rw [doubleBack] at k;exact k

def Reach (B : Board) (s : Bits) : Prop := ∃ l, Route B color s l
variable {s t u : Bits} {l r : List Hop}
theorem Route.reach (a : Route B s t l) : Reach B s ↔ Reach B t :=
  ⟨fun ⟨_,p⟩ => ⟨_,p.app a⟩,fun ⟨_,p⟩ => ⟨_,p.app a.back⟩⟩
theorem Reach.start (B) : Reach B color := ⟨_,.nil _ _⟩
open scoped Classical
noncomputable def lead (B : Board) (s : Bits) : List Hop :=
  if s=color then [] else if h : Reach B s then h.choose else []
theorem leadOk (h : Reach B s) : Route B color s (lead B s) := by
  unfold lead
  split
  · subst s;exact .nil _ _
  · exact h.choose_spec

noncomputable def readPath (B : Board) (s t : Bits) (l : List Hop) : Motion B :=
  if h : Reach B s ∧ Route B s t l then
    cl (((leadOk h.1).app h.2).app (leadOk (h.2.reach.mp h.1)).back)
  else 0

theorem readMove (a : Change B s t l r) : readPath B s t l = readPath B s t r := by
  obtain ⟨x,y⟩ := a.valid
  by_cases k : Reach B s
  · rw [readPath,readPath,dite_eq_left (And.intro k x),dite_eq_left (And.intro k y)]
    exact clEq.mpr (((Change.same (leadOk k)).app a).app (.same (leadOk (x.reach.mp k)).back))
  · simp [readPath,k]

theorem readJoin (a : Route B s t l) (b : Route B t u r) :
    readPath B s t l + readPath B t u r = readPath B s u (l++r) := by
  by_cases k : Reach B s
  · have y := a.reach.mp k
    rw [readPath,readPath,readPath,dite_eq_left (And.intro k a),dite_eq_left (And.intro y b),
      dite_eq_left (And.intro k (a.app b)),clAdd]
    apply clEq.mpr
    have c := Change.cancel (leadOk y).back
    rw [doubleBack] at c
    have w := ((Change.same ((leadOk k).app a)).app c).app
      (.same (b.app (leadOk (b.reach.mp y)).back))
    simpa only [List.append_assoc,List.nil_append] using w
  · have j := mt a.reach.mpr k
    simp [readPath,k,j]

theorem readEmpty (B s) : readPath B s s [] = 0 := by
  have e := readJoin (Route.nil B s) (Route.nil B s)
  simpa using e
theorem readBase (a : Route B color color l) : readPath B color color l = cl a := by
  rw [readPath,dite_eq_left (And.intro (Reach.start _) a)]
  apply clEq.mpr
  simpa [lead,retrace] using Change.same a

noncomputable def detector (B : Board) (s : Bits) (p : Hop) :=
  readPath B s (step s p) [p]
theorem detectRoute (a : Route B s t l) :
    path (detector B) s l = readPath B s t l := by
  induction l generalizing s with
  | nil =>
    have e : s=t := a.ends
    subst t;exact (readEmpty B s).symm
  | cons p l ih =>
    obtain ⟨x,y⟩ := cutRoute a
    rw [path,ih y];exact readJoin (.single x) y

theorem detectChange (a : Change B s t l r) :
    path (detector B) s l = path (detector B) s r := by
  rw [detectRoute a.valid.1,detectRoute a.valid.2,readMove a]

theorem detectorLaws (B : Board) : TokenLaws B (detector B) := by
  constructor
  · intro s p e
    have h := detectChange (Change.erase e)
    simp only [path,add_zero] at h
    exact eq_neg_of_add_eq_zero_right h
  · intro s p q e g a
    simpa only [path,add_zero] using detectChange (Change.swap e g a)
  · intro s b p q u v p1 p2 a1 a2 e
    simpa only [path,add_zero] using detectChange (Change.face p1 p2 a1 a2 e)

theorem universal (a : Loop B l) (b : Loop B r) :
    TokenAgree B l r ↔ Change B color color l r := by
  constructor
  · intro u
    have e := u (Motion B) (detector B) (detectorLaws B)
    rw [detectRoute (Route.loop a),detectRoute (Route.loop b),
      readBase (Route.loop a),readBase (Route.loop b)] at e
    exact clEq.mp e
  · exact fun e _ _ _ h => e.sound h

theorem floorCriterion {L R} (a : Cylinder B L) (b : Cylinder B R) :
    FloorAgree B L R ↔ Change B color color L.flatten R.flatten :=
  (compare a b).trans (universal (flattenLoop a) (flattenLoop b))
#print axioms floorCriterion
end Torque
