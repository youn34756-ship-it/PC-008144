import Realize
namespace Torque
variable {B : Board} {s t : Bits} {b c : Bool} {L R : Levels}
variable {A : Type} [AddGroup A] {f : Bits → Hop → A}

theorem localSound (a : Run B s b t c L) (k : Run B s b t c R) (u : TileStep L R)
    (h : TokenLaws B f) : path f s L.flatten = path f s R.flatten := by
  cases u with
  | order p =>
    have r := a.route.valid
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil] at r ⊢
    exact (h.reorder p a.matching.1.1 r).1
  | @upright l r p =>
    have i := a.route.valid
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil,List.append_assoc,
      List.singleton_append] at i ⊢
    exact (h.erase (l:=l) (p:=p) r i).1
  | @plane p q u v l e =>
    have x := a.route.valid
    have y := k.route.valid
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil] at x y ⊢
    have i := (layerCut (l:=[p,q]) (r:=l) a.matching.1).1
    have j := (layerCut (l:=[u,v]) (r:=l) k.matching.1).1
    exact (h.replace l i j ((readyAppend B s [p,q] l).mp x).1
      ((readyAppend B s [u,v] l).mp y).1 e).1

theorem Fixed.sound (e : Fixed B s b t c L R) (h : TokenLaws B f) :
    path f s L.flatten = path f s R.flatten := by
  induction e with
  | basic a k u => exact localSound a k u h
  | stay => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ a k => exact a.trans k
  | app x _ a k =>
    rw [List.flatten_append,List.flatten_append,pathApp,pathApp,
      x.valid.1.route.ends,x.valid.2.route.ends,a,k]

theorem padsFlat (n : Nat) : (pads n).flatten = [] := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem Padded.sound (e : Padded B s b t c L R) (h : TokenLaws B f) :
    path f s L.flatten = path f s R.flatten := by
  obtain ⟨_,_,v⟩ := e
  simpa only [List.flatten_append,padsFlat,List.append_nil] using v.sound h

def Linked (B : Board) (L R : Levels) := Padded B color true color true L R

theorem byLabels (h : Cylinder B L) (k : Cylinder B R) :
    Linked B L R ↔ TokenAgree B L.flatten R.flatten := by
  constructor
  · exact fun e _ _ _ u => Padded.sound e u
  · exact fun e => physical h k ((compare h k).mpr e)

theorem byWords (h : Cylinder B L) (k : Cylinder B R) :
    Linked B L R ↔ Change B color color L.flatten R.flatten :=
  (byLabels h k).trans (universal (flattenLoop h) (flattenLoop k))

theorem invariant {D : List Site} (nd : D.Nodup) (e : Linked (disk D) L R) :
    twist L = twist R := by
  obtain ⟨a,k⟩ := Padded.valid e
  exact agreeTwist nd a.cylinder k.cylinder
    ((compare a.cylinder k.cylinder).mpr ((byLabels a.cylinder k.cylinder).mp e))

def element (h : Cylinder B L) := cl (Route.loop (flattenLoop h))
theorem isoLoops (h : Cylinder B L) (k : Cylinder B R) :
    Linked B L R ↔ element h = element k := (byWords h k).trans clEq.symm
theorem ontoLoops (B : Board) (g : Motion B) :
    ∃ L, ∃ h : Cylinder B L, element h = g := by
  refine Quotient.inductionOn (s:=rel B) g ?_
  intro l
  have r := Run.sched l.property
  refine ⟨_,r.cylinder,?_⟩
  change element _ = cl l.property
  unfold element
  apply clEq.mpr
  rw [(timetable l.val).1]
  exact .same l.property

theorem elementStack (h : Cylinder B L) (k : Cylinder B R) :
    ∃ a : Cylinder B (L++R), element a = element h + element k := by
  refine ⟨((Run.actual h).app (Run.actual k)).cylinder,?_⟩
  unfold element
  rw [clAdd]
  apply clEq.mpr
  rw [List.flatten_append]
  exact .same ((Run.actual h).route.app (Run.actual k).route)
#print axioms isoLoops
#print axioms invariant
#print axioms ontoLoops
#print axioms elementStack
end Torque
