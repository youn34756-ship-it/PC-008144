import Back
namespace Torque

/-- Compare by all group-valued normalized labels. The quantifier includes
the loop group itself, without a commutativity hypothesis. -/
def FloorAgree (B : Board) (L R : List (List Hop)) :=
  ∀ (A : Type) [AddGroup A] (w : Bits → List Hop → A), FloorLaws B w →
    floors w color L = floors w color R

def TokenAgree (B : Board) (l r : List Hop) :=
  ∀ (A : Type) [AddGroup A] (f : Bits → Hop → A), TokenLaws B f →
    path f color l = path f color r

def Cylinder (B : Board) (L : List (List Hop)) :=
  matchings B true L ∧ finish true L = true ∧ fill B noneV L noneV

def Loop (B : Board) (l : List Hop) :=
  ready B color l ∧ same B (go color l) color

theorem flattenLoop {B L} (h : Cylinder B L) : Loop B L.flatten :=
  (evenCylinder h.1 h.2.1).mp h.2.2

theorem pathEdge {A : Type} [AddGroup A] (f : Bits → Hop → A) :
    edge (path f) = f := by
  funext s p
  simp [edge,path]

theorem compare {B L R} (h : Cylinder B L) (k : Cylinder B R) :
    FloorAgree B L R ↔ TokenAgree B L.flatten R.flatten := by
  have a := (flattenLoop h).1
  have b := (flattenLoop k).1
  constructor
  · intro e A inst f u
    have j := u.toFloor
    have g := e A _ j
    rwa [j.flatten h.1 a,j.flatten k.1 b,pathEdge] at g
  · intro e A inst w u
    rw [u.flatten h.1 a,u.flatten k.1 b]
    exact e A _ (floorToToken u)

theorem realizesAll (B : Board) (l : List Hop) :
    Loop B l ↔ ∃ L, Cylinder B L ∧ L.flatten = l := by
  constructor
  · rintro ⟨h,k⟩
    obtain ⟨a,b,c,d⟩ := realization h k
    exact ⟨_,⟨a,b,d⟩,c⟩
  · rintro ⟨L,h,rfl⟩;exact flattenLoop h

theorem canonical {B L} (h : Cylinder B L) :
    Cylinder B (schedule L.flatten) ∧ FloorAgree B L (schedule L.flatten) := by
  obtain ⟨a,b,c,d⟩ := realization (flattenLoop h).1 (flattenLoop h).2
  have u : Cylinder B (schedule L.flatten) := ⟨a,b,d⟩
  refine ⟨u,(compare h u).mpr ?_⟩
  rw [c]
  exact fun _ _ _ _ => rfl

#print axioms compare
#print axioms realizesAll
#print axioms canonical
end Torque
