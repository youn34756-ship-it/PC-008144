import Assembly
import ShortLoops
import Mathlib.Algebra.Group.Commute.Basic

namespace Torque
variable {A C : Type} [AddGroup A] [AddGroup C] {B : Board}
    {f : Bits → Hop → A} {D : List Site}

def afterMap (F : A →+ C) (f : Bits → Hop → A) : Bits → Hop → C :=
  fun s p => F (f s p)

theorem mapToken (F : A →+ C) (w : TokenLaws B f) : TokenLaws B (afterMap F f) := by
  constructor
  · intro s p h
    simp [afterMap,w.undo h]
  · intro s p q h k d
    simp only [afterMap,← map_add,w.commute h k d]
  · intro s b p q u v x y a c e
    simp only [afterMap,← map_add,w.square x y a c e]

theorem mapPath (F : A →+ C) (f : Bits → Hop → A) (s l) :
    path (afterMap F f) s l = F (path f s l) := by
  induction l generalizing s with
  | nil => simp [path]
  | cons p l ih => rw [path,path,map_add,ih];rfl

theorem Assembly.vanish (a : Assembly D) (F : Motion (disk D) →+ A)
    (flat : RimZero (disk D) (afterMap F (detector (disk D)))) (x : Motion (disk D)) :
    F x = 0 := by
  obtain ⟨L,u,rfl⟩ := ontoLoops (disk D) x
  have v := Route.loop (flattenLoop u)
  have k := a.zero (mapToken F (detectorLaws _)) flat v
  rw [mapPath,evLoop v] at k
  exact k

def Central (a : A) := ∀ x : A, AddCommute a x

def residual (T : A →+ ℤ) (a : A) (h : Central a) : A →+ A where
  toFun x := x + T x • a
  map_zero' := by simp
  map_add' x y := by
    have e : T x • a + y = y + T x • a := (h y).zsmul_left (T x)
    rw [map_add,add_zsmul,add_assoc x,add_assoc x,← add_assoc y,← e,add_assoc]

theorem residual_zero (T : A →+ ℤ) {a : A} (h : Central a) (u : T a = -1)
    (x : A) : residual T a h x = 0 ↔ ∃ n : ℤ, x = n • a := by
  change x + T x • a = 0 ↔ _
  constructor
  · intro v
    exact ⟨-T x,by rw [neg_zsmul];exact eq_neg_of_add_eq_zero_left v⟩
  · rintro ⟨n,rfl⟩
    rw [map_zsmul,u,Int.zsmul_eq_mul,Int.mul_neg_one,neg_zsmul,add_neg_cancel]

#print axioms Assembly.vanish
#print axioms residual_zero
end Torque
