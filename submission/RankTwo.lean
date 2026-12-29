import OneHeight
namespace Torque
variable {B : Board} {D : List Site} {f g : Bits → Hop → ℤ} {s t : Bits} {l r : List Hop}

/-- An integer label satisfying the flip laws descends to the physical group. -/
def measureLoop (w : TokenLaws B f) : Motion B →+ ℤ where
  toFun := Quotient.lift (s:=rel B) (fun x => path f color x.val)
    (fun _ _ e => Change.sound w e)
  map_zero' := rfl
  map_add' := by
    intro x y
    refine Quotient.inductionOn₂ (s₁:=rel B) (s₂:=rel B) x y ?_
    intro a b
    change path f color (a.val ++ b.val) = path f color a.val + path f color b.val
    rw [pathApp,a.property.ends]

theorem closeValue (w : TokenLaws B f) (u : Route B color s l) (h : Route B s s r) :
    measureLoop w (cl ((u.app h).app u.back)) = path f s r := by
  have k := (Change.cancel u).sound w
  rw [pathApp,u.ends,path] at k
  change path f color ((l ++ r) ++ retrace l) = _
  rw [pathApp,(u.app h).ends,pathApp,u.ends]
  omega

theorem rankTwo (nd : D.Nodup) (F G : Motion (disk D) →+ ℤ) (x y : Motion (disk D))
    (a : F x ≠ 0) (b : F y = 0) (d : G y ≠ 0) : ¬Complete nd := by
  intro iso
  obtain ⟨v,e⟩ := iso.2 1
  have gen (z : Motion (disk D)) : z = twistHom nd z • v := by
    apply iso.1
    rw [map_zsmul,e,Int.zsmul_eq_mul,Int.mul_one]
  have l := congrArg F (gen x)
  have m := congrArg F (gen y)
  have n := congrArg G (gen y)
  rw [map_zsmul,Int.zsmul_eq_mul] at l m n
  have fv : F v ≠ 0 := by intro h;rw [h,Int.mul_zero] at l;exact a l
  have z : twistHom nd y = 0 := (Int.mul_eq_zero.mp (m.symm.trans b)).resolve_right fv
  rw [z,Int.zero_mul] at n
  exact d n

theorem obstruction (nd : D.Nodup) (w : TokenLaws (disk D) f) (v : TokenLaws (disk D) g)
    (u : Reach (disk D) s) (j : Reach (disk D) t)
    (p : Route (disk D) s s l) (q : Route (disk D) t t r)
    (a : path f s l ≠ 0) (b : path f t r = 0) (d : path g t r ≠ 0) : ¬Complete nd := by
  obtain ⟨_,i⟩ := u
  obtain ⟨_,k⟩ := j
  exact rankTwo nd (measureLoop w) (measureLoop v) (cl ((i.app p).app i.back))
    (cl ((k.app q).app k.back)) (by rw [closeValue w i p];exact a) (by rw [closeValue w k q];exact b)
    (by rw [closeValue v k q];exact d)

#print axioms obstruction
end Torque
