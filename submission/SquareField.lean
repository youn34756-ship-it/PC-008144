import Parity
namespace Torque

def atSite (u v : Site) : Int := if u=v then 1 else 0
def endsAt (p : Hop) (v : Site) := atSite (src p) v + atSite (dst p) v

theorem unitDir (d : Dir) :
    (dx d = 1 ∧ dy d = 0) ∨ (dx d = -1 ∧ dy d = 0) ∨
    (dx d = 0 ∧ dy d = 1) ∨ (dx d = 0 ∧ dy d = -1) := by
  cases d <;> decide

theorem directionTest : ∀ p q u v : Dir,
    dx p + dx q = dx u + dx v → dy p + dy q = dy u + dy v →
    ¬ (dx p=dx u ∧ dy p=dy u) → ¬ (dx p=dx v ∧ dy p=dy v) →
    dy p ≠ 0 ∨ dy q ≠ 0 →
    dx p=0 ∧ dx q=0 ∧ dy p ≠ 0 ∧ dy q = -dy p ∧ dy v=0 ∧ (dx v=1 ∨ dx v= -1) := by
  intro p q u v;cases p <;> cases q <;> cases u <;> cases v <;> decide

theorem squareShape {p q u v : Hop} (a : apart p q) (e : rewired p q u v)
    (l : dy p.d ≠ 0 ∨ dy q.d ≠ 0) :
    dx p.d=0 ∧ dx q.d=0 ∧ dy p.d ≠ 0 ∧ dy q.d = -dy p.d ∧
      q.y=p.y+dy p.d ∧ (q.x = p.x+1 ∨ q.x=p.x-1) := by
  have b : src p ≠ src q := fun h => a _ (Or.inl h) (Or.inl rfl)
  have c : dst p ≠ dst q := fun h => a _ (Or.inr h) (Or.inr rfl)
  simp only [rewired,Ne,src,dst,Prod.mk.injEq] at b c e
  have r := directionTest p.d q.d u.d v.d (by omega) (by omega) (by omega) (by omega) l
  omega

theorem sideBar {x u : Int} (n : u=x+1 ∨ u=x-1) (w : Int) :
    side w x - side w u = side u x * ((if x=w then 1 else 0)+(if u=w then 1 else 0)) := by
  unfold side;split_ifs <;> omega

theorem endBar (p : Hop) (i : dx p.d = 0) (x y : Int) :
    endsAt p (x,y) = (if p.x=x then 1 else 0)*(atRow y p.y + atRow y (p.y+dy p.d)) := by
  simp only [endsAt,atSite,src,dst,Prod.mk.injEq,i,Int.add_zero,atRow]
  split_ifs <;> omega

theorem squareField {p q u v : Hop} (a : apart p q) (e : rewired p q u v) :
    pot q (dst p) = pot q (src p) ∧
    ∃ z : Int, ∀ w, pot p w + pot q w = z * (endsAt p w + endsAt q w) := by
  by_cases l : dy p.d ≠ 0 ∨ dy q.d ≠ 0
  · obtain ⟨i,j,h,k,m,n⟩ := squareShape a e l
    constructor
    · simp [dst,src,pot,i,k,m,atRow,add_comm,add_assoc,h]
    refine ⟨side q.x p.x * dy p.d,?_⟩
    rintro ⟨x,y⟩
    rw [endBar p i,endBar q j]
    simp only [pot,k,m,Int.add_neg_cancel_right]
    rw [Int.add_comm (atRow y (p.y + dy p.d)) (atRow y p.y), Int.neg_mul, Int.mul_neg,
      ← Int.sub_eq_add_neg,← Int.sub_mul,sideBar n,← Int.add_mul]
    rw [Int.mul_assoc,Int.mul_left_comm _ (dy p.d),Int.mul_assoc]
  · have l : dy p.d = 0 ∧ dy q.d = 0 := by omega
    exact ⟨by simp [pot,l.2],0,fun w => by simp [pot,l.1,l.2]⟩

end Torque
