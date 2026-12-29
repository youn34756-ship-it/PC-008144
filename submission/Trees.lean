import Slide
namespace Window
set_option exponentiation.threshold 5000

def up (T : Nat) : Nat → Nat → Nat
  | 0,x => x
  | n+1,x => up T n (parent T x)

def shallow (T : Nat) :=
  T < 2^(9*512) ∧ parent T 0 = 0 ∧
    (List.range 512).all (fun u => up T 20 u == 0) = true

instance (T : Nat) : Decidable (shallow T) := by unfold shallow;infer_instance

theorem outside {T : Nat} (h : shallow T) (u : Nat) : up T 20 u = 0 := by
  by_cases e : u < 512
  · exact eq_of_beq ((List.all_eq_true.mp h.2.2) u (List.mem_range.mpr e))
  have p : parent T u = 0 := by
    have t : T < 2^(9*u) := Nat.lt_of_lt_of_le h.1
      (Nat.pow_le_pow_right (by decide : 2 > 0) (Nat.mul_le_mul_left 9 (Nat.le_of_not_gt e)))
    rw [parent,Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt t]
  have z : ∀ i : Nat, up T i 0 = 0 := by
    intro i
    induction i with
    | zero => rfl
    | succ n ih => rw [up,h.2.1,ih]
  exact (congrArg (up T 19) p).trans (z 19)

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
theorem tree2OK : shallow tree2 := by decide
theorem tree3OK : shallow tree3 := by decide
theorem tree4OK : shallow tree4 := by decide

#print axioms tree4OK
end Window
