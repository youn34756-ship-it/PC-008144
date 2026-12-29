import MaskCount
namespace Torque.Mask
open PairMoves
variable {a : Site} {s : Bits} {b : Bool} {u v : ℕ} {p : Hop}

noncomputable def index (a : Site) (s : Bits) (b : Bool) := (represent a s b).choose
theorem decode (a : Site) (s : Bits) (b : Bool) :
    read a (blank a s) b (index a s b) = s := (represent a s b).choose_spec.2
theorem limit (a : Site) (s : Bits) (b : Bool) : index a s b < 512 :=
  (represent a s b).choose_spec.1

theorem unique (h : u<512) (k : v<512) (e : read a s b u = read a s b v) : u=v := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases m : i<9
  · have d := congrFun e (pos a i)
    rw [atPos _ _ _ _ _ m,atPos _ _ _ _ _ m] at d
    cases b <;> simpa using d
  rw [high _ h i (by omega),high _ k i (by omega)]

theorem same (h : live (disk (nine a)) s p) : blank a (step s p) = blank a s := by
  funext x
  by_cases m : x ∈ nine a
  · simp [blank,m]
  have i : ¬ hit p x := by
    rintro (rfl|rfl)
    · exact m h.1
    exact m h.2.1
  simp [blank,m,step,i]

theorem trans (b : Bool) (h : live (disk (nine a)) s p) :
    Link (index a s b) (index a (step s p) b) ∧
    Act a (blank a s) b (index a s b) (index a (step s p) b) p := by
  obtain ⟨v,l,d⟩ := encodeMove (a:=a) (s:=blank a s) (u:=index a s b) (b:=b) (p:=p)
    (by rw [decode]; exact h)
  have k := decode a (step s p) b
  rw [same h] at k
  have m := d.eq
  rw [decode] at m
  have w := unique (small l (limit _ _ _)) (limit _ _ _) (m.symm.trans k.symm)
  rw [← w]
  exact ⟨l,d⟩

def inverted (n : ℕ) := decide (4<n)
def size (n : ℕ) := if 4<n then 9-n else n
theorem state (a : Site) (s : Bits) (n : ℕ) (k : num (nine a) s = n) (_l : 0<n) :
    index a s (inverted n) ∈ Window.states (size n) := by
  have i := total a (blank a s) (inverted n) (index a s (inverted n))
  rw [decode,k] at i
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr (limit _ _ _),beq_iff_eq.mpr ?_⟩
  unfold size
  by_cases d : 4<n <;> simp only [inverted,decide_eq_true_eq,d,↓reduceIte] at i ⊢ <;> omega
#print axioms trans
end Torque.Mask
