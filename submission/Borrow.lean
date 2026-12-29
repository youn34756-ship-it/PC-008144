import Transport
namespace Core
variable {A V I : Type*} [AddGroup A]

/-- Difference at the source is a power of the specified loop. -/
def Modulo (g a b : A) := ∃ n : Int, a = n • g + b

namespace Modulo
variable {g h x y z t : A}
theorem refl (g x : A) : Modulo g x x := ⟨0,by simp⟩
theorem symm (u : Modulo g x y) : Modulo g y x := by
  obtain ⟨n,rfl⟩ := u
  exact ⟨-n,by simp [neg_zsmul]⟩
theorem trans (u : Modulo g x y) (v : Modulo g y z) : Modulo g x z := by
  obtain ⟨n,rfl⟩ := u
  obtain ⟨m,rfl⟩ := v
  exact ⟨n+m,by rw [add_zsmul,add_assoc]⟩
theorem app (u : Modulo g x y) (t : A) : Modulo g (x+t) (y+t) := by
  obtain ⟨n,rfl⟩ := u
  exact ⟨n,add_assoc _ _ _⟩
theorem cancel (u : Modulo g (x+t) (y+t)) : Modulo g x y := by
  obtain ⟨n,e⟩ := u
  exact ⟨n,add_right_cancel (e.trans (add_assoc _ _ _).symm)⟩
theorem lift (u : Modulo h x y) (w : Carries t g h) : Modulo g (t+x) (t+y) := by
  obtain ⟨n,rfl⟩ := u
  have j : n • g + t = t + n • h := by
    induction n using Int.induction_on with
    | zero => simp
    | succ m ih =>
      rw [add_zsmul,add_zsmul,one_zsmul,one_zsmul,add_assoc,w,← add_assoc,ih,add_assoc]
    | pred m ih =>
      have k : -g + t = t + -h := by
        apply add_left_cancel (a := g)
        rw [add_neg_cancel_left,← add_assoc,w,add_assoc,add_neg_cancel,add_zero]
      rw [sub_zsmul,sub_zsmul,one_zsmul,one_zsmul,
        add_assoc,k,← add_assoc,ih,add_assoc]
  exact ⟨n,by rw [← add_assoc,← j,add_assoc]⟩

theorem ofLoop (u : ∃ n : Int, x + -y = n • g) : Modulo g x y := by
  obtain ⟨n,e⟩ := u
  exact ⟨n,by rw [← e,add_assoc,neg_add_cancel,add_zero]⟩
end Modulo

/-- Paths in two overlapping domains. The endpoint x records the location
of one particle. A domain i forbids its entry gate. All paths start at r,
which avoids both gates. Second and third levels use one and two spectators. -/
structure Towers (r : V) (D : I → V → Prop) (P : I → V → A → Prop)
    (g : A) where
  Q : I → V → A → Prop
  R : V → A → Prop
  h : I → A
  k : A
  enter : I → V → A
  more : I → V → A
  both : V → A
  base : ∀ i, Carries (enter i r) g (h i)
  top : Carries (both r) g k
  diamond : ∀ i x, D i x → (∀ j, D j x) → enter i x + more i x = both x
  lift : ∀ i x a, P i x a → ∃ b, Q i x b ∧ a + enter i x = enter i r + b
  replace : ∀ i x, (∀ j, D j x) → ∃ b c, Q i x b ∧ R x c ∧
    b + more i x = more i r + c
  second : ∀ i x b b', Q i x b → Q i x b' → Modulo (h i) b b'
  third : ∀ x c c', R x c → R x c' → Modulo k c c'

variable {r : V} {D : I → V → Prop} {P : I → V → A → Prop} {g : A}
namespace Towers
variable (T : Towers r D P g)
include T
theorem raised (r0 : ∀ i, D i r) {i x a} (p : P i x a) (d : ∀ j, D j x) :
    ∃ c, T.R x c ∧ Modulo g (a + T.both x) (T.both r + c) := by
  obtain ⟨b,q,e⟩ := T.lift i x a p
  obtain ⟨b',c,q',u,w⟩ := T.replace i x d
  have v := ((T.second i x b b' q q').lift (T.base i)).app (T.more i x)
  rw [← e,add_assoc, T.diamond i x (d i) d, add_assoc,w,← add_assoc,
    T.diamond i r (r0 i) r0] at v
  exact ⟨c,u,v⟩

theorem overlap (r0 : ∀ i, D i r) {i j x a b} (p : P i x a) (q : P j x b)
    (domains : ∀ l, l = i ∨ l = j) (di : D i x) (dj : D j x) :
    Modulo g a b := by
  have d : ∀ l, D l x := by
    intro l
    rcases domains l with rfl|rfl <;> assumption
  obtain ⟨c,u,v⟩ := T.raised r0 p d
  obtain ⟨c',u',v'⟩ := T.raised r0 q d
  exact (v.trans (((T.third x c c' u u').lift T.top).trans v'.symm)).cancel

theorem single {i x a b} (p : P i x a) (q : P i x b) : Modulo g a b := by
  obtain ⟨c,u,e⟩ := T.lift i x a p
  obtain ⟨d,v,w⟩ := T.lift i x b q
  have z := (T.second i x c d u v).lift (T.base i)
  rw [← e,← w] at z
  exact z.cancel
end Towers
end Core
