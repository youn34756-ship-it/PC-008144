import Gauge
namespace Window
variable {A : Type*} [AddGroup A] {f F : Label A} {b : Nat → A}

theorem adapt (h : Sheet f F b) (a c : Nat → A) :
    Sheet (change f a) (change F c) (fun u => a u + (b u + -c (u+256))) := by
  intro u v e r s t
  unfold change
  rw [concat,concat,h u v e r s t]

inductive Route (f : Label A) (k : Nat) : Nat → Nat → A → Prop where
  | nil (u : Nat) : Route f k u u 0
  | cons {u v w : Nat} {x : A} : u ∈ states k → v ∈ moves u →
    Route f k v w x → Route f k u w (f u v + x)

def generator (a : Nat → A) (g : A) (u : Nat) := -a u + (g + a u)

theorem undoFrame (l r x y : A) (h : l + (x + -r) = y) :
    x = -l + (y + r) := by
  rw [← h]
  simp only [add_assoc,neg_add_cancel,add_zero,neg_add_cancel_left]

theorem conjugatePower (t g : A) (n : Int) :
    -t + (n • g + t) = n • (-t + (g + t)) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [add_zsmul,add_zsmul,one_zsmul,one_zsmul,← ih]
    simp only [add_assoc,add_neg_cancel_left]
  | pred n ih =>
    rw [sub_zsmul,sub_zsmul,one_zsmul,one_zsmul,← ih]
    simp only [neg_add_rev,neg_neg,add_assoc,add_neg_cancel_left]

structure Certified (f : Label A) (k : Nat) (G : Nat → A) : Prop where
  turn : ∀ u ∈ states k, ∀ e ∈ turns u, circuit f u e.1 e.2.1 e.2.2 = G u
  carry : ∀ {u v x}, Route f k u v x → G u + x = x + G v
  cyclic : ∀ {u x}, Route f k u u x → ∃ n : Int, x = n • G u

theorem extract {a : Nat → A} {g : A} {k : Nat}
    (good : ∀ u ∈ states k, GoodAt (change f a) g u) :
    Certified f k (generator a g) := by
  have power : ∀ {u v x}, Route f k u v x → ∃ n : Int, a u + (x + -a v) = n • g := by
    intro u v x r
    induction r with
    | nil => exact ⟨0, by simp⟩
    | @cons u v w x h e _ ih =>
      obtain ⟨i,hi⟩ := (good u h).1 v e
      obtain ⟨j,hj⟩ := ih
      refine ⟨i+j,?_⟩
      rw [add_zsmul,← concat (a u) (a v) (a w),hj]
      exact congrArg (· + j • g) hi
  constructor
  · intro u h e he
    have s := (good u h).2 e he
    rw [transform] at s
    exact undoFrame _ _ _ _ s
  · intro u v x r
    obtain ⟨i,hi⟩ := power r
    have c := congrArg (fun j : Int => j • g) (Int.add_comm 1 i)
    simp only [add_zsmul,one_zsmul] at c
    rw [undoFrame _ _ _ _ hi]
    simp only [generator,add_assoc,add_neg_cancel_left,← add_assoc g (i • g),c]
  · intro u x r
    obtain ⟨i,hi⟩ := power r
    exact ⟨i,(undoFrame _ _ _ _ hi).trans (conjugatePower _ _ _)⟩

theorem three (h : Raw f) : ∃ G, Certified f 3 G := by
  obtain ⟨_,p⟩ := patch3 _ (normalize tree3OK h)
  exact ⟨_,extract p⟩
theorem four (h : Raw f) : ∃ G, Certified f 4 G := by
  obtain ⟨_,p⟩ := patch4 _ (normalize tree4OK h)
  exact ⟨_,extract p⟩
theorem two (h : Raw f) (j : Raw F) (s : Sheet f F b) : ∃ G, Certified f 2 G := by
  obtain ⟨_,p⟩ := withSpectator _ _ _ (normalize tree2OK h) (normalize tree3OK j) (adapt s _ _)
  exact ⟨_,extract p⟩

#print axioms two
#print axioms three
#print axioms four
end Window
