import MaskAlt
namespace Window
variable {A : Type} [AddGroup A] {f F : Label A} {b : ℕ → A} {c : ℕ}

theorem twoAlt (h : Raw f) (m : Borrow f ∨ Alt2 f ∨ Alt6 f) :
    ∃ g, Certified f 2 g := by
  have n := normalize tree2OK h
  let a := frame f tree2 20
  have k : Borrow (change f a) := by
    rcases m with i|i|i
    · unfold Borrow at *
      rw [transform,transform,i]
    · apply restore2 _ n
      unfold Alt2 at *
      rw [transform,transform,i]
    apply restore6 _ n
    unfold Alt6 at *
    rw [transform,transform,i]
  obtain ⟨_,p⟩ := patch2 _ n k
  exact ⟨_,extract p⟩

def SheetAt (f F : Label A) (b : ℕ → A) (c : ℕ) :=
  ∀ u v, v ∈ moves u → u.testBit c = false → v.testBit c = false →
    f u v + b v = b u + F (u ^^^ 2^c) (v ^^^ 2^c)

def arc (c u v : ℕ) : Prop := v ∈ moves u ∧ u.testBit c = false ∧ v.testBit c = false
instance (c u v : ℕ) : Decidable (arc c u v) := by unfold arc;infer_instance
def liftable (c u v w z : ℕ) := arc c u v ∧ arc c v w ∧ arc c w z ∧ arc c z u ∧
    (u ^^^ 2^c) ∈ states 3 ∧
    (v ^^^ 2^c,w ^^^ 2^c,z ^^^ 2^c) ∈ turns (u ^^^ 2^c)
instance (c u v w z : ℕ) : Decidable (liftable c u v w z) := by unfold liftable;infer_instance

theorem liftAt (s : SheetAt f F b c) {g : ℕ → A} (j : Certified F 3 g)
    (u v w z : ℕ) (h : liftable c u v w z) :
    circuit f u v w z + b u = b u + g (u ^^^ 2^c) := by
  obtain ⟨m,n,o,p,i,r⟩ := h
  have a (x y : ℕ) (h : arc c x y) := s x y h.1 h.2.1 h.2.2
  have e := j.turn _ i _ r
  change circuit F _ _ _ _ = _ at e
  rw [← e]
  unfold circuit
  rw [add_assoc,add_assoc,add_assoc,a z u p,← add_assoc (f w z),a w z o,
    ← add_assoc (f v w),← add_assoc (f v w),a v w n,
    ← add_assoc (f u v),← add_assoc (f u v),← add_assoc (f u v),a u v m]
  simp only [add_assoc]

set_option maxRecDepth 5000 in
theorem usingCorner (h : Raw f) (t : Raw F) (s : SheetAt f F b c)
    (i : c=0 ∨ c=2 ∨ c=6 ∨ c=8) : ∃ g, Certified f 2 g := by
  obtain ⟨g,j⟩ := three t
  have e (u v w z x y r : ℕ) (a : liftable c u v w z) (d : liftable c u x y r) :
      circuit f u v w z = circuit f u x y r :=
    add_right_cancel ((liftAt s j _ _ _ _ a).trans (liftAt s j _ _ _ _ d).symm)
  apply twoAlt h
  rcases i with rfl|rfl|rfl|rfl
  · left;exact e _ _ _ _ _ _ _ (by decide) (by decide)
  · right;left;exact e _ _ _ _ _ _ _ (by decide) (by decide)
  · right;right;exact e _ _ _ _ _ _ _ (by decide) (by decide)
  left;exact e _ _ _ _ _ _ _ (by decide) (by decide)
#print axioms usingCorner
end Window
