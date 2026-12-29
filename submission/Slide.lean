import Patch2
import Patch3
import Patch4

namespace Window
variable {A : Type*} [AddGroup A]

-- Slot 8 is filled by the exterior hop. Compare the labels using the
-- transport b between contexts. All equalities below are group equalities.
def Sheet (f F : Label A) (b : Nat → A) :=
  ∀ u v, v ∈ moves u → u < 256 → v < 256 → count u = 2 →
    f u v + b v = b u + F (u+256) (v+256)

theorem slide {f F : Label A} {b : Nat → A} {x y z t : Nat}
    (a : f x y + b y = b x + F (x+256) (y+256))
    (c : f y z + b z = b y + F (y+256) (z+256))
    (d : f z t + b t = b z + F (z+256) (t+256))
    (e : f t x + b x = b t + F (t+256) (x+256)) :
    circuit f x y z t + b x =
      b x + circuit F (x+256) (y+256) (z+256) (t+256) := by
  unfold circuit
  rw [add_assoc,add_assoc,add_assoc,e,← add_assoc (f z t),d,
    ← add_assoc (f y z),← add_assoc (f y z),c,
    ← add_assoc (f x y),← add_assoc (f x y),← add_assoc (f x y),a]
  simp only [add_assoc]

set_option maxRecDepth 5000 in
theorem pull {f F : Label A} {b : Nat → A}
    (h : Sheet f F b) (norm : Normal F tree3) : Borrow f := by
  obtain ⟨g, good⟩ := patch3 F norm
  have both := (good 266 (by decide)).2
  have one : circuit F 266 268 296 280 = g :=
    both (268,296,280) (by decide)
  have two : circuit F 266 274 386 322 = g :=
    both (274,386,322) (by decide)
  have p := slide (h 10 12 (by decide) (by decide) (by decide) rfl)
    (h 12 40 (by decide) (by decide) (by decide) rfl)
    (h 40 24 (by decide) (by decide) (by decide) rfl)
    (h 24 10 (by decide) (by decide) (by decide) rfl)
  have q := slide (h 10 18 (by decide) (by decide) (by decide) rfl)
    (h 18 130 (by decide) (by decide) (by decide) rfl)
    (h 130 66 (by decide) (by decide) (by decide) rfl)
    (h 66 10 (by decide) (by decide) (by decide) rfl)
  exact add_right_cancel (p.trans ((congrArg (b 10 + ·) (one.trans two.symm)).trans q.symm))

theorem withSpectator (f F : Label A) (b : Nat → A)
    (h : Normal f tree2) (norm : Normal F tree3) (comm : Sheet f F b) :
    ∃ g : A, ∀ u ∈ states 2, GoodAt f g u := patch2 f h (pull comm norm)

#print axioms withSpectator
end Window
