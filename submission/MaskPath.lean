import MaskIndex
namespace Torque.Mask
open PairMoves
open scoped Classical
variable {a : Site} {s t : Bits} {b : Bool} {p : Hop} {l : List Hop}
    {G : Type} [AddGroup G] {B : Board} {f : Bits → Hop → G} {n : ℕ}

theorem tracePath (f : Bits → Hop → G) (r : Route (disk (nine a)) s t l)
    (h : num (nine a) s = n) (d : 0<n) :
    Window.Route (label f a (blank a s) (inverted n)) (size n)
      (index a s (inverted n)) (index a t (inverted n)) (path f s l) := by
  induction l generalizing s with
  | nil =>
    rw [show s=t from r.ends]
    exact .nil _
  | cons p l ih =>
    obtain ⟨x,y⟩ := cutRoute r
    have c : num (nine a) s = num (nine a) (step s p) := (Route.single x).count (nineND a)
    have k := ih y (c.symm.trans h)
    rw [same x] at k
    obtain ⟨m,w⟩ := trans (inverted n) x
    have j := Window.Route.cons (state a s n h d) ((moveIff _ _).mpr m) k
    rw [w.value,decode] at j
    exact j

noncomputable def gen (F : Window.Label G) (k : ℕ) : ℕ → G :=
  if h : ∃ g, Window.Certified F k g then h.choose else fun _ => 0

theorem genSpec {F : Window.Label G} {k : ℕ} (h : ∃ g, Window.Certified F k g) :
    Window.Certified F k (gen F k) := by
  rw [gen,dite_eq_left h];exact h.choose_spec

noncomputable def value (f : Bits → Hop → G) (s : Bits) (a : Site) : G :=
  let n := num (nine a) s
  gen (label f a (blank a s) (inverted n)) (size n) (index a s (inverted n))

def Ready (f : Bits → Hop → G) (s : Bits) (a : Site) :=
  let n := num (nine a) s
  ∃ g, Window.Certified (label f a (blank a s) (inverted n)) (size n) g

theorem readyMiddle (h : TokenLaws B f) (i : Covers B a) (d : occupied 3 6 a s) :
    Ready f s a := by
  apply middle h i
  unfold occupied at d
  unfold size;split <;> omega

theorem carry (j : Ready f s a) (r : Route (disk (nine a)) s t l) (d : 0 < num (nine a) s) :
    Core.Carries (path f s l) (value f s a) (value f t a) := by
  have e : blank a t = blank a s := by
    funext x
    by_cases m : x ∈ nine a
    · simp [blank,m]
    simp [blank,m,r.outside x m]
  have c : num (nine a) s = num (nine a) t := r.count (nineND a)
  unfold Core.Carries value
  rw [e,← c]
  exact (genSpec j).carry (tracePath f r rfl d)

theorem cyclic (j : Ready f s a) (r : Route (disk (nine a)) s s l) (d : 0 < num (nine a) s) :
    ∃ z : ℤ, path f s l = z • value f s a :=
  (genSpec j).cyclic (tracePath f r rfl d)

theorem centralWindow {D : List Site} (i : WindowAt D a) (d : occupied 3 6 a s) :
    Ready (detector (disk D)) s a :=
  readyMiddle (detectorLaws _) (fun _ m => nineSub i m) d
#print axioms centralWindow
#print axioms carry
#print axioms cyclic
end Torque.Mask
