import MaskActive
namespace Torque.Outer
open PairMoves
variable {A B C K : Board} {s t u v : Bits} {l m : List Hop} {x y z : Site}
    {L : Bits → Motion B}

def In (A B : Board) := ∀ x, A x → B x
def Split (A C : Board) := ∀ x, A x → ¬C x

theorem square (h : Route A s t l) (k : Route C s u m)
    (i : In A B) (j : In C B) (d : Split A C) :
    ∃ v, Route C t v m ∧ Route A u v l ∧
      path (detector B) s l + path (detector B) t m =
      path (detector B) s m + path (detector B) u l := by
  induction m generalizing s t with
  | nil =>
    rw [show s=u from k.ends] at h ⊢
    exact ⟨t,.nil _ _,h,by simp [path]⟩
  | cons p m ih =>
    obtain ⟨g,r⟩ := cutRoute k
    have n : ∀ x, A x → ¬hit p x := by
      rintro x a (rfl|rfl)
      · exact d _ a g.1
      exact d _ a g.2.1
    have f : live B s p := ⟨j _ g.1,j _ g.2.1,g.2.2⟩
    obtain ⟨h',e⟩ := shift h n i f
    obtain ⟨w,o,b,c⟩ := ih h' r
    have gp : live C t p := by
      refine ⟨g.1,g.2.1,?_,?_⟩
      · rw [← h.outside _ (fun a => d _ a g.1)];exact g.2.2.1
      rw [← h.outside _ (fun a => d _ a g.2.1)];exact g.2.2.2
    refine ⟨w,⟨⟨gp,o.valid⟩,o.ends⟩,b,?_⟩
    simp only [path]
    rw [← add_assoc,e,add_assoc,c,add_assoc]

def OnMixed (B K : Board) (L : Bits → Motion B) :=
  ∀ {s p}, Reach B s → live B s p → Mixed K s → Mixed K (step s p) →
    Core.Carries (detector B s p) (L s) (L (step s p))

theorem fixedPath (h : OnMixed B K L) (i : In A B)
    (r : Route A s t l) (a : Reach B s)
    (f : K x) (g : K y) (mx : ¬A x) (my : ¬A y) (e : s x ≠ s y) :
    Core.Carries (path (detector B) s l) (L s) (L t) := by
  induction l generalizing s with
  | nil => rw [show s=t from r.ends];simp [Core.Carries,path]
  | cons p l ih =>
    obtain ⟨m,v⟩ := cutRoute r
    have j : live B s p := ⟨i _ m.1,i _ m.2.1,m.2.2⟩
    have q : step s p x ≠ step s p y := by
      rw [← (Route.single m).outside _ mx,← (Route.single m).outside _ my];exact e
    exact Core.compose (h a j (Mask.diffMixed f g e) (Mask.diffMixed f g q))
      (ih v ((Route.single j).reach.mp a) q)

def blank (K : Board) (s : Bits) := ∀ x, K x → ∀ y, K y → s x = s y

theorem blankOf (h : ¬ Mixed K s) : blank K s :=
  fun _ i _ j => by by_contra d;exact h (Mask.diffMixed i j d)

def rich (K : Board) := ∀ x y : Site, ∃ z, K z ∧ z≠x ∧ z≠y

theorem keepOther (k : rich K) (h : blank K s) (n : Mixed K t)
    (f : K x) (e : x ≠ y)
    (p : ∀ z, K z → A z → z=x) (q : ∀ z, K z → C z → z=y)
    (a : Route A s t l) (c : Route C t u m) (j : In C B) (v : Reach B t)
    (g : OnMixed B K L) : Core.Carries (path (detector B) t m) (L t) (L u) := by
  obtain ⟨z,o,i,b⟩ := k x y
  apply fixedPath g j c v f o (fun w => e (q _ f w)) (fun w => b (q _ o w))
  intro d
  have eq (v) (r : K v) : t v = t z := by
    by_cases m : v=x
    · rw [m,d]
    rw [← a.outside _ (fun w => m (p _ r w)),← a.outside _ (fun w => i (p _ o w)),h _ r _ o]
  obtain ⟨⟨v,i,j⟩,w,r,b⟩ := n
  rw [eq v i,← eq w r,b] at j
  contradiction
#print axioms square
#print axioms keepOther
end Torque.Outer
