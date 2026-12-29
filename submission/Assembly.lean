import Border
namespace Torque
variable {A : Type} [AddGroup A] {B : Board} {s : Bits} {p q r t : Hop}
    {f : Bits → Hop → A} {g : Bits → A} {D E : List Site}

def Closes (D : List Site) (p : Hop) :=
  ∀ q, src q ∈ D → dst q = dst p →
    q = p ∨ ∃ r t, Box q r t p ∧ src t ∈ D

/-- Start at one site. The first link to each new site has a parent
whose removal leaves the previous graph connected. Every further link
closes a unit square using two older edges and the first link. -/
inductive Assembly : List Site → Prop where
  | point (v) : Assembly [v]
  | reorder {D E : List Site} : D.Perm E → Assembly D → Assembly E
  | join {p : Hop} {D : List Site} : Assembly (src p::D) → (src p::D).Nodup →
      dst p ∉ (src p::D) → Connected (disk D) → Closes (src p::D) p →
      Assembly (dst p::src p::D)

theorem addTip (w : TokenLaws B f) (flat : RimZero B f)
    (inside : ∀ x ∈ D, B x) (base : src p ∈ D) (c : Closes D p)
    (e : ExactOn B f g D) (a : ExactStep B f g p) :
    ExactOn B f g (dst p::D) := by
  have incoming (q : Hop) (x : src q ∈ D) (y : dst q = dst p) : ExactStep B f g q := by
    rcases c q x y with h|⟨r,t,b,i⟩
    · exact h.symm ▸ a
    have k : dst t ∈ D := b.right.symm ▸ base
    exact fourthSide w flat b (e _ (b.start.symm ▸ x) (b.left.symm ▸ i)) (e _ i k) a
      (inside _ i) (inside _ k)
  intro q x y
  rcases List.mem_cons.mp x with x|x <;> rcases List.mem_cons.mp y with y|y
  · exact False.elim (ends q (x.trans y.symm))
  · have u := incoming (rev q) y (by rw [revDst,x])
    simpa only [revInvol] using u.reverse w
  · exact incoming _ x y
  exact e _ x y

theorem Assembly.integrate (a : Assembly D)
    (w : TokenLaws B f) (flat : RimZero B f) (inside : ∀ x ∈ D, B x) :
    ∃ g, ExactOn B f g D := by
  induction a with
  | point v =>
    refine ⟨fun _ => 0,?_⟩
    intro p x y
    simp at x y
    exact False.elim (ends p (x.trans y.symm))
  | reorder h _ ih =>
    obtain ⟨g,r⟩ := ih (fun v i => inside v (h.mem_iff.mp i))
    exact ⟨g,fun q x y => r q (h.mem_iff.mpr x) (h.mem_iff.mpr y)⟩
  | @join p D _ nd n co c ih =>
    have sub := fun v (i : v ∈ src p::D) => inside v (List.mem_cons_of_mem _ i)
    obtain ⟨g,r⟩ := ih sub
    obtain ⟨G,e,b,_⟩ := attach (p:=p) w r (fun v i => sub v (List.mem_cons_of_mem _ i))
      nd (fun m => n (List.mem_cons_of_mem _ m)) co
    exact ⟨G,addTip w flat sub (List.mem_cons_self ..) c e b⟩

theorem integratePath {l t} (e : ExactOn (disk D) f g D) (u : Reach (disk D) s)
    (v : Route (disk D) s t l) : g s + path f s l = g t := by
  induction l generalizing s with
  | nil =>
    rw [show s=t from v.ends,path,add_zero]
  | cons p l ih =>
    obtain ⟨a,b⟩ := cutRoute v
    rw [path,← add_assoc,e p a.1 a.2.1 s u a]
    exact ih ((Route.single a).reach.mp u) b

theorem Assembly.zero (a : Assembly D) {l} (w : TokenLaws (disk D) f)
    (flat : RimZero (disk D) f) (h : Route (disk D) color color l) :
    path f color l = 0 := by
  obtain ⟨g,e⟩ := a.integrate w flat (fun _ i => i)
  exact add_left_cancel ((integratePath e (Reach.start _) h).trans (add_zero _).symm)
#print axioms Assembly.zero
end Torque
