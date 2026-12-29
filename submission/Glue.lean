import Borrow
namespace Core
variable {A V I : Type*} [AddGroup A]

inductive Journey (E : V → V → A → Prop) (r : V) : V → A → Prop where
  | nil : Journey E r r 0
  | snoc {x y a b} : Journey E r x a → E x y b → Journey E r y (a+b)

structure Cover (r : V) (D : I → V → Prop) (P : I → V → A → Prop)
    (E : V → V → A → Prop) : Prop where
  start : ∀ i, D i r
  empty : ∀ i, P i r 0
  connected : ∀ i x, D i x → ∃ a, P i x a
  edge : ∀ x y b, E x y b → ∃ i, D i x ∧ D i y
  extend : ∀ i x y a b, D i x → D i y → P i x a → E x y b → P i y (a+b)
  two : ∀ i j : I, i ≠ j → ∀ l, l = i ∨ l = j

variable {r : V} {D : I → V → Prop} {P : I → V → A → Prop} {g : A}
    {E : V → V → A → Prop}

theorem shorten (T : Towers r D P g) (C : Cover r D P E)
    {x a} (j : Journey E r x a) :
    ∀ i b, D i x → P i x b → Modulo g a b := by
  induction j with
  | nil =>
    intro i b _ p
    exact T.single (C.empty i) p
  | @snoc x y a b _ e ih =>
    intro i c di q
    obtain ⟨l,u,v⟩ := C.edge _ _ _ e
    obtain ⟨d,p⟩ := C.connected l _ u
    have t := C.extend _ _ _ _ _ u v p e
    apply ((ih l d u p).app b).trans
    by_cases eq : l = i
    · subst l; exact T.single t q
    exact T.overlap C.start t q (C.two _ _ eq) v di

theorem oneParticle [Nonempty I] (T : Towers r D P g) (C : Cover r D P E)
    {a} (j : Journey E r r a) : ∃ n : Int, a = n • g := by
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨n,e⟩ := shorten T C j i 0 (C.start i) (C.empty i)
  exact ⟨n,e.trans (add_zero _)⟩

#print axioms oneParticle
end Core
