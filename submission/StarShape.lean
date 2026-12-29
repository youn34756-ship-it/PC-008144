import RimCluster
namespace Torque.Star
open Window
variable {A : Type} [AddGroup A] {f : Label A} {g : A}

abbrev Quad := ℕ × ℕ × ℕ × ℕ
structure Shape where
  n : ℕ
  edges : List ℕ
  faces : List Quad

def moves (S : Shape) (u : ℕ) := (S.edges.filter (Window.hop u)).map (fun e => u ^^^ e)
def weight (S : Shape) (u : ℕ) := ((List.range S.n).filter u.testBit).length
def states (S : Shape) (k : ℕ) := (List.range (2^S.n)).filter fun u => weight S u == k

def atFace (u : ℕ) (p : Quad) : List Window.Turn :=
  let (a,b,c,d) := p
  let i := u.testBit a
  let j := u.testBit b
  let k := u.testBit c
  let l := u.testBit d
  if i ^^ j ^^ k ^^ l then
    if j == k && k == l then [(Mask.jump u a b,Mask.jump u a c,Mask.jump u a d)]
    else if k == l && l == i then [(Mask.jump u b c,Mask.jump u b d,Mask.jump u b a)]
    else if l == i && i == j then [(Mask.jump u c d,Mask.jump u c a,Mask.jump u c b)]
    else [(Mask.jump u d a,Mask.jump u d b,Mask.jump u d c)]
  else []

def turns (S : Shape) (u : ℕ) := S.faces.flatMap (atFace u)
def At (S : Shape) (f : Label A) (g : A) (u : ℕ) :=
  (∀ v ∈ moves S u, ∃ n : Int, Has g f u v n) ∧
  ∀ e ∈ turns S u, circuit f u e.1 e.2.1 e.2.2 = g

structure Rules (S : Shape) (f : Label A) : Prop where
  reverse : ∀ u v, Patch.Step S.edges u v → f v u = -f u v
  tile : ∀ u v w z, Patch.Cycle S.edges u v w z → f u v + f v w = f u z + f z w

structure Mark (S : Shape) (k c : ℕ) (f : Label A) (m : ℕ → A) : Prop where
  turn : ∀ u, weight S u=k → u < 2^S.n → ∀ e ∈ turns S u,
    u.testBit c = false → Window.avoids e c → circuit f u e.1 e.2.1 e.2.2 = m u
  edge : ∀ u v, weight S u=k → u < 2^S.n → Patch.Step S.edges u v →
    u.testBit c = false → v.testBit c = false → Core.Carries (f u v) (m u) (m v)

def Offer (S : Shape) (k c : ℕ) (f : Label A) := ∃ m, Mark S k c f m
def Result (S : Shape) (k : ℕ) (f : Label A) :=
  ∃ m : ℕ → A, (∀ u ∈ states S k, ∀ e ∈ turns S u, circuit f u e.1 e.2.1 e.2.2 = m u) ∧
    ∀ u ∈ states S k, ∀ v ∈ moves S u, Core.Carries (f u v) (m u) (m v)

variable {S : Shape} {k c : ℕ}
theorem physicalRules {B : Board} {E : Patch.Frame B S.n}
    {F : Bits → Hop → A} (h : TokenLaws B F) (e : Patch.Embeds E S.edges) (s : Bits) (b : Bool) :
    Rules S (Patch.lab E F s b) :=
  ⟨fun _ _ i => Patch.inverse h (e.move s b i),fun _ _ _ _ i => e.swap s b h i⟩

theorem changedRules (h : Rules S f) (a : ℕ → A) : Rules S (change f a) := by
  constructor
  · intro u v i
    simp only [change,h.reverse _ _ i,neg_add_rev,neg_neg,add_assoc]
  intro u v w z i
  unfold change
  rw [concat,concat,h.tile _ _ _ _ i]

theorem changedMark (h : Offer S k c f) (a : ℕ → A) : Offer S k c (change f a) := by
  obtain ⟨m,r⟩ := h
  refine ⟨fun u => a u + (m u + -a u),?_⟩
  constructor
  · intro u i j e p q t
    rw [transform,r.turn u i j e p q t]
  intro u v i j p q t
  have l := r.edge u v i j p q t
  unfold Core.Carries change
  rw [concat,concat,l]

theorem resultOf {a : ℕ → A} (h : ∃ g, ∀ u ∈ states S k, At S (change f a) g u) :
    Result S k f := by
  obtain ⟨g,d⟩ := h
  refine ⟨Window.generator a g,?_,?_⟩
  · intro u i e j
    have r := (d u i).2 e j
    rw [transform] at r
    exact undoFrame _ _ _ _ r
  intro u i v j
  obtain ⟨n,b⟩ := (d u i).1 v j
  have t := undoFrame _ _ _ _ (show a u + (f u v + -a v) = n • g from b)
  have c : g + n • g = n • g + g := (AddCommute.refl g).zsmul_right n
  unfold Core.Carries generator
  rw [t]
  simp only [add_assoc,add_neg_cancel_left]
  rw [← add_assoc g,← add_assoc (n • g),c]
#print axioms resultOf
end Torque.Star
