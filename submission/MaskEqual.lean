import MaskGates
namespace Torque.Mask
open PairMoves
variable {D : List Site} {a : Site} {s t : Bits} {b : Bool} {i j k : ℕ} {p q : Hop}
    {G : Type} [AddGroup G] {f : Bits → Hop → G} {l : List Hop}

theorem filledEqual (law : TokenLaws (disk D) f) (w : WindowAt D a) (v : WindowAt D (pos a i))
    (o : order i j k) (x : Port a i j p) (y : Port a i k q)
    (h : Uniform (privateSites (pos a i) a) (!b) s) :
    ∃ e ∈ Window.turns 16, Window.avoids e j ∧
      Window.central (label f a (blank a s) b) (faceTurn i j k) =
      Window.central (label f a (blank a s) b) e := by
  obtain ⟨_,_,_,_,_,_,_,_,_,m,_⟩ := orderInfo o
  have g := h _ x.away
  have d : step s p (src q) = !b := by
    have t : dst p ≠ src q := fun e => y.out (e ▸ x.win)
    simp [step,hit,t,(x.separate y m).symm,h _ y.away]
  have c : Covers (disk D) a := fun _ r => nineSub w r
  have c' : Covers (disk D) (pos a i) := fun _ r => nineSub v r
  obtain ⟨e,n,r,k1⟩ := oppositePath o (x.sheet law w v g) (y.sheet law w v d) (raw law c _ _)
  obtain ⟨a1,a2,_⟩ := lastInfo o
  obtain ⟨g1,l1⟩ := x.insert g a1
  obtain ⟨g2,l2⟩ := y.insert d a2
  have path1 := Route.single g1
  have path2 := Route.single g2
  rw [l1] at path1
  rw [l2] at path2
  have t1 := comparePath law c' c o h (t:=step (step s p) q) (path1.app path2)
  simp only [List.cons_append,List.nil_append,path,add_zero,l1] at t1
  exact ⟨e,n,r,Core.pull t1 k1⟩

theorem exteriorCarry (law : TokenLaws (disk D) f) (c : Covers (disk D) a)
    (h : live (PairMoves.beyond D a) s p) (b : Bool)
    (e : Window.Turn) (m : e ∈ Window.turns 16) :
    Core.Carries (f (config a s b 16) p) (Window.central (label f a (blank a s) b) e)
      (Window.central (label f a (blank a (step s p)) b) e) := by
  have k : 16 ∈ Window.moves e.2.2 ∧ e.1 ∈ Window.moves 16 ∧
      e.2.1 ∈ Window.moves e.1 ∧ e.2.2 ∈ Window.moves e.2.1 := by
    rw [show Window.turns 16 = [(8,1,2),(2,4,32),(128,64,8),(32,256,128)] by decide] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl <;> decide
  exact Window.thru _ _ _ _ _ _ _ _ _ _ _ _ (extSlide law c b h k.2.1)
    (extSlide law c b h k.2.2.1) (extSlide law c b h k.2.2.2) (extSlide law c b h k.1)

theorem restoreEq (law : TokenLaws (disk D) f) (c : Covers (disk D) a)
    (r : Route (PairMoves.beyond D a) s t l) {e g : Window.Turn} (m : e ∈ Window.turns 16)
    (n : g ∈ Window.turns 16)
    (h : Window.central (label f a (blank a t) b) e = Window.central (label f a (blank a t) b) g) :
    Window.central (label f a (blank a s) b) e = Window.central (label f a (blank a s) b) g := by
  induction l generalizing s with
  | nil => rw [show s=t from r.ends];exact h
  | cons p l ih =>
    obtain ⟨x,y⟩ := cutRoute r
    have d := exteriorCarry law c x b e m
    rw [ih y] at d
    exact Core.pull d (exteriorCarry law c x b g n)
#print axioms filledEqual
#print axioms restoreEq
end Torque.Mask
