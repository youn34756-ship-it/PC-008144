import RankTwo
namespace Torque
variable {B : Board} {s : Bits} {e p q u v : Hop} {P : Bits → Prop}

def Uses (e p : Hop) :=
  (src p = src e ∧ dst p = dst e) ∨ (src p = dst e ∧ dst p = src e)

theorem Uses.hitEq (m : Uses e p) (x) : hit p x ↔ hit e x := by
  rcases m with ⟨a,b⟩|⟨a,b⟩ <;> simp [hit,a,b,or_comm]

def direction (e p : Hop) : ℤ :=
  (if src p = src e ∧ dst p = dst e then 1 else 0) -
  (if src p = dst e ∧ dst p = src e then 1 else 0)

open scoped Classical in
noncomputable def toll (e : Hop) (P : Bits → Prop) (s : Bits) (p : Hop) : ℤ :=
  if P s then direction e p else 0

structure StableGate (B : Board) (e : Hop) (P : Bits → Prop) : Prop where
  cross : ∀ {s p}, live B s p → Uses e p → (P (step s p) ↔ P s)
  other : ∀ {s q}, live B s q → apart e q → (P (step s q) ↔ P s)

structure Gate (B : Board) (e : Hop) (P : Bits → Prop) : Prop extends StableGate B e P where
  barred : ∀ {s p q u v}, live B s p → live B s q → apart p q →
    rewired p q u v → Uses e p → ¬P s

theorem missToll (m : ¬Uses e p) : toll e P s p = 0 := by
  rw [Uses,not_or] at m
  simp [toll,direction,m.1,m.2]

theorem tollRev (h : StableGate B e P) (a : live B s p) :
    toll e P (step s p) (rev p) = -toll e P s p := by
  have d : direction e (rev p) = -direction e p := by
    simp only [direction,revSrc,revDst,and_comm]
    split_ifs <;> omega
  by_cases m : Uses e p
  · have k := h.cross a m
    unfold toll;split_ifs <;> grind
  have z : direction e p = 0 := by rw [Uses,not_or] at m;simp [direction,m.1,m.2]
  simp [toll,d,z]

theorem tollStill (h : StableGate B e P) (b : live B s q) (d : apart p q) :
    toll e P (step s q) p = toll e P s p := by
  by_cases m : Uses e p
  · have i : apart e q := fun x g => d x ((m.hitEq x).mpr g)
    have k := h.other b i
    unfold toll;split_ifs <;> grind
  rw [missToll m,missToll m]

theorem tollPair (h : Gate B e P) (a : live B s p) (b : live B s q) (d : apart p q)
    (k : rewired p q u v) : toll e P s p + toll e P (step s p) q = 0 := by
  have z {x y i j : Hop} (a : live B s x) (b : live B s y) (d : apart x y)
      (k : rewired x y i j) : toll e P s x = 0 := by
    by_cases m : Uses e x
    · simp [toll,h.barred a b d k m]
    exact missToll m
  have r : rewired q p v u := ⟨k.2.1,k.1,k.2.2.2,k.2.2.1⟩
  rw [tollStill h.toStableGate a d.symm,z a b d k,z b a d.symm r,add_zero]

theorem Gate.laws (h : Gate B e P) : TokenLaws B (toll e P) := by
  constructor
  · intro s p a;exact tollRev h.toStableGate a
  · intro s p q a b d
    rw [tollStill h.toStableGate a d.symm,tollStill h.toStableGate b d,add_comm]
  · intro s i p q u v l r c d k
    have f := (prepare l.1).mp c
    have g := (prepare r.1).mp d
    have m : rewired u v p q := ⟨k.1.symm,k.2.1.symm,k.2.2.2.symm,k.2.2.1.symm⟩
    exact (tollPair h (f _ (by simp)) (f _ (by simp)) (List.pairwise_pair.mp l.1) k).trans
      (tollPair h (g _ (by simp)) (g _ (by simp)) (List.pairwise_pair.mp r.1) m).symm
#print axioms Gate.laws
end Torque
