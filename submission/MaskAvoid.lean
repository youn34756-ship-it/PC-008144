import MaskSecond
namespace Window
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000
abbrev Turn := ℕ × ℕ × ℕ
def avoids (e : Turn) (c : ℕ) :=
  e.1.testBit c = false ∧ e.2.1.testBit c = false ∧ e.2.2.testBit c = false
instance (e : Turn) (c : ℕ) : Decidable (avoids e c) := by unfold avoids;infer_instance
def sideSlot (c : ℕ) := c<9 ∧ c≠4
def cornerSlot (c : ℕ) := c=0 ∨ c=2 ∨ c=6 ∨ c=8
variable {c d : ℕ} {e : Turn}

theorem shortLift (h : e ∈ turns 16) (m : sideSlot c) (v : avoids e c) :
    arc c 16 e.1 ∧ arc c e.1 e.2.1 ∧ arc c e.2.1 e.2.2 ∧ arc c e.2.2 16 ∧
    (16 ^^^ 2^c) ∈ states 2 ∧
    (e.1 ^^^ 2^c,e.2.1 ^^^ 2^c,e.2.2 ^^^ 2^c) ∈ turns (16 ^^^ 2^c) := by
  have j : ∀ i : Fin 9, i.val ≠ 4 → (turns 16).all (fun t => decide (avoids t i.val →
      arc i.val 16 t.1 ∧ arc i.val t.1 t.2.1 ∧ arc i.val t.2.1 t.2.2 ∧ arc i.val t.2.2 16 ∧
      (16 ^^^ 2^i.val) ∈ states 2 ∧
      (t.1 ^^^ 2^i.val,t.2.1 ^^^ 2^i.val,t.2.2 ^^^ 2^i.val) ∈ turns (16 ^^^ 2^i.val))) = true := by
    decide
  exact of_decide_eq_true (List.all_eq_true.mp (j ⟨c,m.1⟩ m.2) e h) v

theorem joint (h : cornerSlot d) (m : sideSlot c) :
    ∃ t ∈ turns 16, avoids t d ∧ avoids t c := by
  have j : ∀ i k : Fin 9, (k.val=0 ∨ k.val=2 ∨ k.val=6 ∨ k.val=8) → i.val ≠ 4 →
      (turns 16).any (fun t => decide (avoids t k.val ∧ avoids t i.val)) = true := by decide
  have b : d<9 := by unfold cornerSlot at h;omega
  obtain ⟨t,n,y⟩ := List.any_eq_true.mp (j ⟨c,m.1⟩ ⟨d,b⟩ h m.2)
  exact ⟨t,n,of_decide_eq_true y⟩

variable {A : Type} [AddGroup A] {f F : Label A} {b g : ℕ → A}

def central (f : Label A) (e : Turn) := circuit f 16 e.1 e.2.1 e.2.2

theorem limited (s : SheetAt f F b c) (k : Certified F 2 g) (m : sideSlot c)
    (h : e ∈ turns 16) (v : avoids e c) :
    central f e + b 16 = b 16 + g (16 ^^^ 2^c) := by
  obtain ⟨u,n,o,p,i,r⟩ := shortLift h m v
  have a (x y : ℕ) (h : arc c x y) := s x y h.1 h.2.1 h.2.2
  have j := k.turn _ i _ r
  change circuit F _ _ _ _ = _ at j
  rw [← j]
  unfold central circuit
  rw [add_assoc,add_assoc,add_assoc,a _ _ p,← add_assoc (f e.2.1 e.2.2),a _ _ o,
    ← add_assoc (f e.1 e.2.1),← add_assoc (f e.1 e.2.1),a _ _ n,
    ← add_assoc (f 16 e.1),← add_assoc (f 16 e.1),← add_assoc (f 16 e.1),a _ _ u]
  simp only [add_assoc]
#print axioms limited
end Window
