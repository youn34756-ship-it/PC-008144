import NeckTest
namespace Torque
variable {D A C : List Site} {e f p q u v : Hop} {i : Bool} {s : Bits}

def Loaded (D A : List Site) (i : Bool) (s : Bits) :=
  (D.filter s).length = (D.filter color).length ∧ Uniform A i s

theorem Side.loaded (nd : D.Nodup) (h : Side (disk D) e A) (i : Bool) :
    StableGate (disk D) e (Loaded D A i) := by
  constructor
  · intro s p l m
    exact and_congr (by rw [(Route.single l).count nd]) (h.across m)
  · intro s p l m
    exact and_congr (by rw [(Route.single l).count nd]) (h.other l m)

theorem uniformCount (L : List Site) (s : Bits) (i : Bool) :
    Uniform L i s ↔ (L.filter s).length = if i then L.length else 0 := by
  induction L with
  | nil => simp [Uniform]
  | cons x L ih =>
    have u : Uniform (x :: L) i s ↔ s x = i ∧ Uniform L i s := by simp [Uniform]
    rw [u,ih,List.length_cons,List.filter_cons]
    have l := List.length_filter_le s L
    cases i <;> cases h : s x <;> simp; omega

def Middle (D A C : List Site) (p q : Hop) :=
  D.Perm (src p :: dst p :: src q :: dst q :: (A ++ C))

theorem middleCount (d : Middle D A C p q) (a : live (disk D) s p)
    (b : live (disk D) s q) :
    (D.filter s).length = (A.filter s).length + (C.filter s).length + 2 := by
  rw [(List.Perm.filter s d).length_eq]
  simp [a.2.2.1,a.2.2.2,b.2.2.1,b.2.2.2,List.filter_append]

theorem complementary (d : Middle D A C p q) (a : live (disk D) s p)
    (b : live (disk D) s q) (i : Bool)
    (x : A.length + 2 = (D.filter color).length)
    (y : C.length + 2 = (D.filter color).length) :
    Loaded D A i s ↔ Loaded D C (!i) s := by
  have k := middleCount d a b
  simp only [Loaded,uniformCount]
  cases i <;> simp only [Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_false,ite_true] <;> omega

def curl (e p q u v : Hop) :=
  direction e p + direction e q - (direction e u + direction e v)

def Silent (A : List Site) (e p q u v : Hop) :=
  curl e p q u v = 0 ∨ ((src p ∈ A ∨ src q ∈ A) ∧ (dst p ∈ A ∨ dst q ∈ A))

def Paired (D A C : List Site) (e f : Hop) :=
  ∀ p q u v, src p ∈ D → dst p ∈ D → src q ∈ D → dst q ∈ D → apart p q → rewired p q u v →
    (Silent A e p q u v ∧ Silent C f p q u v) ∨
      (Middle D A C p q ∧ curl e p q u v + curl f p q u v = 0)

theorem Silent.zero (h : Silent A e p q u v) (a : live (disk D) s p)
    (b : live (disk D) s q) (k : Loaded D A i s) : curl e p q u v = 0 := by
  rcases h with h|⟨x,y⟩
  · exact h
  have l : true = i := x.elim (fun m => a.2.2.1.symm.trans (k.2 _ m))
    (fun m => b.2.2.1.symm.trans (k.2 _ m))
  have r : false = i := y.elim (fun m => a.2.2.2.symm.trans (k.2 _ m))
    (fun m => b.2.2.2.symm.trans (k.2 _ m))
  have bad := l.trans r.symm
  contradiction

#print axioms complementary
end Torque
