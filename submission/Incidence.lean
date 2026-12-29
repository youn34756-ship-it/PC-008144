import Neck
namespace Torque
variable {D : List Site} {q r t p a b c d : Hop} {x y z : Site}

theorem rewired.apartOther (k : rewired a b c d) (h : apart a b) : apart c d := by
  intro u v w
  simp only [hit,← k.1,← k.2.1,← k.2.2.1,← k.2.2.2] at v w
  have i := ends a
  have j := ends b
  have l : src a ≠ src b := fun e => h _ (Or.inl e) (Or.inl rfl)
  have m : dst a ≠ dst b := fun e => h _ (Or.inr e) (Or.inr rfl)
  grind

theorem apart.reverse (h : apart a b) : apart (rev a) (rev b) :=
  fun v i j => h v ((hitRev _ _).mp i) ((hitRev _ _).mp j)

theorem asBox (k : rewired a b c d) (h : apart a b) (u : Uses q a) :
    Box q c (rev b) d ∨ Box q (rev d) b (rev c) := by
  have v : apart q b := fun x i => h _ ((u.hitEq _).mpr i)
  rcases u with ⟨l,r⟩|⟨l,r⟩
  · exact Or.inl ⟨k.1.symm.trans l,k.2.2.2.symm,by rw [revDst,k.2.1],
      k.2.2.1.symm.trans r,fun x i j => v x i ((hitRev _ _).mp j),k.apartOther h⟩
  · exact Or.inr ⟨k.2.2.1.symm.trans r,by rw [revDst,k.2.1],k.2.2.2,
      by rw [revDst,← k.1,l],v,(k.apartOther h).symm.reverse⟩

def portL (q : Hop) : Site := (q.x - dy q.d,q.y + dx q.d)
def portR (q : Hop) : Site := (q.x + dy q.d,q.y - dx q.d)

theorem rotationCases : ∀ q r t p : Dir,
    dx r + dx t + dx p = dx q → dy r + dy t + dy p = dy q →
    ¬(dx r = dx q ∧ dy r = dy q) →
    ¬(dx r + dx t = 0 ∧ dy r + dy t = 0) →
    (dx r = -dy q ∧ dy r = dx q) ∨ (dx r = dy q ∧ dy r = -dx q) := by
  intro q r t p
  cases q <;> cases r <;> cases t <;> cases p <;> decide

theorem Box.ports (k : Box q r t p) : src t = portL q ∨ src t = portR q := by
  have l : src t ≠ dst q := fun e => k.opposite _ (Or.inr rfl) (Or.inl e)
  have i : dst t ≠ src q := fun e => k.opposite _ (Or.inl rfl) (Or.inr e)
  obtain ⟨e,f,g,h,_,_⟩ := k
  simp only [src,dst,portL,portR,Ne,Prod.mk.injEq] at e f g h l i ⊢
  have m := rotationCases q.d r.d t.d p.d (by omega) (by omega) (by omega) (by omega)
  omega

def Entry (D : List Site) (q : Hop) (x : Site) :=
  ∃ r t p, Box q r t p ∧ src t = x ∧ x ∈ D ∧ dst t ∈ D

theorem Entry.ports (k : Entry D q x) : x = portL q ∨ x = portR q := by
  obtain ⟨_,_,_,u,rfl,_⟩ := k; exact u.ports

theorem Entry.two (u : Entry D q x) (v : Entry D q y) (w : Entry D q z) (h : x ≠ y) :
    z = x ∨ z = y := by
  have a := u.ports
  have b := v.ports
  have c := w.ports
  grind
#print axioms Entry.two
end Torque
