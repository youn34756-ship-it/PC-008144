import Place
import Interior
namespace Torque
variable {B : Board} {P : Bits → Prop} {s : Bits} {p q r t : Hop}

def around (i : Bool) (q r t p : Hop) :=
  if i then [p,t,r,rev q] else [r,t,p,rev q]

theorem Box.turn (b : Box q r t p) (v : live B s q)
    (L : B (src t)) (R : B (dst t)) (i : Bool)
    (h : s (src t) = i) (k : s (dst t) = i) : Route B s s (around i q r t p) := by
  have qt := b.opposite
  have ra := ends r
  rw [b.start,b.left] at ra
  have ta := ends t
  have xp := ends p
  rw [← b.right,b.finish] at xp
  have xw : src t ≠ dst q := fun e => qt _ (Or.inr rfl) (Or.inl e)
  have xa : dst t ≠ src q := fun e => qt _ (Or.inl rfl) (Or.inr e)
  have a := v.2.2.1
  have d := v.2.2.2
  have e := v.1
  have j := v.2.1
  cases i
  · apply rimRoute s b v
    simp [ready,live,step,hit,b.left,b.start,← b.right,b.finish,ra,ta,
      xp,xw,(ends q),xa.symm,L,R,h,k,a,d,e,j]
  · apply holeRoute s b v
    simp [ready,live,step,hit,b.left,b.start,← b.right,b.finish,ra.symm,ta.symm,
      xp.symm,xw.symm,(ends q).symm,xa,L,R,h,k,a,d,e,j]

theorem Box.avoids (b : Box q r t p) : ¬Uses q r ∧ ¬Uses q t ∧ ¬Uses q p := by
  have n : ∀ x, hit t x → ¬hit q x := b.opposite.symm
  refine ⟨fun h => n (src t) (Or.inl rfl) ((h.hitEq _).mp (Or.inr b.left)),
    fun h => n (src t) (Or.inl rfl) ((h.hitEq _).mp (Or.inl rfl)),?_⟩
  exact fun h => n (dst t) (Or.inr rfl) ((h.hitEq _).mp (Or.inl b.right.symm))

theorem turnPrice (w : StableGate B q P) (v : live B s q) (b : Box q r t p) (i : Bool) :
    path (toll q P) s (around i q r t p) = -toll q P s q := by
  obtain ⟨x,y,z⟩ := b.avoids
  cases i <;> simp only [around,Bool.false_eq_true,ite_false,ite_true,path,missToll x,missToll y,
    missToll z,zero_add,add_zero,b.toggles,b.backToggles,tollRev w v]

theorem incurred (w : Gate B q P) (v : live B s q) (b : Box q r t p) (i : Bool)
    (a : P s) : path (toll q P) s (around i q r t p) = -1 := by
  rw [turnPrice w.toStableGate v b i]
  simp [toll,direction,a,ends]

theorem avoided (w : Gate B q P) (v : live B s q) (b : Box q r t p) (i : Bool)
    (a : ¬ P s) : path (toll q P) s (around i q r t p) = 0 := by
  rw [turnPrice w.toStableGate v b i]
  simp [toll,a]
#print axioms incurred
#print axioms avoided
end Torque
