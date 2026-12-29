import MaskOrbit
namespace Torque.Mask
open PairMoves
variable {D : List Site} {a : Site} {s t : Bits} {b : Bool} {i j k : ℕ} {p q : Hop}

def config (a : Site) (t : Bits) (b : Bool) (v : ℕ) := read a (blank a t) b v
def last (j k : ℕ) := (16 ^^^ 2^j) ^^^ 2^k

theorem lastInfo (o : order i j k) :
    (16:ℕ).testBit j = false ∧ (16 ^^^ 2^j).testBit k = false ∧
    last j k < 512 ∧ Window.count (last j k) = 3 ∧
    (last j k).testBit i = false ∧ (last j k).testBit k = true ∧
    (last j k).testBit 4 = true ∧ (last j k).testBit j = true := by
  simp [order] at o
  rcases o with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide

theorem lastSpecial (a : Site) (s : Bits) (b : Bool) (o : order i j k) :
    special (config a s b (last j k)) (pos a i) (pos a k) (pos a 4) (pos a j) := by
  obtain ⟨_,l,m,n,_⟩ := orderInfo o
  obtain ⟨_,_,_,_,x,y,z,w⟩ := lastInfo o
  simp [special,config,atPos _ _ _ _ _ l,atPos _ _ _ _ _ m,atPos _ _ _ _ _ n,
    atPos _ _ _ _ _ (by decide : 4<9),x,y,z,w]

theorem lastValue {G : Type} [AddGroup G] {f : Bits → Hop → G} (a : Site) (t : Bits)
    (b : Bool) (o : order i j k) :
    value f (config a t b (last j k)) a =
      gen (label f a (blank a t) b) 3 (last j k) := by
  obtain ⟨_,_,l,m,_⟩ := lastInfo o
  have n := total a (blank a t) b (last j k)
  rw [m] at n
  have h : index a (config a t b (last j k)) b = last j k := by
    apply unique (limit _ _ _) l (a:=a) (s:=blank a t) (b:=b)
    have d := decode a (config a t b (last j k)) b
    unfold config at *
    rw [blankRead] at d
    exact d
  unfold value
  unfold config at *
  simp only [blankRead,n]
  cases b <;> simp only [Bool.false_eq_true,↓reduceIte] <;> exact congrArg (gen (label f a (blank a t) _) 3) h

theorem prior (a : Site) (s : Bits) (b : Bool) (o : order i j k)
    (h : Uniform (privateSites (pos a i) a) (!b) s) :
    occupied 3 6 (pos a i) (config a s b 16) := by
  let t := config a s b 16
  have l : (privateSites (pos a i) a).length = 5 := by
    rcases (orderInfo o).1 with f|f <;> exact five a f
  have m : (privateSites a (pos a i)).length = 5 := by
    have p := splitSize a (pos a i)
    have q := splitSize (pos a i) a
    rw [(flipRegion a (pos a i)).length_eq] at p
    omega
  have x : Uniform (privateSites (pos a i) a) (!b) t := by
    intro v r
    exact (outside _ _ (nineExact.not.mpr (privateExact.mp r).2) _).trans (h _ r)
  have y : Uniform (privateSites a (pos a i)) b t := by
    intro v r
    obtain ⟨d,e⟩ := privateExact.mp r
    have w := nineExact.mpr d
    have z : idx a v ≠ 4 := by
      intro j1
      have g := onto w
      rw [j1] at g
      exact e (g ▸ nineExact.mp (crossGrid a o).1)
    rw [← onto w]
    exact atRest a s b (bound w) z
  have r : num (nine a) t = if b then 8 else 1 := total a _ _ _
  have c : num (region a (pos a i)) t = num (region (pos a i) a) t :=
    ((flipRegion a (pos a i)).filter t).length_eq
  rw [parts,c] at r
  change 3 ≤ num (nine (pos a i)) t ∧ num (nine (pos a i)) t ≤ 6
  rw [parts]
  have g := (uniformCount _ _ _).mp x
  have v := (uniformCount _ _ _).mp y
  unfold num at r ⊢
  rw [v,m] at r
  rw [g,l]
  cases b <;> simp only [Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte] at r ⊢ <;> omega
#print axioms prior
end Torque.Mask
