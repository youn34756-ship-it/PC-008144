import MaskOpposite
namespace Torque.Mask
open PairMoves
variable {D : List Site} {a : Site} {s : Bits} {b : Bool} {i j k : ℕ} {p q : Hop}

structure Port (a : Site) (i j : ℕ) (p : Hop) : Prop where
  away : src p ∈ privateSites (pos a i) a
  dest : dst p ∈ nine (pos a i)
  win : dst p ∈ nine a
  key : idx a (dst p) = j

theorem portChoice (f : fork i j k) {l : ℕ} (y : entry D a s b l) (h : l=j ∨ l=k) :
    ∃ p, Port a i l p := by
  obtain ⟨p,t,m,g⟩ := y
  have x := approach f m t.1.2 (.inr (g.symm ▸ h))
  exact ⟨p,x.1,x.2,m,g⟩

theorem Port.out (x : Port a i j p) : src p ∉ nine a := nineExact.not.mpr (privateExact.mp x.away).2
theorem Port.neighbor (x : Port a i j p) : src p ∈ nine (pos a i) :=
  nineExact.mpr (privateExact.mp x.away).1

theorem Port.separate (x : Port a i j p) (y : Port a i k q) (m : j≠k) : src q ≠ src p := by
  have l := x.win
  have r := y.win
  have n := x.out
  have d : dst p ≠ dst q := fun e => m (by rw [← x.key,← y.key,e])
  obtain ⟨u,v,h⟩ := p
  obtain ⟨u',v',h'⟩ := q
  cases h <;> cases h' <;> simp only [nineExact,InWindow,src,dst,dx,dy,ne_eq,Prod.ext_iff] at l r n d ⊢ <;>
    omega

theorem Port.insert (x : Port a i j p) {u : ℕ} (k : s (src p) = !b) (d : u.testBit j = false) :
    live (disk (nine (pos a i))) (config a s b u) (inward p b) ∧
    step (config a s b u) (inward p b) = config a (step s p) b (u ^^^ 2^j) := by
  have m : config a s b u (src p) = !b := (outside _ _ x.out _).trans k
  have n : config a s b u (dst p) = b := by
    unfold config
    rw [inside _ _ _ x.win,x.key,d];simp
  constructor
  · cases b <;> simp [live,inward,m,n,x.neighbor,x.dest]
  rw [← x.key]
  exact insertStep _ _ _ x.out x.win

theorem Port.sheet {G : Type} [AddGroup G] {f : Bits → Hop → G}
    (x : Port a i j p) (law : TokenLaws (disk D) f) (w : WindowAt D a) (v : WindowAt D (pos a i))
    (k : s (src p) = !b) :
    Window.SheetAt (label f a (blank a s) b) (label f a (blank a (step s p)) b)
      (fun u => f (config a s b u) (inward p b)) j := by
  rw [← x.key]
  exact insertSheet law (fun _ y => nineSub w y) ⟨nineSub v x.neighbor,x.out⟩ x.win k
#print axioms Port.insert
end Torque.Mask
