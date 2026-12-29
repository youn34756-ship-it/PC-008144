import MaskOne
namespace Torque.Mask
open PairMoves
variable {D : List Site} {a : Site} {s t : Bits} {l : List Hop} {e : Hop} {b : Bool}
def sparse (a : Site) (s : Bits) (b : Bool) :=
  num (nine a) s = if b then 8 else 1

theorem blankRead (a : Site) (t : Bits) (b : Bool) (u : ℕ) :
    blank a (read a (blank a t) b u) = blank a t := by
  funext x
  by_cases m : x ∈ nine a <;> simp [blank,read,m]

theorem atCenter (w : WindowAt D a) (u : Reach (disk D) s) (d : sparse a s b)
    (r : Route (PairMoves.beyond D a) s t l) :
    Reach (disk D) (read a (blank a t) b 16) := by
  have h := (subroute r (B:=disk D) (fun _ i => i.1)).reach.mp u
  have m : num (nine a) s = num (nine a) t := by
    unfold num
    exact congrArg List.length (List.filter_congr (fun x j => r.outside x (fun i => i.2 j)))
  have k : num (nine a) t = num (nine a) (read a (blank a t) b 16) := by
    rw [← m,total];exact d
  obtain ⟨_,v,_⟩ := diameter (nineND _) (nineConnected a) k
    (fun _ n => (outside b 16 n t).symm)
  exact (subroute v (B:=disk D) (fun _ i => nineSub w i)).reach.mp h

theorem second (z : Clear D) (bal : Balanced D) (w : WindowAt D a)
    (u : Reach (disk D) s) (d : sparse a s b) (r : Route (PairMoves.beyond D a) s t l)
    (h : PairMoves.beyond D a (src e)) (m : dst e ∈ nine a) (k : t (src e) = !b)
    (y : idx a (dst e) ≠ 4) :
    ∃ g, Window.Certified (label (detector (disk D)) a (blank a (step t e)) b) 2 g := by
  have x : (16:ℕ).testBit (idx a (dst e)) = false := by
    change (2^4:ℕ).testBit _ = _
    rw [Nat.testBit_two_pow]; simp [Ne.symm y]
  have j := insertLive (D:=D) (fun _ i => nineSub w i) h m k x
  have v := (Route.single j).reach.mp (atCenter w u d r)
  rw [insertStep t b 16 h.2 m] at v
  have p : Window.count (16 ^^^ 2^idx a (dst e)) = 2 := by
    have f : ∀ i : Fin 9, i.val ≠ 4 → Window.count (16 ^^^ 2^i.val) = 2 := by decide
    exact f ⟨_,bound m⟩ y
  have n := total a (blank a (step t e)) b (16 ^^^ 2^idx a (dst e))
  rw [p] at n
  have j := good z bal w v (by unfold occupied;rw [n];cases b <;> decide)
  unfold Ready at j
  simp only [blankRead,n] at j
  cases b <;> exact j
#print axioms second
end Torque.Mask
