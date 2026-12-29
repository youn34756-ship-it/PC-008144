import MaskWorld
namespace Torque.Mask
open PairMoves
variable {a : Site} {s : Bits} {b : Bool} {i j k : ℕ} {e : Window.Turn}

def order (i j k : ℕ) := (i,j,k) ∈ [(0,3,1),(2,1,5),(6,7,3),(8,5,7)]
instance (i j k : ℕ) : Decidable (order i j k) := by unfold order;infer_instance

def faceTurn (i j k : ℕ) : Window.Turn := (2^j,2^i,2^k)
theorem orderInfo (o : order i j k) :
    (fork i j k ∨ fork i k j) ∧ i<9 ∧ j<9 ∧ k<9 ∧ i≠4 ∧ j≠4 ∧ k≠4 ∧
    j≠i ∧ k≠i ∧ j≠k ∧ CCW 4 j i k := by
  simp [order] at o
  rcases o with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> unfold CCW <;> decide

theorem ordered (h : e ∈ Window.turns 16) (f : fork i j k)
    (v : ¬Window.avoids e j) (w : ¬Window.avoids e k) :
    (order i j k ∧ e = faceTurn i j k) ∨ (order i k j ∧ e = faceTurn i k j) := by
  rw [show Window.turns 16 = [(8,1,2),(2,4,32),(128,64,8),(32,256,128)] by decide] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  simp [fork] at f
  rcases f with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    rcases h with rfl|rfl|rfl|rfl <;> revert v w <;> decide

theorem crossGrid (a : Site) (o : order i j k) :
    pos a 4 ∈ nine (pos a i) ∧ pos a j ∈ nine (pos a i) ∧
    pos a i ∈ nine (pos a i) ∧ pos a k ∈ nine (pos a i) ∧
    positive (pos a i) (pos a 4) (pos a j) (pos a i) (pos a k) := by
  simp [order] at o
  rcases o with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    simp [nineExact,InWindow,positive,idx,pos,CCW] <;> omega

theorem atFour (a : Site) (s : Bits) (b : Bool) :
    read a (blank a s) b 16 (pos a 4) = !b := by
  rw [atPos _ _ _ _ _ (by decide)]
  change (true ^^ b) = !b
  simp

theorem atRest (a : Site) (s : Bits) (b : Bool) (h : i<9) (m : i≠4) :
    read a (blank a s) b 16 (pos a i) = b := by
  rw [atPos _ _ _ _ _ h]
  change ((2^4:ℕ).testBit i ^^ b) = b
  rw [Nat.testBit_two_pow];simp [Ne.symm m]

theorem centralTour {G : Type} [AddGroup G] (f : Bits → Hop → G) (a : Site) (s : Bits)
    (b : Bool) (o : order i j k) :
    Window.central (label f a (blank a s) b) (faceTurn i j k) =
      tour f (read a (blank a s) b 16) (pos a 4) (pos a j) (pos a i) (pos a k) := by
  obtain ⟨_,x,y,z,_⟩ := orderInfo o
  have h (l : ℕ) (n : l<9) :
      read a (blank a s) b (2^l) =
        toggle (toggle (read a (blank a s) b 16) (pos a 4)) (pos a l) := by
    rw [← readToggle _ _ _ (mem a (by decide : 4<9)),← readToggle _ _ _ (mem a n),
        back a n,back a (by decide : 4<9),show (16:ℕ) ^^^ 2^4 = 0 by decide,Nat.zero_xor]
  simp only [Window.central,faceTurn,Window.circuit,world,h i x,h j y,h k z,tour]
#print axioms centralTour
end Torque.Mask
