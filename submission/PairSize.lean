import PairTargets
namespace Torque.PairMoves
variable {a b v : Site} {D : List Site}

def commonLine (x y : ℤ) := [x-1,x,x+1].filter fun z => decide (y-1 ≤ z ∧ z ≤ y+1)
def region (a b : Site) :=
  (commonLine a.1 b.1).flatMap fun x => (commonLine a.2 b.2).map fun y => (x,y)

theorem coordinate (x y z : ℤ) : z ∈ commonLine x y ↔
    x-1 ≤ z ∧ z ≤ x+1 ∧ y-1 ≤ z ∧ z ≤ y+1 := by
  simp [commonLine]
  omega

theorem exactRegion : v ∈ region a b ↔ InWindow a v ∧ InWindow b v := by
  obtain ⟨x,y⟩ := v
  simp [region,InWindow,coordinate]
  omega

theorem noCopies (a b : Site) : (region a b).Nodup := by
  have n (x y : ℤ) : (commonLine x y).Nodup := by
    apply List.Nodup.filter
    simp
    omega
  apply List.nodup_flatMap.mpr
  constructor
  · intro x _
    exact (n _ _).map (fun _ _ e => (Prod.mk.inj e).2)
  apply (n _ _).imp
  intro x y h v i j
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp i
  obtain ⟨z,_,e⟩ := List.mem_map.mp j
  exact h (Prod.mk.inj e).1.symm

theorem lineWidth (x y : ℤ) :
    (commonLine x y).length = if x=y then 3 else if x-1 ≤ y ∧ y ≤ x+1 then 2
      else if x-2 ≤ y ∧ y ≤ x+2 then 1 else 0 := by
  simp [commonLine,List.filter_cons]
  split_ifs <;> simp_all <;> omega

theorem size (a b : Site) : (region a b).length =
    (commonLine a.1 b.1).length * (commonLine a.2 b.2).length := by
  unfold region
  generalize commonLine a.1 b.1 = xs
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.add_mul,Nat.add_comm]

theorem possible (h : a ≠ b) :
    let m := (region a b).length
    m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 6 := by
  rw [size,lineWidth,lineWidth]
  rw [Ne,Prod.ext_iff] at h
  split_ifs <;> simp; omega

theorem adjacent (w : WindowAt D a) : 4 ≤ (region a b).length ↔ Overlap D a b := by
  have e : 4 ≤ (region a b).length ↔ InWindow a b := by
    rw [size,lineWidth,lineWidth]
    unfold InWindow
    split_ifs <;> simp <;> omega
  rw [e]
  constructor
  · intro i
    let o : Site := (min a.1 b.1,min a.2 b.2)
    have r : vertexOf o a ∧ vertexOf o b := by
      simp only [vertexOf,Prod.ext_iff,o]
      unfold InWindow at i
      omega
    exact ⟨o,w.insideFace r.1,r⟩
  rintro ⟨o,_,i,j⟩
  exact together i j
#print axioms adjacent
end Torque.PairMoves
