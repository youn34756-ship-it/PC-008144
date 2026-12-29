import MaskBits
namespace Torque.Mask
def pos (a : Site) (i : ℕ) : Site := (a.1-1+↑(i%3),a.2-1+↑(i/3))
def idx (a x : Site) : ℕ := (x.1-a.1+1).toNat + 3*(x.2-a.2+1).toNat
variable {a x y : Site} {i j : ℕ}

theorem mem (a : Site) (h : i<9) : pos a i ∈ nine a := by
  simp only [nineExact,InWindow,pos]; omega
theorem back (a : Site) (h : i<9) : idx a (pos a i) = i := by
  simp only [idx,pos]; omega
theorem bound (h : x ∈ nine a) : idx a x < 9 := by
  simp only [nineExact,InWindow] at h
  unfold idx;omega
theorem onto (h : x ∈ nine a) : pos a (idx a x) = x := by
  simp only [nineExact,InWindow] at h
  simp only [Prod.ext_iff,idx,pos];omega
theorem inj (h : x ∈ nine a) (k : y ∈ nine a) : idx a x = idx a y ↔ x=y :=
  ⟨fun e => by rw [← onto h,e,onto k],by rintro rfl; rfl⟩

def neighbors (i j : ℕ) :=
  (i%3+1=j%3 ∧ i/3=j/3) ∨ (i%3=j%3 ∧ i/3+1=j/3) ∨
  (j%3+1=i%3 ∧ i/3=j/3) ∨ (i%3=j%3 ∧ j/3+1=i/3)
instance (i j : ℕ) : Decidable (neighbors i j) := by unfold neighbors;infer_instance

set_option maxRecDepth 6000 in
set_option maxHeartbeats 800000 in
theorem testSides : ∀ i j : Fin 9, edge i.val j.val ∈ Window.sides ↔ neighbors i.val j.val := by
  decide

theorem side (a : Site) (h : i<9) (k : j<9) :
    edge i j ∈ Window.sides ↔ adjacentTo (pos a i) (pos a j) := by
  rw [show edge i j ∈ Window.sides ↔ neighbors i j from testSides ⟨i,h⟩ ⟨j,k⟩]
  constructor
  · rintro (m|m|m|m)
    · exact ⟨⟨(pos a i).1,(pos a i).2,.east⟩,rfl,by simp only [Prod.ext_iff,dst,pos,dx,dy];omega⟩
    · exact ⟨⟨(pos a i).1,(pos a i).2,.north⟩,rfl,by simp only [Prod.ext_iff,dst,pos,dx,dy];omega⟩
    · exact ⟨⟨(pos a i).1,(pos a i).2,.west⟩,rfl,by simp only [Prod.ext_iff,dst,pos,dx,dy];omega⟩
    exact ⟨⟨(pos a i).1,(pos a i).2,.south⟩,rfl,by simp only [Prod.ext_iff,dst,pos,dx,dy];omega⟩
  rintro ⟨⟨x,y,d⟩,u,v⟩
  cases d <;> simp only [Prod.ext_iff,src,dst,dx,dy,pos,neighbors] at * <;> omega

theorem code (h : x ∈ nine a) (k : y ∈ nine a) :
    edge (idx a x) (idx a y) ∈ Window.sides ↔ adjacentTo x y := by
  rw [side a (bound h) (bound k),onto h,onto k]
#print axioms code
end Torque.Mask
