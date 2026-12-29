import MaskFace
namespace Torque.Mask
variable {a : Site} {q r t p : Hop} {i j k l : ℕ}
theorem CCW.next (h : CCW i j k l) : CCW j k l i := by
  simp only [CCW,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;> unfold CCW <;> decide

def positive (a x y z w : Site) := CCW (idx a x) (idx a y) (idx a z) (idx a w)

theorem positive.next {x y z w : Site} (h : positive a x y z w) : positive a y z w x :=
  CCW.next h

theorem standard {x y : ℤ} (m : (x,y) ∈ nine a) (n : (x+1,y+1) ∈ nine a) :
    positive a (x,y) (x+1,y) (x+1,y+1) (x,y+1) := by
  simp only [nineExact,InWindow] at m n
  let i := idx a (x,y)
  have b : i=0 ∨ i=1 ∨ i=3 ∨ i=4 := by simp only [i,idx];omega
  have r : idx a (x+1,y)=i+1 := by simp only [i,idx];omega
  have s : idx a (x+1,y+1)=i+4 := by simp only [i,idx];omega
  have t : idx a (x,y+1)=i+3 := by simp only [i,idx];omega
  rw [positive,r,s,t]
  change CCW i (i+1) (i+4) (i+3)
  rcases b with e|e|e|e <;> rw [e] <;> unfold CCW <;> decide

theorem leftFace (u : src q ∈ nine a) (v : dst q ∈ nine a)
    (x : portL q ∈ nine a) (y : portR (rev q) ∈ nine a) :
    positive a (src q) (dst q) (portR (rev q)) (portL q) := by
  obtain ⟨i,j,d⟩ := q
  cases d <;> simp [src,dst,portL,portR,rev,opp,dx,dy,← sub_eq_add_neg] at u v x y ⊢
  · exact standard u y
  · have h := standard x (by simpa using v)
    simpa using h.next
  · have h := standard y (by simpa using u)
    simpa using h.next.next
  have h := standard v (by simpa using x)
  simpa using h.next.next.next

theorem orientation (b : Box q r t p) (u : src q ∈ nine a) (v : dst q ∈ nine a)
    (x : src t ∈ nine a) (y : dst t ∈ nine a) :
    (src t = portL q ∧ positive a (src q) (dst q) (dst t) (src t)) ∨
    (src t ≠ portL q ∧ positive a (src q) (src t) (dst t) (dst q)) := by
  rcases PairMoves.otherSide b with ⟨m,n⟩|⟨m,n⟩
  · left
    rw [m] at x
    rw [n] at y
    exact ⟨m,by rw [m,n];exact leftFace u v x y⟩
  right
  have j : portL q ≠ portR q := by
    obtain ⟨i,k,d⟩ := q
    cases d <;> simp [portL,portR,dx,dy] <;> omega
  refine ⟨by rw [m];exact Ne.symm j,?_⟩
  rw [m] at x
  rw [n] at y
  have f := leftFace (q:=rev q) (a:=a) v (by simpa using u) y (by simpa [revInvol] using x)
  rw [m,n]
  simpa [revInvol] using f.next
#print axioms orientation
end Torque.Mask
