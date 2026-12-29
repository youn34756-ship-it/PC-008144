import MaskPath
namespace Torque.Mask
variable {u i j k l : ℕ}

def CCW (i j k l : ℕ) := (i,j,k,l) ∈
  [(0,1,4,3),(1,4,3,0),(4,3,0,1),(3,0,1,4),(1,2,5,4),(2,5,4,1),(5,4,1,2),(4,1,2,5),(3,4,7,6),(4,7,6,3),(7,6,3,4),(6,3,4,7),(4,5,8,7),(5,8,7,4),(8,7,4,5),(7,4,5,8)]

def lone (u i j k l : ℕ) := u.testBit i ≠ u.testBit j ∧
    u.testBit j = u.testBit k ∧ u.testBit k = u.testBit l

def face (i j k l : ℕ) := 2^i ||| 2^j ||| 2^k ||| 2^l

theorem restrictFace (h : lone u i j k l) :
    u &&& face i j k l = 2^i ∨ u &&& face i j k l = (2^j ||| 2^k ||| 2^l) := by
  obtain ⟨d,m,n⟩ := h
  cases t : u.testBit i
  · right
    have e : u.testBit j = true := by rw [t] at d;simpa using Ne.symm d
    apply Nat.eq_of_testBit_eq
    intro r
    by_cases a : i=r
    · subst r
      have r1 : j ≠ i := by rintro rfl;exact d rfl
      have r2 : k ≠ i := by rintro rfl;exact d m.symm
      have r3 : l ≠ i := by rintro rfl;exact d (m.trans n).symm
      simp [Nat.testBit_and,t,Nat.testBit_or,r1,r2,r3]
    by_cases b : j=r ∨ k=r ∨ l=r
    · have r1 : u.testBit r = true := by
        rcases b with rfl|rfl|rfl
        · exact e
        · exact m.symm.trans e
        exact (m.trans n).symm.trans e
      simp [face,Nat.testBit_and,r1,Nat.testBit_or,Nat.testBit_two_pow,a]
    simp only [not_or] at b
    simp [face,Nat.testBit_and,Nat.testBit_or,a,b.1,b.2.1,b.2.2]
  left
  have e : u.testBit j = false := by rw [t] at d;simpa using Ne.symm d
  apply Nat.eq_of_testBit_eq
  intro r
  by_cases a : i=r
  · subst r; simp [face,Nat.testBit_and,Nat.testBit_or,Nat.testBit_two_pow,t]
  by_cases b : j=r ∨ k=r ∨ l=r
  · have r1 : u.testBit r = false := by
      rcases b with rfl|rfl|rfl
      · exact e
      · exact m.symm.trans e
      exact (m.trans n).symm.trans e
    simp [Nat.testBit_and,r1,a]
  simp only [not_or] at b
  simp [face,Nat.testBit_and,Nat.testBit_or,a,b.1,b.2.1,b.2.2]

def jump (u i j : ℕ) := (u ^^^ 2^i) ^^^ 2^j
set_option maxHeartbeats 1200000 in
theorem isTurn (t : CCW i j k l) (h : lone u i j k l) :
    (jump u i j,jump u i k,jump u i l) ∈ Window.turns u := by
  have d := restrictFace h
  rw [Window.turns,List.mem_flatMap]
  simp only [CCW,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at t
  rcases t with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · refine ⟨(1,2,16,8),by decide,?_⟩
    rcases d with d|d <;> change u &&& 27 = _ at d <;> unfold Window.turn <;> dsimp only <;> rw [d] <;> exact List.mem_cons_self
  · refine ⟨(1,2,16,8),by decide,?_⟩
    rcases d with d|d <;> change u &&& 27 = _ at d <;> unfold Window.turn <;> dsimp only <;> rw [d] <;> exact List.mem_cons_self
  · refine ⟨(1,2,16,8),by decide,?_⟩
    rcases d with d|d <;> change u &&& 27 = _ at d <;> unfold Window.turn <;> dsimp only <;> rw [d] <;> exact List.mem_cons_self
  · refine ⟨(1,2,16,8),by decide,?_⟩
    rcases d with d|d <;> change u &&& 27 = _ at d <;> unfold Window.turn <;> dsimp only <;> rw [d] <;> exact List.mem_cons_self
  · refine ⟨(2,4,32,16),by decide,?_⟩
    rcases d with d|d <;> change u &&& 54 = _ at d <;> unfold Window.turn <;> dsimp only <;> rw [d] <;> exact List.mem_cons_self
  · refine ⟨(2,4,32,16),by decide,?_⟩
    rcases d with d|d <;> change u &&& 54 = _ at d <;> unfold Window.turn <;> dsimp only <;> rw [d] <;> exact List.mem_cons_self
  · refine ⟨(2,4,32,16),by decide,?_⟩
    rcases d with d|d <;> change u &&& 54 = _ at d <;> unfold Window.turn <;> dsimp only <;> rw [d] <;> exact List.mem_cons_self
  · refine ⟨(2,4,32,16),by decide,?_⟩
    rcases d with d|d <;> change u &&& 54 = _ at d <;> unfold Window.turn <;> dsimp only <;> rw [d] <;> exact List.mem_cons_self
  · refine ⟨(8,16,128,64),by decide,?_⟩
    rcases d with d|d <;> change u &&& 216 = _ at d <;> unfold Window.turn <;> dsimp only <;> rw [d] <;> exact List.mem_cons_self
  · refine ⟨(8,16,128,64),by decide,?_⟩
    rcases d with d|d <;> change u &&& 216 = _ at d <;> unfold Window.turn <;> dsimp only <;> rw [d] <;> exact List.mem_cons_self
  · refine ⟨(8,16,128,64),by decide,?_⟩
    rcases d with d|d <;> change u &&& 216 = _ at d <;> unfold Window.turn <;> dsimp only <;> rw [d] <;> exact List.mem_cons_self
  · refine ⟨(8,16,128,64),by decide,?_⟩
    rcases d with d|d <;> change u &&& 216 = _ at d <;> unfold Window.turn <;> dsimp only <;> rw [d] <;> exact List.mem_cons_self
  · refine ⟨(16,32,256,128),by decide,?_⟩
    rcases d with d|d <;> change u &&& 432 = _ at d <;> unfold Window.turn <;> dsimp only <;> rw [d] <;> exact List.mem_cons_self
  · refine ⟨(16,32,256,128),by decide,?_⟩
    rcases d with d|d <;> change u &&& 432 = _ at d <;> unfold Window.turn <;> dsimp only <;> rw [d] <;> exact List.mem_cons_self
  · refine ⟨(16,32,256,128),by decide,?_⟩
    rcases d with d|d <;> change u &&& 432 = _ at d <;> unfold Window.turn <;> dsimp only <;> rw [d] <;> exact List.mem_cons_self
  · refine ⟨(16,32,256,128),by decide,?_⟩
    rcases d with d|d <;> change u &&& 432 = _ at d <;> unfold Window.turn <;> dsimp only <;> rw [d] <;> exact List.mem_cons_self
#print axioms isTurn
end Torque.Mask
