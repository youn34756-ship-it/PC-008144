import StarTurns
namespace Torque.Star
open Mask
variable {S : Shape} {u v w z i j k l c : ℕ} {e : Window.Turn}

theorem edgeXor (d : i≠j) (u : ℕ) : u ^^^ Mask.jump u i j = Mask.edge i j := by
  apply Nat.eq_of_testBit_eq
  intro r
  rw [Bool.eq_iff_iff,diff,jumpBit,bit]
  by_cases h : i=r
  · subst r;simp [Ne.symm d]
  by_cases t : j=r <;> simp [h,t]

theorem advance (r : ring S i j k l) (d : lone u i j k l) :
    Patch.Step S.edges u (Mask.jump u i j) ∧ lone (Mask.jump u i j) j k l i := by
  obtain ⟨t,m,_⟩ := r
  simp at t
  obtain ⟨⟨a,b,c⟩,⟨f,g⟩,h⟩ := t
  constructor
  · rw [Patch.Step,edgeXor a,pairHop]
    exact ⟨m,d.1⟩
  obtain ⟨x,y,z⟩ := d
  simp only [lone,jumpBit,a,b,c,f,g,Ne.symm a,decide_false,decide_true,Bool.xor_false,
    Bool.xor_true,y,z]
  rw [y,z] at x
  cases p : u.testBit i <;> cases q : u.testBit l <;> simp_all

theorem tourEdges (h : Proper S) (m : e ∈ turns S u) :
    Patch.Step S.edges u e.1 ∧ Patch.Step S.edges e.1 e.2.1 ∧
    Patch.Step S.edges e.2.1 e.2.2 ∧ Patch.Step S.edges e.2.2 u := by
  obtain ⟨i,j,k,l,_,r,d,rfl⟩ := decompose h m
  obtain ⟨a,b⟩ := advance r d
  obtain ⟨c,f⟩ := advance r.next b
  rw [jumpChain] at c f
  obtain ⟨g,y⟩ := advance r.next.next f
  rw [jumpChain] at g y
  have t := (advance r.next.next.next y).1
  rw [jumpChain,show Mask.jump u i i = u by
    apply Nat.eq_of_testBit_eq;intro k;rw [jumpBit];simp] at t
  exact ⟨a,c,g,t⟩

def addAt (c u : ℕ) := u ^^^ 2^c
def addTurn (c : ℕ) (e : Window.Turn) : Window.Turn :=
  (addAt c e.1,addAt c e.2.1,addAt c e.2.2)

theorem addJump (c u i j : ℕ) :
    addAt c (Mask.jump u i j) = Mask.jump (addAt c u) i j := by
  rw [addAt,addAt,Mask.jump,Mask.jump]
  apply Nat.eq_of_testBit_eq;intro a
  simp only [Nat.testBit_xor]
  cases u.testBit a <;> cases (2^i:ℕ).testBit a <;> cases (2^j:ℕ).testBit a <;>
    cases (2^c:ℕ).testBit a <;> decide

theorem addCircle (h : Proper S) (m : e ∈ turns S u)
    (i1 : u.testBit c=false) (v1 : Window.avoids e c) :
    addTurn c e ∈ turns S (addAt c u) := by
  obtain ⟨i,j,k,l,a,r,d,rfl⟩ := decompose h m
  obtain ⟨t,_,_⟩ := r
  simp at t
  have v (j) (n : i≠j) (x : (Mask.jump u i j).testBit c=false) : c≠i ∧ c≠j := by
    rw [jumpBit,i1] at x
    by_cases p : c=i
    · subst c;simp [Ne.symm n] at x
    exact ⟨p,by intro e;subst c;simp [n] at x⟩
  obtain ⟨ci,cj⟩ := v j t.1.1 v1.1
  have ck := (v k t.1.2.1 v1.2.1).2
  have cl := (v l t.1.2.2 v1.2.2).2
  simp only [addTurn,tourCode,addJump]
  apply turned a
  simpa [lone,addAt,Nat.testBit_xor,Nat.testBit_two_pow,ci,cj,ck,cl] using d
#print axioms addCircle
#print axioms tourEdges
end Torque.Star
