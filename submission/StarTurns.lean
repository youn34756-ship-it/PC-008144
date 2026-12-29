import StarForms
namespace Torque.Star
open Mask
variable {S : Shape} {u v w z i j k l c : ℕ} {e : Window.Turn}

def ring (S : Shape) (i j k l : ℕ) :=
  [i,j,k,l].Nodup ∧ Mask.edge i j ∈ S.edges ∧ Mask.edge j k ∈ S.edges ∧
    Mask.edge k l ∈ S.edges ∧ Mask.edge l i ∈ S.edges
instance (S : Shape) (i j k l : ℕ) : Decidable (ring S i j k l) := by unfold ring;infer_instance
def Proper (S : Shape) :=
  ∀ p ∈ S.faces, ring S p.1 p.2.1 p.2.2.1 p.2.2.2
instance (S : Shape) : Decidable (Proper S) := by unfold Proper;infer_instance

theorem proper9 : Proper S9 := by decide
theorem proper10 : Proper S10 := by decide
theorem proper12 : Proper S12 := by decide

theorem ring.next (m : ring S i j k l) : ring S j k l i := by
  obtain ⟨d,a,b,c,f⟩ := m
  exact ⟨by simp at d ⊢;grind,b,c,f,a⟩

def tourCode (u i j k l : ℕ) : Window.Turn := (Mask.jump u i j,Mask.jump u i k,Mask.jump u i l)
def orient (S : Shape) (i j k l : ℕ) :=
  (i,j,k,l) ∈ S.faces ∨ (j,k,l,i) ∈ S.faces ∨ (k,l,i,j) ∈ S.faces ∨ (l,i,j,k) ∈ S.faces

theorem turned (a : orient S i j k l) (b : lone u i j k l) :
    tourCode u i j k l ∈ turns S u := by
  obtain ⟨d,e,g⟩ := b
  apply List.mem_flatMap.mpr
  rcases a with a|a|a|a <;> refine ⟨_,a,?_⟩ <;>
    simp only [atFace,tourCode,e,g] <;> rw [e,g] at d <;>
    cases y : u.testBit i <;> cases z : u.testBit l <;> simp_all

theorem decompose (h : Proper S) (m : e ∈ turns S u) :
    ∃ i j k l, orient S i j k l ∧ ring S i j k l ∧ lone u i j k l ∧ e=tourCode u i j k l := by
  obtain ⟨⟨i,j,k,l⟩,p,f⟩ := List.mem_flatMap.mp m
  have r : ring S i j k l := h _ p
  have a : orient S i j k l := .inl p
  have b : orient S j k l i := .inr (.inr (.inr p))
  have c : orient S k l i j := .inr (.inr (.inl p))
  have d : orient S l i j k := .inr (.inl p)
  have abc : (lone u i j k l ∧ e=tourCode u i j k l) ∨
      (lone u j k l i ∧ e=tourCode u j k l i) ∨ (lone u k l i j ∧ e=tourCode u k l i j) ∨
      (lone u l i j k ∧ e=tourCode u l i j k) := by
    cases a1 : u.testBit i <;> cases a2 : u.testBit j <;>
      cases a3 : u.testBit k <;> cases a4 : u.testBit l <;>
      simp [atFace,lone,tourCode,a1,a2,a3,a4] at f ⊢ <;> exact f
  rcases abc with h|h|h|h
  · exact ⟨_,_,_,_,a,r,h⟩
  · exact ⟨_,_,_,_,b,r.next,h⟩
  · exact ⟨_,_,_,_,c,r.next.next,h⟩
  exact ⟨_,_,_,_,d,r.next.next.next,h⟩

theorem moveIff (S : Shape) (u v : ℕ) : v ∈ moves S u ↔ Patch.Step S.edges u v := by
  rw [moves,List.mem_map]
  constructor
  · rintro ⟨x,j,rfl⟩
    have eq : u ^^^ (u ^^^ x) = x := by
      apply Nat.eq_of_testBit_eq;intro k;simp [Nat.testBit_xor]
    rw [Patch.Step,eq]
    exact List.mem_filter.mp j
  intro m
  refine ⟨u ^^^ v,List.mem_filter.mpr m,?_⟩
  apply Nat.eq_of_testBit_eq;intro k;simp [Nat.testBit_xor]
#print axioms decompose
end Torque.Star
