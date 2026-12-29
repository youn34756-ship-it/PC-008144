import MaskReduce
namespace Torque.Mask
open PairMoves
variable {D : List Site} {a : Site} {s : Bits} {b : Bool} {e : Window.Turn} {i j k : ℕ}

def fork (i j k : ℕ) := (i,j,k) ∈ [(0,1,3),(2,1,5),(6,7,3),(8,7,5)]
instance (i j k : ℕ) : Decidable (fork i j k) := by unfold fork;infer_instance

theorem forkInfo (h : fork i j k) :
    i<9 ∧ j<9 ∧ k<9 ∧ edge i j ∈ Window.sides ∧ edge i k ∈ Window.sides ∧
      (j=1 ∨ j=7) ∧ (k=3 ∨ k=5) := by
  simp [fork] at h
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide

theorem faceFork (h : e ∈ Window.turns 16) :
    ∃ i j k, fork i j k ∧ ∀ c : Fin 9, ¬Window.avoids e c.val →
      c.val=i ∨ c.val=j ∨ c.val=k := by
  have r : Window.turns 16 = [(8,1,2),(2,4,32),(128,64,8),(32,256,128)] := by decide
  rw [r] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact ⟨0,1,3,by decide⟩
  · exact ⟨2,1,5,by decide⟩
  · exact ⟨6,7,3,by decide⟩
  exact ⟨8,7,5,by decide⟩

theorem bypass (z : Clear D) (bal : Balanced D) (w : WindowAt D a)
    (u : Reach (disk D) s) (d : sparse a s b)
    (m : i<9) (n : j<9) (p : edge i j ∈ Window.sides) :
    ∃ c, entry D a s b c ∧ c≠i ∧ c≠j := by
  obtain ⟨q,v,r⟩ := (side a m n).mp p
  have h : src q ∈ nine a := by rw [v];exact mem a m
  have t : dst q ∈ nine a := by rw [r];exact mem a n
  have l : ((!b)=true → num (nine a) s ≤ 2) ∧ ((!b)=false → 7 ≤ num (nine a) s) := by
    unfold sparse at d
    cases b <;> simp [d]
  obtain ⟨x,g,y⟩ := PairMoves.exterior z bal u w l
  obtain ⟨f,o,j1,n1⟩ := supplyAway z w h t g y
  refine ⟨_,⟨f,o,j1,rfl⟩,?_,?_⟩
  · intro b1
    apply n1
    left;rw [v,← b1,onto j1]
  intro b1
  apply n1
  right;rw [r,← b1,onto j1]

theorem trapped (z : Clear D) (bal : Balanced D) (w : WindowAt D a)
    (u : Reach (disk D) s) (d : sparse a s b) (h : e ∈ Window.turns 16)
    (m : ¬free D a s b e) :
    ∃ i j k, fork i j k ∧ entry D a s b j ∧ entry D a s b k ∧
      ∀ c, entry D a s b c → c=i ∨ c=j ∨ c=k := by
  obtain ⟨i,j,k,p,y⟩ := faceFork h
  obtain ⟨q,r,t,l,x,_⟩ := forkInfo p
  have f (c) (g : entry D a s b c) : c=i ∨ c=j ∨ c=k :=
    y ⟨c,(slot g).1⟩ (fun v => m ⟨c,g,v⟩)
  obtain ⟨c,g,v,o⟩ := bypass z bal w u d q r l
  obtain ⟨c',g',v',o'⟩ := bypass z bal w u d q t x
  have g1 : c=k := ((f c g).resolve_left v).resolve_left o
  have g2 : c'=j := ((f c' g').resolve_left v').resolve_right o'
  exact ⟨i,j,k,p,g2 ▸ g',g1 ▸ g,f⟩
#print axioms trapped
end Torque.Mask
