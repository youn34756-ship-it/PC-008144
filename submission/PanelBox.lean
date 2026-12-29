import PanelLaw
namespace Torque.PairMoves
variable {D : List Site} {q r t p : Hop}

theorem otherSide (h : Box q r t p) :
    (src t = portL q ∧ dst t = portR (rev q)) ∨
    (src t = portR q ∧ dst t = portL (rev q)) := by
  have b : Box (rev q) (rev p) (rev t) (rev r) := by
    constructor
    · simp [h.finish]
    · simp [h.right]
    · simp [h.left]
    · simp [h.start]
    · exact h.opposite.reverse
    exact h.across.symm.reverse
  have a := h.ports
  have c := b.ports
  rw [revSrc] at c
  obtain ⟨x,y,d⟩ := q
  obtain ⟨u,v,j⟩ := t
  cases d <;> cases j <;> simp [src,dst,portL,portR,dx,dy,rev,opp] at a c ⊢ <;> omega

theorem covered (z : Clear D) (h : Box q r t p) (a : src q ∈ D) (b : dst q ∈ D)
    (c : src t ∈ D) (d : dst t ∈ D) :
    ∃ w, WindowAt D w ∧ src q ∈ nine w ∧ dst q ∈ nine w ∧ src t ∈ nine w ∧ dst t ∈ nine w := by
  have corners (e : Hop) (i : src e ∈ D) (j : dst e ∈ D) (l : portL e ∈ D) (k : portR (rev e) ∈ D) :
      ∃ w, WindowAt D w ∧ src e ∈ nine w ∧ dst e ∈ nine w ∧ portL e ∈ nine w ∧ portR (rev e) ∈ nine w := by
    have g : Full D (dualL e) := by
      obtain ⟨x,y,v⟩ := e
      cases v <;> simp [Full,SquareCorner,dualL,src,dst,portL,portR,rev,opp,dx,dy,
        ← sub_eq_add_neg] at * <;> grind
    obtain ⟨w,u,m⟩ := z.windows.2.2.2 _ g
    refine ⟨w,u,?_⟩
    have f (v) (t : vertexOf (dualL e) v) : v ∈ nine w := nineExact.mpr (m v t)
    refine ⟨f _ ?_,f _ ?_,f _ ?_,f _ ?_⟩
    all_goals
      obtain ⟨x,y,v⟩ := e
      cases v <;> simp [vertexOf,dualL,src,dst,portL,portR,rev,opp,dx,dy,← sub_eq_add_neg]
  rcases otherSide h with ⟨i,j⟩|⟨i,j⟩
  · rw [i] at c;rw [j] at d
    rw [i,j]
    exact corners q a b c d
  rw [i] at c;rw [j] at d
  obtain ⟨w,u,m,n,l,k⟩ := corners (rev q) (by simpa using b) (by simpa using a) d (by simpa [revInvol] using c)
  rw [i,j]
  exact ⟨w,u,by simpa using n,by simpa using m,by simpa [revInvol] using k,l⟩

theorem localize {A B : Board} {s w : Bits} {l : List Hop}
    (h : Route A s w l) (m : OnPanel B l) : Route B s w l := by
  induction l generalizing s with
  | nil => exact ⟨trivial,h.ends⟩
  | cons e l ih =>
    obtain ⟨v,r⟩ := cutRoute h
    obtain ⟨i,j⟩ := m e (by simp)
    exact ⟨⟨⟨i,j,v.2.2⟩,(ih r fun _ a => m _ (List.mem_cons_of_mem _ a)).valid⟩,h.ends⟩
#print axioms covered
end Torque.PairMoves
