import MaskStock
namespace Torque.Mask
open PairMoves
variable {D Z : List Site} {a x : Site} {s t : Bits} {b : Bool} {e : Hop} {l : List Hop}

def Funnel (D Z : List Site) (a : Site) (s : Bits) (b : Bool) :=
  ∀ p, Available D a s (!b) (src p) → dst p ∈ nine a → src p ∈ Z

def Feed (D Z : List Site) (a : Site) (s : Bits) (b : Bool) (x : Site) :=
  PairMoves.beyond D a x ∧ x ∉ Z ∧
  ∃ t l, Route (PairMoves.beyond D a) s t l ∧ t x = !b ∧ num Z t = num Z s

theorem beyondMove (h : Feed D Z a s b (src e))
    (k : PairMoves.beyond D a (dst e)) (m : dst e ∉ Z) :
    Feed D Z a s b (dst e) := by
  obtain ⟨r,n,t,l,p,i,j⟩ := h
  refine ⟨k,m,?_⟩
  by_cases y : t (dst e) = !b
  · exact ⟨t,l,p,y,j⟩
  have d : t (dst e) = b := by cases b <;> simpa using y
  have f : live (PairMoves.beyond D a) t (inward e b) := by
    cases b <;> simp [live,inward,r,k,i,d]
  refine ⟨_,_,p.app (.single f),?_,?_⟩
  · cases b <;> simp [inward,step,hit,d]
  apply Eq.trans _ j
  apply congrArg List.length
  apply List.filter_congr
  intro x w
  have u : src e ≠ x := by rintro rfl;contradiction
  have v : dst e ≠ x := by rintro rfl;contradiction
  cases b <;> simp [inward,step,hit,u,v]

theorem improve (z : Clear D) (bal : Balanced D) (w : WindowAt D a)
    (u : Reach (disk D) s) (d : sparse a s b) (g : Zone (PairMoves.beyond D a) Z)
    (n : Z.length ≤ 5) (f : Funnel D Z a s b) (h : 0 < deficit Z s b) :
    ∃ t l, Route (PairMoves.beyond D a) s t l ∧ deficit Z t b < deficit Z s b := by
  obtain ⟨x,k,m,i⟩ := reserve z bal w u d g n h
  by_contra no
  have start : Feed D Z a s b x := ⟨k,m,s,[],.nil _ _,i,rfl⟩
  have close (p) (_ : disk D (src p)) (v : disk D (dst p)) (j : Feed D Z a s b (src p)) :
      Feed D Z a s b (dst p) := by
    by_cases t : dst p ∈ Z
    · obtain ⟨r,y,q,l,c,o,e⟩ := j
      have eq : deficit Z q b = deficit Z s b := by rw [deficit,deficit,e]
      obtain ⟨_,_,a1,a2⟩ := enterStock g r y t o (eq.symm ▸ h)
      exact False.elim (no ⟨_,_,c.app a1,a2.trans_eq eq⟩)
    refine beyondMove j ⟨v,?_⟩ t
    intro a1
    obtain ⟨r,y,q,l,c,o,_⟩ := j
    exact y (f p ⟨r,q,l,c,o⟩ a1)
  have p := z.conn _ close x k.1 start _ (nineSub w (mem a (by decide : 0<9)))
  exact p.1.2 (mem a (by decide : 0<9))

theorem gather {s : Bits} (z : Clear D) (bal : Balanced D) (w : WindowAt D a)
    (u : Reach (disk D) s) (d : sparse a s b) (g : Zone (PairMoves.beyond D a) Z)
    (n : Z.length ≤ 5) (f : Funnel D Z a s b) :
    ∃ t l, Route (PairMoves.beyond D a) s t l ∧ Uniform Z (!b) t := by
  by_cases h : deficit Z s b = 0
  · exact ⟨s,[],.nil _ _,(fullIff _ _ _).mp h⟩
  obtain ⟨t,l,r,i⟩ := improve z bal w u d g n f (Nat.pos_of_ne_zero h)
  have v := (subroute r (B:=disk D) (fun _ m => m.1)).reach.mp u
  have eq : num (nine a) s = num (nine a) t := congrArg List.length
    (List.filter_congr fun x j => r.outside x (fun m => m.2 j))
  have k : sparse a t b := eq.symm.trans d
  have y : Funnel D Z a t b := by
    rintro p ⟨m,q,j,h,o⟩ e
    exact f p ⟨m,q,_,r.app h,o⟩ e
  obtain ⟨_,_,p,q⟩ := gather z bal w v k g n y
  exact ⟨_,_,r.app p,q⟩
termination_by deficit Z s b
#print axioms gather
end Torque.Mask
