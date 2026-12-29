import Cover
namespace Torque
variable {D E : List Site} {p q : Hop} {x : Site}

theorem extendConnected (c : Connected (disk E)) (m : src p = x) (n : dst p ∈ E) :
    Connected (disk (x::E)) := by
  intro U k v i a w j
  have forwardU : U x → U (dst p) := by
    intro h
    exact k p (by simp [disk,m]) (List.mem_cons_of_mem _ n) (by rwa [m])
  have backU : U (dst p) → U x := by
    intro h
    have b := k (rev p) (List.mem_cons_of_mem _ n) (by simp [disk,m]) h
    rwa [revDst,m] at b
  have inside := c U (fun q l r => k q (List.mem_cons_of_mem _ l) (List.mem_cons_of_mem _ r))
  have g : U (dst p) := by
    rcases List.mem_cons.mp i with rfl|e
    · exact forwardU a
    exact inside v e a _ n
  rcases List.mem_cons.mp j with rfl|e
  · exact backU g
  exact inside _ n g _ e

theorem twoInto (solid : Solid D) (c : Connected (disk E)) (sub : E ⊆ D)
    (m : x ∈ D) (n : x ∉ E) (a : src p = x) (b : dst p ∈ E)
    (k : src q = x) (j : dst q ∈ E) (e : dst q ≠ dst p) : ∃ w, Full D w := by
  obtain ⟨l,g,z,d⟩ := closeArms c sub m a k b j
  have t : x ≠ dst q := k ▸ ends q
  have u : x ≠ dst p := a ▸ ends p
  have curr : current l p = 1 := by
    rw [d p (by rwa [a])]
    simp [direction,a,k,t.symm,u,e]
  have r := (dualDiff z p).trans curr
  by_cases s : winding l (dualL p) = 0
  · exact ⟨dualR p,filled solid g z (by omega)⟩
  exact ⟨_,filled solid g z s⟩

theorem growCycle {E : List Site} {p : Hop} {x : Site}
    (solid : Solid D) (none : ∀ y ∈ D, ¬ EndSite D y)
    (c : Connected (disk E)) (sub : E ⊆ D) (nd : E.Nodup)
    (m : x ∈ D) (n : x ∉ E) (a : src p = x) (b : dst p ∈ E) : ∃ w, Full D w := by
  have more : ∃ q, src q = x ∧ dst q ∈ D ∧ dst q ≠ dst p := by
    by_contra k
    apply none _ m
    intro u v i j
    have same {t} (h : Arm (disk D) x t) : dst t = dst p := by
      by_contra e
      exact k ⟨t,h.root,h.tip,e⟩
    exact (same i).trans (same j).symm
  obtain ⟨q,k,j,e⟩ := more
  by_cases r : dst q ∈ E
  · exact twoInto solid c sub m n a b k r e
  have up : x::E ⊆ D := List.cons_subset.mpr ⟨m,sub⟩
  have clean := List.nodup_cons.mpr (And.intro n nd)
  have t : x ≠ dst q := k ▸ ends q
  have bound := List.Nodup.length_le_of_subset clean up
  exact growCycle (p:=rev q) solid none (extendConnected c a b) up clean
    j (by simp [r,t.symm]) rfl (by simp [k])
termination_by D.length - E.length
decreasing_by simp only [List.length_cons] at *;omega
#print axioms growCycle

theorem Solid.feature (s : Solid D) (m : x ∈ D) :
    (∃ w ∈ D, EndSite D w) ∨ ∃ w, Full D w := by
  by_cases h : ∃ w ∈ D, EndSite D w
  · exact .inl h
  have n (v) (i : v ∈ D) : ¬EndSite D v := fun a => h ⟨v,i,a⟩
  have one : ∃ p, Arm (disk D) x p := by
    by_contra z
    apply n _ m
    intro p q a _
    exact (z ⟨p,a⟩).elim
  obtain ⟨p,a⟩ := one
  have c : Connected (disk [dst p]) := by
    intro U _ y i b w j
    simp [disk] at i j
    rwa [j,← i]
  exact .inr (growCycle (p:=p) s n c (by simp [show dst p ∈ D from a.tip])
    (by simp) m (by simp [a.ne]) a.root (by simp))

theorem Solid.required (s : Solid D) (m : x ∈ D) (nd : D.Nodup) (bal : Balanced D)
    (conn : Connected (disk D)) (c : Complete nd) :
    NontrivialBase (disk D) ∧ ¬Obstructed D := by
  refine ⟨?_,fun h => h.fails nd bal conn c⟩
  by_contra thin
  rcases s.feature m with ⟨w,i,e⟩|⟨⟨u,v⟩,i,j,k,l⟩
  · exact pathFails nd bal conn thin i e c
  have box : Box ⟨u,v,.east⟩ ⟨u,v,.north⟩ ⟨u,v+1,.east⟩ ⟨u+1,v+1,.south⟩ := by
    constructor <;> simp [apart,hit,src,dst,dx,dy] <;> grind
  exact squareFails nd bal conn thin box i (by simpa [dst,dx,dy] using j) k
    (by simpa [dst,dx,dy] using l) c
#print axioms Solid.required
end Torque
