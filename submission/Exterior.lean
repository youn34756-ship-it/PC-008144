import Winding
namespace Torque
variable {D : List Site} {l : List Hop} {v : Site} {p : Hop}

def Solid (D : List Site) := Connected (fun x => x ∉ D)
def Ground (D : List Site) (l : List Hop) := ∀ p ∈ l, src p ∈ D ∧ dst p ∈ D

theorem noCurrent (h : ∀ q ∈ l, ¬Uses p q) : current l p = 0 := by
  induction l with
  | nil => simp [current]
  | cons q l ih =>
    have k := h q (List.mem_cons_self ..)
    rw [Uses,not_or] at k
    have m := ih (fun r i => h r (List.mem_cons_of_mem _ i))
    simp only [current,List.map_cons,List.sum_cons] at *
    simp [m,direction,k.1,k.2]

theorem Ground.missing (g : Ground D l) (h : src p ∉ D) : current l p = 0 := by
  apply noCurrent
  intro q i k
  obtain ⟨a,b⟩ := g q i
  exact h (((k.hitEq _).mpr (.inl rfl)).elim (fun e => e ▸ a) (fun e => e ▸ b))

def FlatAt (l : List Hop) (v : Site) :=
  winding l v = 0 ∧ winding l (v.1-1,v.2) = 0 ∧ winding l (v.1,v.2-1) = 0 ∧
    winding l (v.1-1,v.2-1) = 0

theorem FlatAt.adj (h : FlatAt l (src p)) : winding l (dualL p) = 0 := by
  obtain ⟨x,y,d⟩ := p
  cases d <;> simp [FlatAt,src,dualL] at * <;> grind

theorem flatOfMissing (g : Ground D l) (c : Circulation l) (n : v ∉ D) :
    winding l (v.1,v.2) = winding l (v.1-1,v.2) ∧
    winding l (v.1,v.2) = winding l (v.1,v.2-1) ∧
    winding l (v.1-1,v.2) = winding l (v.1-1,v.2-1) := by
  obtain ⟨x,y⟩ := v
  have k (d : Dir) := sub_eq_zero.mp ((dualDiff c ⟨x,y,d⟩).trans (g.missing n))
  exact ⟨by simpa [dualL,dualR,rev,opp,dx,dy] using (k .north).symm,
    by simpa [dualL,dualR,rev,opp,dx,dy] using k .east,
    by simpa [dualL,dualR,rev,opp,dx,dy,← sub_eq_add_neg] using (k .west).symm⟩

theorem beyond (D : List Site) : ∃ a : ℤ, ∀ x ∈ D, x.1 < a := by
  induction D with
  | nil => exact ⟨0,by simp⟩
  | cons y L ih =>
    obtain ⟨a,h⟩ := ih
    refine ⟨max a (y.1+1),?_⟩
    intro x i
    rcases List.mem_cons.mp i with rfl|i
    · omega
    have := h x i
    omega

theorem exterior (s : Solid D) (g : Ground D l) (c : Circulation l) (n : v ∉ D) :
    FlatAt l v := by
  obtain ⟨a,h⟩ := beyond D
  have m : (a,0) ∉ D := fun j => (lt_irrefl a) (h _ j)
  have w : winding l (a,0) = 0 := by
    unfold winding
    have e (p) (i : p ∈ l) : crossRay (a,0) p = 0 := by
      have b : p.x < a := h _ (g p i).1
      simp [crossRay,not_lt_of_ge (le_of_lt b)]
    rw [show l.map (crossRay (a,0)) = l.map (fun _ => (0 : ℤ)) from
      List.map_congr_left e]
    simp
  have start : FlatAt l (a,0) := by
    obtain ⟨i,j,k⟩ := flatOfMissing g c m
    exact ⟨w,i.symm.trans w,j.symm.trans w,k.symm.trans (i.symm.trans w)⟩
  apply s (FlatAt l) _ _ m start _ n
  intro p _ j k
  have e : winding l (dualL (rev p)) = 0 := by
    have u := dualDiff c (rev p)
    rw [g.missing (p:=rev p) j,dualR,revInvol,FlatAt.adj (p:=p) k] at u
    omega
  obtain ⟨r,t,b⟩ := flatOfMissing g c j
  obtain ⟨x,y,d⟩ := p
  cases d <;> simp [FlatAt,dst,dualL,rev,opp,dx,dy,← sub_eq_add_neg] at e r t b ⊢ <;> omega

def Full (D : List Site) (x : Site) := x ∈ D ∧ SquareCorner D x
theorem filled (s : Solid D) (g : Ground D l) (c : Circulation l) (w : winding l v ≠ 0) :
    Full D v := by
  obtain ⟨x,y⟩ := v
  refine ⟨?_,?_,?_,?_⟩ <;> by_contra m
  · exact w (exterior s g c m).1
  · exact w (by simpa using (exterior s g c m).2.1)
  · exact w (by simpa using (exterior s g c m).2.2.1)
  exact w (by simpa using (exterior s g c m).2.2.2)
#print axioms filled
end Torque
