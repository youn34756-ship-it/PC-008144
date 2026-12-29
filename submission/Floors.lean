import Cylinder
namespace Torque

@[simp] theorem revSrc (p : Hop) : src (rev p) = dst p := rfl
@[simp] theorem revDst (p : Hop) : dst (rev p) = src p := by
  simp [rev,dst,src,revX,revY,Int.add_neg_cancel_right]

theorem hitRev (p : Hop) (v : Site) : hit (rev p) v ↔ hit p v := by
  simp only [hit,revSrc,revDst];exact or_comm

theorem undoStep (s : Bits) (p : Hop) : step (step s p) (rev p) = s := by
  funext v
  simp only [step,hitRev];split <;> simp

theorem reverseLive {B s p} (h : live B s p) : live B (step s p) (rev p) := by
  obtain ⟨a,b,c,d⟩ := h
  simp [live,a,b,c,d,step,hit]

theorem apart.symm {p q} (a : apart p q) : apart q p := fun x hx hy => a x hy hx

theorem apart.other {p q B s} (a : apart p q) (w : live B s q) :
    live B (step s p) q := by
  have i : ¬ hit p (src q) := fun hp => a _ hp (Or.inl rfl)
  have j : ¬ hit p (dst q) := fun hp => a _ hp (Or.inr rfl)
  simpa [live,step,i,j] using w

theorem swapStep (s : Bits) (p q : Hop) :
    step (step s p) q = step (step s q) p := by
  funext v;unfold step;split_ifs <;> rfl

/-- Every legal hop word has an even schedule, with one idle layer
per hop to put the source on the white sublattice. -/
def schedule : List Hop → List (List Hop)
  | [] => []
  | p :: t => if color (src p) then [p]::[]::schedule t else []::[p]::schedule t

theorem timetable (l : List Hop) :
    (schedule l).flatten = l ∧ finish true (schedule l) = true := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons p t ih =>
    cases b : color (src p) <;> simp [schedule,b,finish,ih.1,ih.2]

theorem singleton {B s p} (h : live B s p) :
    layer B (color (src p)) [p] := by
  simp [layer,h.1,h.2.1]

theorem scheduled {B s l} (h : ready B s l) :
    matchings B true (schedule l) := by
  induction l generalizing s with
  | nil => trivial
  | cons p t ih =>
    rw [ready] at h
    have a := singleton h.1
    have r := ih h.2
    have em (b) : layer B b [] := by simp [layer]
    cases b : color (src p) <;> rw [b] at a <;> simp [schedule,b,matchings,r,a,em]

theorem realization {B l} (h : ready B color l) (loop : same B (go color l) color) :
    matchings B true (schedule l) ∧ finish true (schedule l) = true ∧
    (schedule l).flatten = l ∧ fill B noneV (schedule l) noneV := by
  obtain ⟨e,t⟩ := timetable l
  have a := scheduled h
  refine ⟨a,t,e,(evenCylinder a t).mpr ?_⟩
  rw [e]
  exact ⟨h,loop⟩

#print axioms realization
end Torque
