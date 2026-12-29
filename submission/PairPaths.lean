import PairEntry
namespace Torque.PairMoves

def between (x y t : ℤ) := (x ≤ t ∧ t ≤ y) ∨ (y ≤ t ∧ t ≤ x)
def block (a b z : Site) := between a.1 b.1 z.1 ∧ between a.2 b.2 z.2

variable {B : Board} {U : Site → Prop} {a b x y : Site}
theorem through (k : ∀ e, B (src e) → B (dst e) → U (src e) → U (dst e))
    {x : Site} (h : U x) (all : ∀ z, block x y z → B z) : U y := by
  by_cases c : x=y
  · exact c ▸ h
  have step : ∃ e, src e = x ∧ block x y (dst e) ∧
      ((dst e).1-y.1).natAbs + ((dst e).2-y.2).natAbs <
        (x.1-y.1).natAbs + (x.2-y.2).natAbs := by
    obtain ⟨i,j⟩ := x
    obtain ⟨u,v⟩ := y
    rw [Prod.ext_iff] at c
    rcases lt_trichotomy i u with f|f|f
    · exact ⟨⟨i,j,.east⟩,rfl,by simp [dst,dx,dy,block,between];omega⟩
    · by_cases w : j < v
      · exact ⟨⟨i,j,.north⟩,rfl,by simp [dst,dx,dy,block,between];omega⟩
      exact ⟨⟨i,j,.south⟩,rfl,by simp [dst,dx,dy,block,between];omega⟩
    exact ⟨⟨i,j,.west⟩,rfl,by simp [dst,dx,dy,block,between];omega⟩
  obtain ⟨e,rfl,d,l⟩ := step
  have m := k e (all _ (by unfold block between;omega)) (all _ d) h
  apply through k m
  intro z u
  exact all z (by unfold block between at *;omega)
termination_by (x.1-y.1).natAbs + (x.2-y.2).natAbs

theorem bothConnected (a b : Site) : Connected (disk (region a b)) := by
  intro U k x i h y j
  apply through k h
  intro z m
  rw [disk,exactRegion] at i j ⊢
  unfold block between at m
  unfold InWindow at *
  omega

def privateSites (a b : Site) := (nine a).filter fun v => decide (v ∉ nine b)
theorem privateExact : x ∈ privateSites a b ↔ InWindow a x ∧ ¬InWindow b x := by
  simp [privateSites,nineExact]

theorem privateConnected (a b : Site) : Connected (disk (privateSites a b)) := by
  intro U k x i h y j
  rw [disk,privateExact] at i j
  have turn : ∃ w, InWindow a w ∧ ¬ InWindow b w ∧
      (w = (x.1,y.2) ∨ w = (y.1,x.2)) := by
    by_cases e : InWindow b (x.1,y.2)
    · refine ⟨(y.1,x.2),?_,?_,Or.inr rfl⟩ <;> simp only [InWindow] at * <;> omega
    exact ⟨_,by simp only [InWindow] at *;omega,e,Or.inl rfl⟩
  obtain ⟨w,r,s,t⟩ := turn
  have line {u v : Site} (f : InWindow a u ∧ ¬InWindow b u)
      (g : InWindow a v ∧ ¬InWindow b v) (e : u.1=v.1 ∨ u.2=v.2) (p : U u) : U v := by
    apply through k p
    intro z m
    rw [disk,privateExact]
    unfold block between at m
    unfold InWindow at f g ⊢
    omega
  apply line ⟨r,s⟩ j (by rcases t with rfl|rfl <;> simp)
  exact line i ⟨r,s⟩ (by rcases t with rfl|rfl <;> simp) h
#print axioms privateConnected
end Torque.PairMoves
