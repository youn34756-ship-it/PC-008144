import MaskAvoid
namespace Torque.Mask
open PairMoves
variable {D : List Site} {a : Site} {s : Bits} {b : Bool} {c : ℕ}

def entry (D : List Site) (a : Site) (s : Bits) (b : Bool) (c : ℕ) :=
  ∃ e, Available D a s (!b) (src e) ∧ dst e ∈ nine a ∧ idx a (dst e) = c

theorem slot (k : entry D a s b c) : Window.sideSlot c := by
  obtain ⟨e,h,m,rfl⟩ := k
  refine ⟨bound m,?_⟩
  intro t
  have r := onto m
  rw [t,show pos a 4 = a by simp [pos]] at r
  have i := h.1.2
  rw [r] at i
  obtain ⟨x,y,d⟩ := e
  cases d <;> simp [nineExact,InWindow,src,dst,dx,dy] at i <;> omega

theorem canEnter (z : Clear D) (bal : Balanced D) (w : WindowAt D a)
    (u : Reach (disk D) s) (d : sparse a s b) :
    ∃ c, entry D a s b c ∧ Window.cornerSlot c := by
  have m : ((!b)=true → num (nine a) s ≤ 2) ∧ ((!b)=false → 7 ≤ num (nine a) s) := by
    unfold sparse at d
    cases b <;> simp [d]
  obtain ⟨e,h,j,v⟩ := obtainCorner z bal w u m
  exact ⟨_,⟨e,h,j,rfl⟩,v⟩

noncomputable def centered (D : List Site) (a : Site) (s : Bits) (b : Bool) :=
  label (detector (disk D)) a (blank a s) b

theorem freeClass (z : Clear D) (bal : Balanced D) (w : WindowAt D a)
    (u : Reach (disk D) s) (d : sparse a s b) (k : entry D a s b c) :
    ∃ g, ∀ e ∈ Window.turns 16, Window.avoids e c →
      Window.central (centered D a s b) e = g := by
  have m := slot k
  obtain ⟨p,⟨o,t,l,r,y⟩,n,rfl⟩ := k
  obtain ⟨g,h⟩ := second z bal w u d r o n y m.2
  obtain ⟨f,x⟩ := supplySheet (detectorLaws _) (fun _ j => nineSub w j) r o n y
  refine ⟨f 16 + g (16 ^^^ 2^idx a (dst p)) + -f 16,?_⟩
  intro e j i
  rw [← Window.limited x h m j i,add_neg_cancel_right];rfl

def free (D : List Site) (a : Site) (s : Bits) (b : Bool) (e : Window.Turn) :=
  ∃ c, entry D a s b c ∧ Window.avoids e c

theorem easyTurns (z : Clear D) (bal : Balanced D) (w : WindowAt D a)
    (u : Reach (disk D) s) (d : sparse a s b) :
    ∃ g, ∀ e ∈ Window.turns 16, free D a s b e →
      Window.central (centered D a s b) e = g := by
  obtain ⟨c,k,i⟩ := canEnter z bal w u d
  obtain ⟨g,v⟩ := freeClass z bal w u d k
  refine ⟨g,?_⟩
  rintro e j ⟨l,r,m⟩
  obtain ⟨t,n,o,p⟩ := Window.joint i (slot r)
  obtain ⟨_,f⟩ := freeClass z bal w u d r
  rw [f _ j m,← f _ n p,v _ n o]
#print axioms easyTurns
end Torque.Mask
