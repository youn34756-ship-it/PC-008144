import SpinePart
namespace Torque.Spine
open Prune
variable {D E F : List Site} {o w x y z : Site} {p q r t : Hop}

theorem arms (d : Passed D) (a : Arm (disk D) o p) (b : Arm (disk D) o q)
    (n : dst p ≠ dst q) (m : Joined D o (dst p) (dst q)) : ∃ x, Half D p x := by
  have i : src p ∈ D := a.root.symm ▸ a.start
  have j : dst p ∈ D := a.tip
  have f := b.root.trans a.root.symm
  have r : dst q ∈ wing D (src p) (dst p) :=
    inWing.mpr ⟨b.tip,fun e => ends q (f.trans e.symm),by rw [a.root];exact m⟩
  obtain ⟨_,u⟩ := armEntry d.solid i j f r n.symm
  exact existsHalf d i j u

theorem hasHalf (d : Passed D) (nt : NontrivialBase (disk D)) : ∃ p x, Half D p x := by
  obtain ⟨o,p,q,r,h⟩ := nt
  by_cases a : Joined D o (dst p) (dst q)
  · exact ⟨p,arms d h.a h.b h.ab a⟩
  by_cases b : Joined D o (dst q) (dst r)
  · exact ⟨q,arms d h.b h.c h.bc b⟩
  by_cases c : Joined D o (dst r) (dst p)
  · exact ⟨r,arms d h.c h.a h.ca c⟩
  exact False.elim (d.no (.fork (o:=o) ⟨h.a.start,_,h.a.tip,_,h.b.tip,_,h.c.tip,
    h.a.ne.symm,h.b.ne.symm,h.c.ne.symm,a,b,c⟩))

def Minimal (D : List Site) (p : Hop) (x : Site) := Half D p x ∧
  ∀ q y, Half D q y → (componentOff D p x).length ≤ (componentOff D q y).length

theorem leastHalf (d : Passed D) (nt : NontrivialBase (disk D)) : ∃ p x, Minimal D p x := by
  classical
  have h : ∃ n, ∃ p x, Half D p x ∧ (componentOff D p x).length=n := by
    obtain ⟨p,x,m⟩ := hasHalf d nt
    exact ⟨_,p,x,m,rfl⟩
  obtain ⟨p,x,m,u⟩ := Nat.find_spec h
  exact ⟨p,x,m,fun q y j => u.le.trans (Nat.find_min' h ⟨q,y,j,rfl⟩)⟩

theorem narrower (d : Passed D) (a : Half D p x) (b : Half D q y)
    (i : src p ∉ componentOff D q y) (j : dst p ∉ componentOff D q y)
    (k : x ∉ componentOff D q y) :
    (componentOff D q y).length < (componentOff D p x).length := by
  obtain ⟨z,l,m⟩ := a.meet b d.nd d.bal i
  have s : componentOff D q y ⊆ componentOff D p x := by
    intro v h
    apply b.connected d.nd (fun w => w ∈ componentOff D p x) _ z m l v h
    intro r _ v h
    apply a.step d.nd h (b.member d.nd v).1 _ ⟨r,rfl,rfl⟩
    rintro (t|t)
    · exact i (t.symm ▸ v)
    exact j (t.symm ▸ v)
  exact List.Nodup.length_le_of_subset (List.nodup_cons.mpr ⟨k,b.nd d.nd⟩)
    (List.cons_subset.mpr ⟨a.base d.nd,s⟩)

theorem touching (d : Passed D) (m : Minimal D p x) (b : Half D q y) :
    src p ∈ componentOff D q y ∨ dst p ∈ componentOff D q y ∨ x ∈ componentOff D q y := by
  by_contra! h
  exact (narrower d m.1 b h.1 h.2.1 h.2.2).not_ge (m.2 q y b)
#print axioms touching
end Torque.Spine
