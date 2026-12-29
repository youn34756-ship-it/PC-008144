import RimCluster
namespace Torque.Spine
open Prune
variable {D E F : List Site} {o w x y z : Site} {p q r t : Hop}

structure Half (D : List Site) (p : Hop) (x : Site) : Prop where
  a : src p ∈ D
  b : dst p ∈ D
  side : Entry D p x
  big : (D.filter color).length ≤ (componentOff D p x).length

theorem existsHalf (d : Passed D) (a : src p ∈ D) (b : dst p ∈ D) (v : Entry D p x) :
    ∃ y, Half D p y := by
  by_contra no
  exact d.no (.neck (q:=p) ⟨a,b,⟨x,v⟩,fun y j => Nat.lt_of_not_ge
    (fun h => no ⟨y,a,b,j,h⟩)⟩)

theorem Half.nd (h : Half D p x) (n : D.Nodup) : (componentOff D p x).Nodup :=
  (List.nodup_cons.mp (List.nodup_cons.mp (n.perm (removeEnds h.a h.b))).2).2.filter _

theorem Half.base (h : Half D p x) (n : D.Nodup) : x ∈ componentOff D p x :=
  List.mem_filter.mpr ⟨h.side.present h.a h.b n,inPart_iff.mpr .start⟩

theorem Half.member (h : Half D p x) (n : D.Nodup) (i : y ∈ componentOff D p x) :
    y ∈ D ∧ ¬hit p y := (remainIff n h.a h.b).mp (List.mem_filter.mp i).1

theorem Half.step (h : Half D p x) (n : D.Nodup) (a : y ∈ componentOff D p x)
    (b : z ∈ D) (m : ¬hit p z) (e : adjacentTo y z) : z ∈ componentOff D p x := by
  obtain ⟨q,rfl,rfl⟩ := e
  obtain ⟨i,j⟩ := h.member n a
  refine List.mem_filter.mpr ⟨(remainIff n h.a h.b).mpr ⟨b,m⟩,
    inPart_iff.mpr (.extend (inPart_iff.mp (List.mem_filter.mp a).2) i b ?_)⟩
  intro u k l
  rcases l with rfl|rfl <;> contradiction

theorem Half.connected (h : Half D p x) (n : D.Nodup) :
    Connected (disk (componentOff D p x)) := by
  apply Prune.connIff.mpr
  intro P a y i z j
  have reach (v) (m : v ∈ componentOff D p x) : P x ↔ P v := by
    have r := inPart_iff.mp (List.mem_filter.mp m).2
    clear m
    suffices v ∈ componentOff D p x ∧ (P x ↔ P v) from this.2
    induction r with
    | start => exact ⟨h.base n,Iff.rfl⟩
    | @extend q _ _ b c ih =>
      have k := h.step n ih.1 b (fun t => c _ t (.inr rfl)) ⟨q,rfl,rfl⟩
      exact ⟨k,ih.2.trans (a ih.1 k ⟨q,rfl,rfl⟩)⟩
  exact (reach y i).symm.trans (reach z j)

theorem Half.meet (g : Half D p x) (h : Half D q y) (n : D.Nodup) (bal : Balanced D)
    (a : src p ∉ componentOff D q y) : ∃ z ∈ componentOff D p x, z ∈ componentOff D q y := by
  by_contra no
  have m : (componentOff D p x ++ componentOff D q y).Nodup := List.nodup_append.mpr
    ⟨g.nd n,h.nd n,by rintro z i w j rfl;exact no ⟨z,i,j⟩⟩
  have k : src p ∉ componentOff D p x ++ componentOff D q y := by
    intro i
    exact (List.mem_append.mp i).elim (fun r => (g.member n r).2 (.inl rfl)) a
  have i : componentOff D p x ++ componentOff D q y ⊆ D := fun _ j =>
    (List.mem_append.mp j).elim (fun r => (g.member n r).1) (fun r => (h.member n r).1)
  have e := List.Nodup.length_le_of_subset (List.nodup_cons.mpr ⟨k,m⟩)
    (List.cons_subset.mpr ⟨g.a,i⟩)
  rw [List.length_cons,List.length_append, halfSize bal] at e
  have l := g.big
  have t := h.big
  omega
#print axioms Half.meet
end Torque.Spine
