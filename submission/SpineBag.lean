import SpineShore
namespace Torque.Spine
open Prune
variable {D E F : List Site} {o w x y z : Site} {p q r t : Hop}
variable {a b c f g : Site} {P : Site → Prop}
variable {base : Patch.Faces}
open PairMoves
open Torque.Star
variable {n k : ℕ} {Z : Patch.Frame (disk D) n} {L U W : List Site}

noncomputable def bag (D : List Site) (p : Hop) (x : Site) :=
  (remainder D p).filter fun v => decide (v ∉ componentOff D p x)

theorem inBag (d : Passed D) (h : Half D p x) :
    y ∈ bag D p x ↔ (y ∈ D ∧ ¬hit p y) ∧ y ∉ componentOff D p x := by
  simp only [bag,List.mem_filter,decide_eq_true_eq,remainIff d.nd h.a h.b]

theorem bagSide (d : Passed D) (h : Half D p x) : Side (disk D) p (bag D p x) := by
  constructor
  · exact fun _ i => ((inBag d h).mp i).1.2
  intro q i j k
  have l : ¬hit p (src q) := fun z => k _ z (.inl rfl)
  have r : ¬hit p (dst q) := fun z => k _ z (.inr rfl)
  rw [inBag d h,inBag d h]
  exact ⟨fun a => ⟨⟨j,r⟩,fun t => a.2 (h.step d.nd t i l (nearSwap ⟨q,rfl,rfl⟩))⟩,
    fun a => ⟨⟨i,l⟩,fun t => a.2 (h.step d.nd t j r ⟨q,rfl,rfl⟩)⟩⟩

theorem bagSize (d : Passed D) (h : Half D p x) :
    (bag D p x).Nodup ∧ (bag D p x).length+2 ≤ (D.filter color).length := by
  have v := removeEnds h.a h.b
  have n := (List.nodup_cons.mp (List.nodup_cons.mp (d.nd.perm v)).2).2
  have u : (bag D p x).Nodup := n.filter _
  have a : (bag D p x ++ componentOff D p x).Nodup :=
    List.nodup_append.mpr ⟨u,h.nd d.nd,by rintro y i z j rfl;exact ((inBag d h).mp i).2 j⟩
  have b : bag D p x ++ componentOff D p x ⊆ remainder D p := by
    intro z i
    rcases List.mem_append.mp i with e|e <;> exact (List.mem_filter.mp e).1
  have e := a.length_le_of_subset b
  rw [List.length_append] at e
  have l := v.length_eq
  rw [List.length_cons,List.length_cons,halfSize d.bal] at l
  have g := h.big
  exact ⟨u,by omega⟩

theorem external (d : Passed D) (h : Half D p x) (i : y ∈ bag D p x) : ¬Hub D y := by
  intro t
  obtain ⟨⟨_,b⟩,v⟩ := (inBag d h).mp i
  exact v (((t.core d).2 _ _ h).resolve_left b)

theorem Island.capture (d : Passed D) (g : Guard D p x) (h : Island D E)
    (n : ∀ y, Hub D y → Shore E y → hit p y) : E ⊆ bag D p x := by
  obtain ⟨l,r,m⟩ := g
  obtain ⟨f,u,_,_,v⟩ := holding d (l.core d) (r.core d) m
  intro z i
  have e : ¬hit p z := by
    rintro (b|b)
    · exact h.off z i (b ▸ l)
    exact h.off z i (b ▸ r)
  refine (inBag d m).mpr ⟨⟨h.sub i,e⟩,fun j => ?_⟩
  apply h.off x _ ⟨_,u,v⟩
  apply m.connected d.nd (fun y => y ∈ E) _ z j i x (m.base d.nd)
  intro q _ b k
  by_contra no
  have t := m.member d.nd b
  exact t.2 (n _ (h.edge _ k _ t.1 ⟨q,rfl,rfl⟩ no) ⟨_,k,nearSwap ⟨q,rfl,rfl⟩⟩)

theorem Island.contact (cn : Connected (disk D)) (s : Single D a) (h : Island D E)
    (i : x ∈ E) : ∃ y, Hub D y ∧ Shore E y := by
  by_contra no
  apply h.off a _ ⟨a,s.1,.inl rfl⟩
  apply cn (fun z => z ∈ E) _ x (h.sub i) i a s.1.1.1
  intro q _ b k
  by_contra j
  exact no ⟨_,h.edge _ k _ b ⟨q,rfl,rfl⟩ j,_,k,nearSwap ⟨q,rfl,rfl⟩⟩
#print axioms Island.capture
end Torque.Spine
