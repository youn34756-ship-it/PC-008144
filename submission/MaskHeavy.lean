import MaskSparseOpen
namespace Torque.Mask
open PairMoves
variable {D : List Site} {a x : Site} {s : Bits} {b : Bool} {p : Hop}

def HeavyWindow (D : List Site) (a : Site) :=
  ∀ p, src p ∈ nine a → dst p ∈ nine a →
    ∃ x ∈ nine a, ¬hit p x ∧ (D.filter color).length ≤ (componentOff D p x).length

theorem splitMark (D : List Site) (s : Bits) :
    D.length = (D.filter s).length + (D.filter (fun x => !s x)).length := by
  induction D with
  | nil => rfl
  | cons x l ih => cases a : s x <;> simp [a] <;> omega

def marks (s : Bits) (b : Bool) : Bits := if b then fun x => !s x else s
theorem marksEq (s : Bits) (b : Bool) (x : Site) : marks s b x = true ↔ s x = !b := by
  cases b <;> simp [marks]

theorem tooMany {L : List Site} (nd : D.Nodup) (bal : Balanced D)
    (u : Reach (disk D) s) (d : sparse a s b)
    (k : L.Nodup) (h : L ⊆ D) (v : (D.filter color).length + 2 ≤ L.length) :
    ∃ x ∈ L, x ∉ nine a ∧ s x = !b := by
  by_contra no
  have sub : L.filter (marks s b) ⊆ (nine a).filter (marks s b) := by
    intro x m
    obtain ⟨l,j⟩ := List.mem_filter.mp m
    exact List.mem_filter.mpr ⟨by by_contra n;exact no ⟨x,l,n,(marksEq _ _ _).mp j⟩,j⟩
  have le := List.Nodup.length_le_of_subset (k.filter _) sub
  have t := halfSize bal
  obtain ⟨_,r⟩ := u
  have j := r.count nd
  have eq : (D.filter (marks s b)).length = (D.filter color).length := by
    have := splitMark D s
    cases b <;> simp only [marks,Bool.false_eq_true,↓reduceIte] <;> omega
  have l : ((nine a).filter (marks s b)).length = 1 := by
    have g := splitMark (nine a) s
    rw [show (nine a).length = 9 from rfl] at g
    unfold sparse num at d
    cases b <;> simp only [marks,Bool.false_eq_true,↓reduceIte] at d ⊢ <;> omega
  obtain ⟨W,m⟩ := pullList k h
  have q := m.length_eq
  rw [List.length_append] at q
  rw [(m.filter _).length_eq,List.filter_append,List.length_append] at eq
  have := List.length_filter_le (marks s b) W
  omega

theorem heavyEntry (nd : D.Nodup) (bal : Balanced D) (w : WindowAt D a)
    (u : Reach (disk D) s) (d : sparse a s b) (g : HeavyWindow D a)
    (i : src p ∈ nine a) (j : dst p ∈ nine a) :
    ∃ e, Available D a s (!b) (src e) ∧ dst e ∈ nine a ∧ ¬hit p (dst e) := by
  obtain ⟨x,m,n,l⟩ := g p i j
  have q := nineSub w i
  have t := nineSub w j
  have perm := removeEnds q t
  let L := src p :: dst p :: componentOff D p x
  have sub : L.Sublist (src p :: dst p :: remainder D p) :=
    (List.filter_sublist (p:=inPart D p x) (l:=remainder D p)).cons_cons _ |>.cons_cons _
  obtain ⟨y,v,r,f⟩ := tooMany nd bal u d ((nd.perm perm).sublist sub)
    (fun _ h => perm.mem_iff.mpr (sub.subset h)) (by simp only [L,List.length_cons];omega)
  have c : y ∈ componentOff D p x := by
    rcases List.mem_cons.mp v with e|e
    · exact False.elim (r (e.symm ▸ i))
    exact (List.mem_cons.mp e).resolve_left (fun e => r (e.symm ▸ j))
  have path := inPart_iff.mp (List.mem_filter.mp c).2
  have z := (remainIff nd q t).mp (List.mem_filter.mp c).1
  by_contra no
  suffices ¬ Available D a s (!b) y by exact this ⟨⟨z.1,r⟩,s,[],.nil _ _,f⟩
  clear v r f c z
  induction path with
  | start => exact fun h => h.1.2 m
  | @extend e _ k' _ h ih =>
    intro v
    have v' : Available D a s (!b) (src (rev e)) := by simpa using v
    by_cases y : src e ∈ nine a
    · exact no ⟨rev e,v',by simpa using y,by rw [revDst];exact fun a => h _ a (.inl rfl)⟩
    exact ih (by simpa using advance v' (by rw [revDst];exact ⟨k',y⟩))

theorem heavyAvoid (nd : D.Nodup) (bal : Balanced D) (w : WindowAt D a)
    (u : Reach (disk D) s) (d : sparse a s b) (g : HeavyWindow D a) :
    AvoidPairs D a s b := by
  intro i j m n p
  obtain ⟨q,v,r⟩ := (side a m n).mp p
  have h : src q ∈ nine a := by rw [v];exact mem a m
  have t : dst q ∈ nine a := by rw [r];exact mem a n
  obtain ⟨f,o,j1,n1⟩ := heavyEntry nd bal w u d g h t
  refine ⟨_,⟨f,o,j1,rfl⟩,?_,?_⟩
  · intro b1
    apply n1
    left;rw [v,← b1,onto j1]
  intro b1
  apply n1
  right;rw [r,← b1,onto j1]
#print axioms heavyAvoid
end Torque.Mask
