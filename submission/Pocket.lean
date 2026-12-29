import PruneCorner
namespace Torque.Prune
variable {D S : List Site} {x y z c : Site} {e : Hop} {P : Site → Prop}

/-- All exits from S in D go to one of two adjacent sites. Either
or both of these sites may lie outside D. -/
structure Pocket (D S : List Site) (e : Hop) : Prop where
  existsSite : ∃ x, x ∈ S
  inside : S ⊆ D
  avoids : ∀ v ∈ S, ¬hit e v
  bound : ∀ u ∈ S, ∀ v ∈ D, adjacentTo u v → v ∈ S ∨ hit e v

def Minimal (D S : List Site) :=
  ∀ {L p}, Pocket D L p → S.length ≤ L.length

theorem minimize {S : List Site} {e : Hop} (a : Pocket D S e) :
    ∃ L p, Pocket D L p ∧ Minimal D L := by
  by_cases h : Minimal D S
  · exact ⟨_,_,a,h⟩
  unfold Minimal at h
  push Not at h
  obtain ⟨L,p,k,l⟩ := h
  exact minimize k
termination_by S.length

def Avoids (D : List Site) (x c : Site) (e : Hop) (P : Site → Prop) :=
  ∀ v, cut (cut (disk D) x) c v → hit e v → ¬P v

theorem chooseSide (k : ConstantEdges (cut (cut (disk D) x) c) P) (e : Hop) :
    Avoids D x c e P ∨ Avoids D x c e (fun v => ¬P v) := by
  by_cases t : Avoids D x c e P
  · exact .inl t
  unfold Avoids at t
  push Not at t
  obtain ⟨w,m,n,s⟩ := t
  right
  intro v i j
  apply not_not.mpr
  rcases n with rfl|rfl <;> rcases j with rfl|rfl
  · exact s
  · exact (k m i ⟨e,rfl,rfl⟩).mp s
  · exact (k i m ⟨e,rfl,rfl⟩).mpr s
  exact s

open scoped Classical in
theorem forceTip (o : Pocket D S e) (m : Minimal D S) (u : x ∈ S)
    (a : Corner (disk D) x y z c)
    (k : ConstantEdges (cut (cut (disk D) x) c) P)
    (i : P y) (j : ¬P z) (g : Avoids D x c e P) :
    Tip (disk D) x y c := by
  let B := cut (cut (disk D) x) c
  have stay {v w} (l : v ∈ S) (n : B w) (h : P w) (b : adjacentTo v w) : w ∈ S :=
    (o.bound _ l _ n.1.1 b).resolve_right (fun t => g _ n t h)
  have r : B y := ⟨⟨a.j,(nearNe a.xy).symm⟩,nearNe a.yc⟩
  have v := stay u r i a.xy
  intro w d h
  by_contra n
  have f : B w := ⟨⟨d,fun l => n (Or.inl l)⟩,fun l => n (Or.inr l)⟩
  have b := (k r f h).mp i
  let L := S.filter fun t => decide (B t ∧ P t ∧ t ≠ y)
  have iff (t) : t ∈ L ↔ t ∈ S ∧ B t ∧ P t ∧ t ≠ y := by simp [L]
  obtain ⟨p,py,pc⟩ := a.yc
  have s : Pocket D L p := by
    refine ⟨⟨w,(iff _).mpr ⟨stay v f b h,f,b,(nearNe h).symm⟩⟩,
      fun _ l => o.inside ((iff _).mp l).1,?_,?_⟩
    · intro t l
      obtain ⟨_,t1,_,t2⟩ := (iff _).mp l
      simp [hit,py,pc,t1.2.symm,t2.symm]
    intro t l q lq tq
    obtain ⟨t0,t1,t2,t3⟩ := (iff _).mp l
    by_cases e1 : q=y
    · exact .inr (.inl (py.trans e1.symm))
    by_cases e2 : q=c
    · exact .inr (.inr (pc.trans e2.symm))
    have off : q ≠ x := by
      intro he
      subst q
      have eq := (a.pair _ t1.1.1 (nearSwap tq)).resolve_left t3
      exact j (eq ▸ t2)
    have qb : B q := ⟨⟨lq,off⟩,e2⟩
    have qp := (k t1 qb tq).mp t2
    exact .inl ((iff _).mpr ⟨stay t0 qb qp tq,qb,qp,e1⟩)
  have eq : L = S := List.filter_sublist.eq_of_length_le (m s)
  exact ((iff y).mp (eq.symm ▸ v)).2.2.2 rfl

theorem pruneChoice (o : Pocket D S e) (m : Minimal D S) (u : x ∈ S)
    (a : Corner (disk D) x y z c) (h : Firm (disk D)) :
    Firm (cut (disk D) x) ∨ Tip (disk D) x y c ∨ Tip (disk D) x z c := by
  by_cases b : Connected (cut (cut (disk D) x) c)
  · exact .inl (a.first h b)
  obtain ⟨P,k,i,j⟩ := splitCorner a h b
  rcases chooseSide k e with g|g
  · exact .inr (.inl (forceTip o m u a k i j g))
  exact .inr (.inr (forceTip o m u a.swap (P:=fun v => ¬P v)
    (fun _ _ l r d => not_congr (k l r d)) j (not_not.mpr i) g))
#print axioms pruneChoice
end Torque.Prune
