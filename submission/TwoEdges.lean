import FaceFill
namespace Torque
variable {D A C : List Site} {e f p r t : Hop} {s : Bits} {i : Bool}

theorem twin_single {l : List Hop} (z : ∀ j, ¬Uniform C j s)
    (a : ∀ h ∈ l, ∀ x ∈ C, ¬hit h x) :
    path (twin D A C e f i) s l = path (toll e (Loaded D A i)) s l := by
  induction l generalizing s with
  | nil => rfl
  | cons p l ih =>
    have k := a p (by simp)
    have d : ¬ Loaded D C (!i) s := fun h => z _ h.2
    have j : ∀ b, ¬ Uniform C b (step s p) :=
      fun b h => z b ((Uniform.unchanged k).mp h)
    rw [path,path,ih j (fun h m => a h (List.mem_cons_of_mem _ m)),twin]
    simp [toll,d]

theorem OuterSplit.outside (sp : OuterSplit D A C e t) (nd : D.Nodup)
    (b : Box e r t p) (i : Bool) :
    ∀ h ∈ around i e r t p, ∀ x ∈ C, ¬hit h x := by
  have h := nd.perm sp
  simp only [List.nodup_cons] at h
  intro j m x w
  have k : x ∈ A ++ C := List.mem_append_right A w
  have n : src e ≠ x := by intro u;subst x;exact h.1 (by simp [k])
  have o : dst e ≠ x := by intro u;subst x;exact h.2.1 (by simp [k])
  have a : src t ≠ x := by intro u;subst x;exact h.2.2.1 (by simp [k])
  have d : dst t ≠ x := by intro u;subst x;exact h.2.2.2.1 k
  cases i <;> simp [around] at m <;>
    rcases m with rfl|rfl|rfl|rfl <;>
    simp [hit,b.start,b.left,← b.right,b.finish,n,o,a,d]

theorem twinEval (nd : D.Nodup) (sp : OuterSplit D A C e t) (b : Box e r t p)
    (j : Side (disk D) e A) (h : Prepared D A C e t i s) (m : Bool) :
    path (twin D A C e f m) s (around (!i) e r t p) = -toll e (Loaded D A m) s e := by
  rw [twin_single h.2.2.2.2.2 (sp.outside nd b _),turnPrice (j.loaded nd m) h.2.1 b]

theorem Prepared.loaded (nd : D.Nodup) (h : Prepared D A C e t i s) : Loaded D A i s := by
  obtain ⟨a,_,k,_⟩ := h
  obtain ⟨_,r⟩ := a
  exact ⟨(r.count nd).symm,k⟩

theorem twinObstruction (nd : D.Nodup) (bal : Balanced D) (conn : Connected (disk D))
    (b : Box e r t p) (sp : OuterSplit D A C e t) (l : Side (disk D) e A)
    (k : Side (disk D) f C) (m : Paired D A C e f)
    (x : A.length + 2 = (D.filter color).length)
    (y : C.length + 2 = (D.filter color).length) (sz : 2 ≤ C.length) : ¬Complete nd := by
  have a : src t ∈ D := List.Perm.mem_iff sp |>.mpr (by simp)
  have d : dst t ∈ D := List.Perm.mem_iff sp |>.mpr (by simp)
  obtain ⟨s,h⟩ := prepareOuter nd bal conn sp x y sz true
  obtain ⟨u,g⟩ := prepareOuter nd bal conn sp x y sz false
  have no : ¬Loaded D A true u := by
    have z : 0 < A.length := by omega
    obtain ⟨v,w⟩ := List.exists_mem_of_length_pos z
    intro n
    have e1 := g.2.2.1 _ w
    rw [n.2 _ w] at e1;contradiction
  apply obstruction nd (twinLaws nd l k m x y true) (twinLaws nd l k m x y false)
    h.1 g.1 (b.turn h.2.1 a d (!true) h.2.2.2.1 h.2.2.2.2.1)
      (b.turn g.2.1 a d (!false) g.2.2.2.1 g.2.2.2.2.1)
  · rw [twinEval nd sp b l h]
    simp [toll,direction,ends,h.loaded nd]
  · rw [twinEval nd sp b l g]
    simp [toll,no]
  · rw [twinEval nd sp b l g]
    simp [toll,direction,ends,g.loaded nd]

#print axioms twinObstruction
end Torque
