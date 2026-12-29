import Incidence
namespace Torque
variable {D : List Site} {q p : Hop} {x y z : Site}

/-- Walks after removing both endpoints. Only nonremoved points
are used as sources in the component count. -/
inductive Away (D : List Site) (q : Hop) (x : Site) : Site → Prop where
  | start : Away D q x x
  | extend {p : Hop} : Away D q x (src p) → src p ∈ D → dst p ∈ D → apart q p →
      Away D q x (dst p)

theorem awayStep (h : src p ∈ D) (j : dst p ∈ D) (v : apart q p) :
    Away D q x (src p) ↔ Away D q x (dst p) := by
  refine ⟨fun a => .extend a h j v,?_⟩
  intro a
  have k : apart q (rev p) := fun y l r => v y l ((hitRev _ _).mp r)
  have e := Away.extend (p:=rev p) a j (by rw [revDst];exact h) k
  rwa [revDst] at e

def remainder (D : List Site) (q : Hop) := (D.erase (src q)).erase (dst q)

theorem removeEnds (a : src q ∈ D) (b : dst q ∈ D) :
    D.Perm (src q :: dst q :: remainder D q) := by
  have u := List.perm_cons_erase a
  have r : dst q ∈ D.erase (src q) :=
    (List.mem_cons.mp (u.mem_iff.mp b)).resolve_left (ends q).symm
  exact u.trans ((List.perm_cons_erase r).cons _)

theorem remainIff (nd : D.Nodup) (a : src q ∈ D) (b : dst q ∈ D) :
    x ∈ remainder D q ↔ x ∈ D ∧ ¬hit q x := by
  have e := removeEnds a b
  have h := List.nodup_cons.mp (nd.perm e)
  constructor
  · intro i
    refine ⟨e.mem_iff.mpr (by simp [i]),?_⟩
    rintro (t|t) <;> subst x
    · exact h.1 (List.mem_cons_of_mem _ i)
    exact (List.nodup_cons.mp h.2).1 i
  rintro ⟨u,v⟩
  have := e.mem_iff.mp u
  simp only [List.mem_cons] at this
  unfold hit at v
  grind

open scoped Classical in
noncomputable def inPart (D : List Site) (q : Hop) (x : Site) : Bits :=
  fun z => decide (Away D q x z)

noncomputable def componentOff (D : List Site) (q : Hop) (x : Site) :=
  (remainder D q).filter (inPart D q x)

theorem inPart_iff : inPart D q x z = true ↔ Away D q x z := by
  simp [inPart]

theorem Entry.present (a : src q ∈ D) (b : dst q ∈ D) (nd : D.Nodup)
    (h : Entry D q x) : x ∈ remainder D q := by
  obtain ⟨r,t,p,m,rfl,i,_⟩ := h
  exact (remainIff nd a b).mpr ⟨i,fun j => m.opposite _ j (Or.inl rfl)⟩

theorem Entry.chooseSecond (h : Entry D q x) :
    ∃ y, Entry D q y ∧ ∀ z, Entry D q z → z = x ∨ z = y := by
  by_cases m : ∃ y, Entry D q y ∧ x ≠ y
  · obtain ⟨y,j,i⟩ := m
    exact ⟨y,j,fun _ k => h.two j k i⟩
  exact ⟨x,h,fun z k => Or.inl (by by_contra e;exact m ⟨z,k,Ne.symm e⟩)⟩

theorem rimCover {A C : List Site} (ha : Side (disk D) q A) (hc : Side (disk D) q C)
    (u : ∀ z, Entry D q z → z ∈ A ∨ z ∈ C) : Visible (disk D) q A C := by
  intro p r i j x y d k m
  have a : apart q r := fun z h => d z ((m.hitEq _).mpr h)
  rcases asBox k d m with e|e
  · have w := u (dst r) ⟨_,_,_,e,rfl,y,by rw [revDst];exact x⟩
    exact w.imp (ha.closed r x y a).mpr (hc.closed r x y a).mpr
  exact u _ ⟨_,_,_,e,rfl,x,y⟩

#print axioms rimCover
end Torque
