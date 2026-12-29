import InsideLaw
namespace Torque.PairMoves
variable {D : List Site} {a x : Site} {e : Hop} {s : Bits} {i : Bool}

def beyond (D : List Site) (a : Site) : Board := fun v => v ∈ D ∧ v ∉ nine a

theorem exterior (z : Clear D) (bal : Balanced D) (u : Reach (disk D) s)
    (a1 : WindowAt D a) (low : (i=true → num (nine a) s ≤ 2) ∧
      (i=false → 7 ≤ num (nine a) s)) :
    ∃ v, beyond D a v ∧ s v = i := by
  obtain ⟨R,m⟩ := pullList (nineND _) (nineSub a1)
  obtain ⟨_,r⟩ := u
  have h := halfSize bal
  have d := z.dozen bal
  have l := m.length_eq
  rw [List.length_append,show (nine a).length = 9 from rfl] at l
  rw [r.count z.nd,(m.filter s).length_eq,List.filter_append,List.length_append] at h
  have ex : ∃ x ∈ R, s x = i := by
    by_contra no
    unfold num at low
    cases i
    · have eq : R.filter s = R := List.filter_eq_self.mpr (fun y j => by
        cases e : s y
        · exact False.elim (no ⟨y,j,e⟩)
        rfl)
      rw [eq] at h
      have := low.2 rfl
      omega
    have eq : R.filter s = [] := List.eq_nil_iff_forall_not_mem.mpr (fun x j =>
      no ⟨x,List.mem_filter.mp j⟩)
    rw [eq,List.length_nil] at h
    have := low.1 rfl
    omega
  obtain ⟨v,j,k⟩ := ex
  exact ⟨v,⟨m.mem_iff.mpr (List.mem_append_right _ j),
    fun b => (List.nodup_append.mp (z.nd.perm m)).2.2 v b v j rfl⟩,k⟩

def Available (D : List Site) (a : Site) (s : Bits) (i : Bool) (v : Site) :=
  beyond D a v ∧ ∃ t l, Route (beyond D a) s t l ∧ t v = i

theorem advance {p : Hop} (m : Available D a s i (src p)) (j : beyond D a (dst p)) :
    Available D a s i (dst p) := by
  obtain ⟨b,t,l,r,k⟩ := m
  refine ⟨j,?_⟩
  by_cases h : t (dst p) = i
  · exact ⟨t,l,r,h⟩
  cases i
  · have v : live (beyond D a) t (rev p) := by
      rw [live,revSrc,revDst]
      exact ⟨j,b,by simpa using h,k⟩
    exact ⟨_,_,r.app (Route.single v),by simp [step,hit,show t (dst p) = true by simpa using h]⟩
  have v : live (beyond D a) t p := ⟨b,j,k,by simpa using h⟩
  exact ⟨_,_,r.app (Route.single v),by simp [step,hit,show t (dst p) = false by simpa using h]⟩

theorem supplyAway (z : Clear D) (a1 : WindowAt D a)
    (k : src e ∈ nine a) (l : dst e ∈ nine a)
    (v : beyond D a x) (b : s x = i) :
    ∃ p, Available D a s i (src p) ∧ dst p ∈ nine a ∧ ¬hit e (dst p) := by
  by_contra no
  have m := nineSub a1 k
  have n := nineSub a1 l
  have start : x ∈ remainder D e := by
    refine (remainIff z.nd m n).mpr ⟨v.1,?_⟩
    rintro (h|h)
    · exact v.2 (h ▸ k)
    exact v.2 (h ▸ l)
  obtain ⟨y,j,t,u,_⟩ := spare a (src e) (dst e) (dst e)
  have dest := (remainIff z.nd m n).mpr (show y ∈ D ∧ ¬hit e y from
    ⟨nineSub a1 j,fun q => q.elim t.symm u.symm⟩)
  have path := z.nn.closed z.nd m n (Available D a s i) (by
    intro p _ d edge r
    by_cases h : dst p ∈ nine a
    · exact False.elim (no ⟨p,r,h,fun a => edge _ a (.inr rfl)⟩)
    exact advance r ⟨d,h⟩) start ⟨v,s,[],.nil _ _,b⟩ y dest
  exact path.1.2 j

#print axioms supplyAway
end Torque.PairMoves
