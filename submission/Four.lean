import Peel
namespace Torque
variable {D : List Site} {q r t p : Hop}

theorem lineConnected (u : Hop) : Connected (disk [dst u,src u]) := by
  intro U k o h a x j
  simp [disk] at h j
  rcases h with rfl|rfl <;> rcases j with rfl|rfl
  · exact a
  · have m := k (rev u) (by simp [disk]) (by simp [disk]) a
    rwa [revDst] at m
  · exact k u (by simp [disk]) (by simp [disk]) a
  exact a

theorem lineOrder (u : Hop) : Assembly [dst u,src u] := by
  apply Assembly.join (p:=u) (.point _) (by simp) (by simp [(ends u).symm])
  · intro U k x h; simp [disk] at h
  intro q m n
  simp at m
  exact .inl (byEnds m n)

theorem cannotStep {x y : Site} (e : color x = color y) (a : src q = x) (b : dst q = y) :
    False := by
  have v := colors q
  rw [a,b,e] at v
  cases k : color y <;> simp [k] at v

theorem squareOrder (b : Box q r t p) :
    Assembly [src q,dst q,src t,dst t] := by
  have ac : src q ≠ src t := fun e => b.opposite _ (.inl rfl) (.inl e.symm)
  have ad : src q ≠ dst t := fun e => b.opposite _ (.inl rfl) (.inr e.symm)
  have bc : dst q ≠ src t := fun e => b.opposite _ (.inr rfl) (.inl e.symm)
  have bd : dst q ≠ dst t := fun e => b.opposite _ (.inr rfl) (.inr e.symm)
  have k := lineOrder r
  rw [b.left,b.start] at k
  have a : Assembly [dst t,src t,src q] := by
    apply Assembly.join (p:=t) k (by simp [ac.symm]) (by simp [(ends t).symm,ad.symm])
    · intro U h o i g x j
      simp [disk] at i j
      rwa [j,← i]
    intro v m n
    simp at m
    rcases m with m|m
    · exact .inl (byEnds m n)
    exact False.elim (cannotStep (q:=v) (by rw [b.equalColor,b.right]) m n)
  have d : Assembly [dst p,src p,src t,src q] := by
    apply Assembly.join (p:=p)
    · rwa [← b.right]
    · simp [← b.right,(ends t).symm,ad.symm,ac.symm]
    · simp [← b.right,b.finish,bd,bc,(ends q).symm]
    · have h := lineConnected r
      rwa [b.left,b.start] at h
    intro v m n
    simp at m
    rcases m with m|m|m
    · exact .inl (byEnds m n)
    · exact False.elim (cannotStep (q:=v)
        (by rw [← b.left,colors,b.start,b.finish,colors]) m n)
    have e := byEnds (p:=v) (q:=q) m (n.trans b.finish)
    subst v
    exact .inr ⟨r,t,b,by simp⟩
  rw [b.finish,← b.right] at d
  apply Assembly.reorder _ d
  exact (List.perm_ext_iff_of_nodup
    (by simp [bd,bc,(ends q).symm,(ends t).symm,ad.symm,ac.symm])
    (by simp [ends,ac,ad,bc,bd])).mpr (by simp;grind)

theorem squareFails (nd : D.Nodup) (bal : Balanced D) (conn : Connected (disk D))
    (thin : ¬ NontrivialBase (disk D)) (b : Box q r t p)
    (i : src q ∈ D) (j : dst q ∈ D) (u : src t ∈ D) (v : dst t ∈ D) :
    ¬ Complete nd :=
  thinObstruction (.reorder (fourOnly nd conn thin b i j u v).symm (squareOrder b)) nd bal conn thin
#print axioms squareFails
end Torque
