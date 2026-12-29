import RimShift
namespace Torque.Patch
open PairMoves Mask
variable {D L : List Site} {s : Bits} {x y : Site} {E : Frame (disk D) 6}

theorem routePair (z : Zone (disk D) L) (h : Mixed (disk L) s)
    (m : x ∈ L) (n : y ∈ L) (d : x≠y) :
    ∃ t l, Route (disk L) s t l ∧ t x = true ∧ t y = false := by
  obtain ⟨⟨a,i,r⟩,b,j,k⟩ := h
  have lo : 0 < num L s := List.length_pos_of_mem (List.mem_filter.mpr ⟨i,r⟩)
  have hi : num L s < L.length := by
    by_contra no
    have t := List.filter_eq_self.mp ((List.filter_sublist (l:=L) (p:=s)).eq_of_length_le
      (Nat.le_of_not_lt no)) b j
    rw [k] at t;contradiction
  obtain ⟨R,p⟩ := pullList (D:=L) (L:=[x,y]) (by simp [d]) (by simp [List.cons_subset,m,n])
  let v := num L s - 1
  have f : L.Perm ((x :: R.take v) ++ (y :: R.drop v)) := by
    apply p.trans
    apply List.Perm.cons
    have e : (R.take v ++ y :: R.drop v).Perm (y :: (R.take v ++ R.drop v)) := List.perm_middle
    simpa using e.symm
  obtain ⟨t,u,w,c,o⟩ := plant s z.nd f
  have g : num L s = num L t := by
    have l := p.length_eq
    simp at l
    rw [u,List.length_cons,List.length_take]
    unfold v;omega
  obtain ⟨l,a,_⟩ := diameter z.nd z.conn g o
  exact ⟨t,l,a,w _ (by simp),c _ (by simp)⟩

theorem outsideMixed (nd : D.Nodup) (bal : Balanced D) (u : Reach (disk D) s)
    (z : Zone (disk D) L) (g : (D.filter color).length ≤ L.length)
    (i : x ∈ D) (j : y ∈ D) (m : x ∉ L) (n : y ∉ L) (d : s x ≠ s y) :
    Mixed (disk L) s := by
  have give (v : Site) (k : v ∈ D) (o : v ∉ L) : ∃ w ∈ L, s w ≠ s v := by
    have sub : v::L ⊆ D := List.cons_subset.mpr ⟨k,fun _ t => z.sub _ t⟩
    obtain ⟨w,l,h⟩ := Outer.notAllSame nd bal u (List.nodup_cons.mpr ⟨o,z.nd⟩)
      sub (by rw [List.length_cons];omega) v
    exact ⟨w,(List.mem_cons.mp l).resolve_left (fun p => h (by rw [p])),h⟩
  obtain ⟨a,t,p⟩ := give x i m
  obtain ⟨b,l,q⟩ := give y j n
  refine diffMixed t l ?_
  revert p q d
  cases s a <;> cases s b <;> cases s x <;> cases s y <;> decide

structure Reserve (D : List Site) (E : Frame (disk D) 6) (L : List Site) : Prop where
  zone : Zone (disk D) L
  size : (D.filter color).length ≤ L.length
  a : E.pt 1 ∉ L
  b : E.pt 4 ∉ L
  c : E.pt 3 ∉ L
  d : E.pt 0 ∉ L
  l : E.pt 5 ∈ L
  r : E.pt 2 ∈ L

theorem Reserve.place (z : Reserve D E L) (nd : D.Nodup) (bal : Balanced D)
    (u : Reach (disk D) s) (m : special s (E.pt 1) (E.pt 4) (E.pt 3) (E.pt 0)) :
    ∃ t l, Route (disk L) s t l ∧ special t (E.pt 1) (E.pt 4) (E.pt 3) (E.pt 0) ∧
      t (E.pt 5) = t (E.pt 1) ∧ t (E.pt 2) = t (E.pt 4) := by
  have g := outsideMixed nd bal u z.zone z.size (E.sub 1) (E.sub 4) z.a z.b m.1
  have d : E.pt 5 ≠ E.pt 2 := E.inj.ne (by decide)
  have setup : ∃ t l, Route (disk L) s t l ∧ t (E.pt 5) = s (E.pt 1) ∧ t (E.pt 2) = s (E.pt 4) := by
    have k := m.1
    cases f : s (E.pt 1)
    · rw [f] at k
      obtain ⟨t,l,h,a,b⟩ := routePair z.zone g z.r z.l d.symm
      exact ⟨_,_,h,b,a.trans (show true = s (E.pt 4) by simpa using k)⟩
    rw [f] at k
    obtain ⟨t,l,h,a,b⟩ := routePair z.zone g z.l z.r d
    exact ⟨_,_,h,a,b.trans (show false = s (E.pt 4) by simpa using k)⟩
  obtain ⟨t,l,r,a,b⟩ := setup
  refine ⟨t,l,r,?_⟩
  unfold special
  rw [← r.outside _ z.a,← r.outside _ z.b,← r.outside _ z.c,← r.outside _ z.d]
  exact ⟨m,a,b⟩
#print axioms Reserve.place
end Torque.Patch
