import CornerExist
namespace Torque.Prune
variable {D : List Site} {x y z c : Site} {p : Hop}

theorem restore (nd : D.Nodup) (i : x ∈ D) (j : y ∈ D)
    (b : Assembly (D.erase x)) (k : Connected (cut (cut (disk D) x) y))
    (u : src p = y) (v : dst p = x) (l : Closes (D.erase x) p) :
    Assembly D := by
  have e := List.perm_cons_erase i
  have m := List.nodup_cons.mp (nd.perm e)
  have n : y ≠ x := by rw [← u,← v];exact ends _
  have f := List.perm_cons_erase ((eraseIff nd).mpr (show y ∈ D ∧ y ≠ x from ⟨j,n⟩))
  rw [cut_disk nd,cut_disk m.2] at k
  rw [← u] at f k
  have g : Closes (src p :: ((D.erase x).erase (src p))) p := by
    intro q a d
    rcases l q (f.mem_iff.mpr a) d with h|⟨r,t,h,o⟩
    · exact .inl h
    exact .inr ⟨r,t,h,f.mem_iff.mp o⟩
  have a := Assembly.join (p:=p) (.reorder f b) (m.2.perm f)
    (fun w => m.1 (v ▸ f.mem_iff.mpr w)) k g
  rw [v] at a
  exact .reorder ((e.trans (f.cons x)).symm) a

theorem closeCorner (nd : D.Nodup) (a : Corner (disk D) x y z c)
    (i : src p = y) (j : dst p = x) : Closes (D.erase x) p := by
  intro q u v
  rw [j] at v
  have l : adjacentTo x (src q) := nearSwap ⟨q,rfl,v⟩
  rcases a.pair _ (List.mem_of_mem_erase u) l with d|d
  · exact .inl (byEnds (d.trans i.symm) (v.trans j.symm))
  obtain ⟨r,r1,r2⟩ := a.zc
  obtain ⟨t,t1,t2⟩ := nearSwap a.yc
  have xy := nearNe a.xy
  have xz := nearNe a.xz
  have yc := nearNe a.yc
  have zc := nearNe a.zc
  have yz := a.yz
  have xc := a.xc
  refine .inr ⟨r,t,⟨r1.trans d.symm,r2.trans t1.symm,t2.trans i.symm,j.trans v.symm,?_,?_⟩,
    (eraseIff nd).mpr (by rw [t1];exact ⟨a.l,xc.symm⟩)⟩
  · simp only [apart,hit,d,v,t1,t2];grind
  simp only [apart,hit,r1,r2,i,j];grind

theorem restoreCorner (nd : D.Nodup) (h : Firm (disk D))
    (a : Corner (disk D) x y z c) (b : Assembly (D.erase x)) : Assembly D := by
  obtain ⟨p,i,j⟩ := nearSwap a.xy
  exact restore nd a.i a.j b (a.skip h (nearNe a.yc)) i j (closeCorner nd a i j)

theorem restoreDouble (nd : D.Nodup) (h : Firm (disk D))
    (a : Corner (disk D) x y z c) (t : Tip (disk D) x y c)
    (b : Assembly ((D.erase x).erase y)) : Assembly D := by
  obtain ⟨p,i,j⟩ := nearSwap a.yc
  have n := (List.nodup_cons.mp (nd.perm (List.perm_cons_erase (show x ∈ D from a.i)))).2
  have k := (a.double h t).single c
  rw [cut_disk nd] at k
  apply restoreCorner nd h a
  apply restore n ((eraseIff nd).mpr ⟨a.j,(nearNe a.xy).symm⟩)
    ((eraseIff nd).mpr ⟨a.l,a.xc.symm⟩) b k i j
  intro q m v
  have l := (eraseIff nd).mp (List.mem_of_mem_erase m)
  have eq := (t _ l.1 (nearSwap ⟨q,rfl,v.trans j⟩)).resolve_left l.2
  exact Or.inl (byEnds (eq.trans i.symm) v)
#print axioms restoreDouble
end Torque.Prune
