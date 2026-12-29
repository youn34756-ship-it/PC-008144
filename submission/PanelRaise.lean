import PanelBorrow
namespace Torque.PairMoves
variable {D : List Site} {a : Site} {e : Hop} {s : Bits}

/-- A commuting diagram in the actual motion group. Both vertical paths
avoid the prescribed edge and end with two to seven tokens in the window. -/
theorem raiseEdge (z : Clear D) (bal : Balanced D) (a1 : WindowAt D a)
    (hs : Reach (disk D) s) (h : live (disk (nine a)) s e) :
    ∃ w l, Route (disk (remainder D e)) s w l ∧
      Route (disk (remainder D e)) (step s e) (step w e) l ∧
      Reach (disk D) w ∧ live (disk (nine a)) w e ∧
      occupied 2 7 a w ∧ occupied 2 7 a (step w e) ∧
      path (detector (disk D)) s l + detector (disk D) w e =
      detector (disk D) s e + path (detector (disk D)) (step s e) l := by
  have ex : ∃ w l, Route (disk (remainder D e)) s w l ∧ occupied 2 7 a w := by
    by_cases t : num (nine a) s = 1 ∨ num (nine a) s = 8
    · obtain ⟨w,l,r,b⟩ := borrow z bal a1 hs h t
      exact ⟨w,l,r,by unfold occupied;omega⟩
    have i := mixedIff.mp (mixedEdge (P:=disk (nine a)) h h.1 h.2.1).1
    exact ⟨s,[],.nil _ _,by unfold occupied at *;omega⟩
  obtain ⟨w,l,r,b⟩ := ex
  have j := nineSub a1 h.1
  have k := nineSub a1 h.2.1
  have sub : ∀ x, disk (remainder D e) x → disk D x :=
    fun _ i => ((remainIff z.nd j k).mp i).1
  have no : ∀ x, disk (remainder D e) x → ¬hit e x :=
    fun _ i => ((remainIff z.nd j k).mp i).2
  have f : live (disk (nine a)) w e := by
    have x := r.outside (src e) (fun i => no _ i (.inl rfl))
    have y := r.outside (dst e) (fun i => no _ i (.inr rfl))
    exact ⟨h.1,h.2.1,x.symm.trans h.2.2.1,y.symm.trans h.2.2.2⟩
  obtain ⟨g,eq⟩ := shift r no sub (show live (disk D) s e from ⟨j,k,h.2.2⟩)
  have c : num (nine a) w = num (nine a) (step w e) := (Route.single f).count (nineND a)
  exact ⟨w,l,r,g,(subroute r sub).reach.mp hs,f,b,by unfold occupied;rw [← c];exact b,eq⟩
#print axioms raiseEdge
end Torque.PairMoves
