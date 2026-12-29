import OffEdge
namespace Torque
variable {D : List Site} {q : Hop} {x : Site}

def NeckFailure (D : List Site) (q : Hop) :=
  src q ∈ D ∧ dst q ∈ D ∧ (∃ x, Entry D q x) ∧
    ∀ x, Entry D q x → (componentOff D q x).length < (D.filter color).length

theorem NeckFailure.split (h : NeckFailure D q) (nd : D.Nodup) :
    ∃ A C R r t p, Narrow D A C R q r t p := by
  obtain ⟨u,v,⟨x,i⟩,sz⟩ := h
  obtain ⟨y,j,all⟩ := i.chooseSecond
  let V := remainder D q
  let X := inPart D q x
  let Y := inPart D q y
  let A := V.filter X
  let W := V.filter (fun z => !X z)
  let C := W.filter Y
  let R := W.filter (fun z => !Y z)
  have m : V.Perm (A ++ W) := (List.filter_append_perm X V).symm
  have a : W.Perm (C ++ R) := (List.filter_append_perm Y W).symm
  have d : D.Perm (src q :: dst q :: (A ++ C ++ R)) := by
    rw [List.append_assoc]
    exact (removeEnds u v).trans (((m.trans (a.append_left A)).cons _).cons _)
  have wsub : W.Sublist V := List.filter_sublist
  have le : C.length ≤ (componentOff D q y).length := (wsub.filter Y).length_le
  have sA : Side (disk D) q A := by
    constructor
    · intro z l;exact ((remainIff nd u v).mp (List.mem_filter.mp l).1).2
    intro p k l z
    have f := (remainIff nd u v).mpr ⟨k,fun j => z _ j (Or.inl rfl)⟩
    have g := (remainIff nd u v).mpr ⟨l,fun j => z _ j (Or.inr rfl)⟩
    simp only [A,V,X,List.mem_filter,f,g,true_and,inPart_iff]
    exact awayStep k l z
  have sC : Side (disk D) q C := by
    constructor
    · intro z l
      exact ((remainIff nd u v).mp (wsub.subset (List.mem_filter.mp l).1)).2
    intro p k l z
    have f := (remainIff nd u v).mpr ⟨k,fun j => z _ j (Or.inl rfl)⟩
    have g := (remainIff nd u v).mpr ⟨l,fun j => z _ j (Or.inr rfl)⟩
    have a1 := awayStep (x:=x) k l z
    have a2 := awayStep (x:=y) k l z
    simp [C,W,V,X,Y,f,g,← Bool.not_eq_true,inPart_iff,a1,a2]
  have ix : x ∈ A := List.mem_filter.mpr ⟨i.present u v nd,inPart_iff.mpr .start⟩
  have seen : Visible (disk D) q A C := by
    apply rimCover sA sC
    intro z b
    rcases all _ b with rfl|rfl
    · exact Or.inl ix
    rcases List.mem_append.mp (m.mem_iff.mp (b.present u v nd)) with e|e
    · exact Or.inl e
    exact Or.inr (List.mem_filter.mpr ⟨e,inPart_iff.mpr .start⟩)
  have left := sz x i
  obtain ⟨r,t,p,b,rfl,_,e⟩ := i
  exact ⟨A,C,R,r,t,p,d,left,lt_of_le_of_lt le (sz y j),sA,sC,seen,b,ix,e⟩

theorem neckObstruction (h : NeckFailure D q) (nd : D.Nodup) (bal : Balanced D)
    (conn : Connected (disk D)) : ¬Complete nd := by
  obtain ⟨_,_,_,_,_,_,n⟩ := h.split nd
  exact n.notComplete nd bal conn
#print axioms neckObstruction
end Torque
