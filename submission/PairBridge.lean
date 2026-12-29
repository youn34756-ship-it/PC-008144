import PairReserve
namespace Torque.PairMoves
variable {D : List Site} {a b c : Site} {s : Bits}

theorem Safe.endActive {B : Board} {P : Bits → Prop} {w : Bits}
    (r : Safe B P s w) : P w := by
  induction r with
  | stay v => exact v
  | hop _ _ j => exact j
  | app _ _ _ k => exact k

theorem separated (a1 : WindowAt D a) (f : Overlap D a c) (u : active a b s)
    (n : ¬0 < (region a b).length) :
    ∃ w, Safe (disk D) (active a b) s w ∧ Mixed (disk (nine c)) w := by
  have sep : Sep (nine a) (nine b) := by
    intro x i j
    have k : x ∈ region a b := exactRegion.mpr ⟨nineExact.mp i,nineExact.mp j⟩
    apply n
    exact List.length_pos_iff.mpr (List.ne_nil_of_mem k)
  obtain ⟨q,r,t,p,h⟩ := commonFace f
  have sub : region a c ⊆ nine a := fun _ i => nineExact.mpr (exactRegion.mp i).1
  obtain ⟨R,m⟩ := pullList h.distinct (List.Subset.trans h.inside sub)
  obtain ⟨l,k⟩ := mixedIff.mp u.1
  obtain ⟨w,e,x,y,_,o⟩ := oddFace s (nineND a) m (show 5 ≤ 9 by decide) l (by
    rw [show (nine a).length = 9 from rfl];omega)
  obtain ⟨_,r,_⟩ := diameter (nineND a) (nineConnected a) e o
  have keep (v) (path : Within (nine a) s v) : active a b v := by
    have i : num (nine a) s = num (nine a) v := path.choose_spec.count (nineND a)
    have j := sep.fixed path
    have t := mixedIff.mp u.2
    refine ⟨mixedIff.mpr ?_,mixedIff.mpr ?_⟩
    · unfold occupied;rw [← i];exact ⟨l,k⟩
    unfold occupied;rw [← j];exact t
  have cc (v) (i : v ∈ [src q,dst q,src t,dst t]) : v ∈ nine c :=
    nineExact.mpr (exactRegion.mp (h.inside i)).2
  exact ⟨w,safeInside (fun _ i => nineSub a1 i) keep r,
    ⟨_,cc _ (by simp),x⟩,_,cc _ (by simp),y⟩

theorem thirdWindow (z : Clear D) (bal : Balanced D) (hs : Reach (disk D) s)
    (a1 : WindowAt D a) (b1 : WindowAt D b) (h : a ≠ b)
    (f : Overlap D a c) (u : active a b s) :
    ∃ w, Safe (disk D) (active a b) s w ∧ Mixed (disk (nine c)) w := by
  by_cases pos : 0 < (region a b).length
  · obtain ⟨q,r,t,p,k⟩ := commonFace f
    have mem (x) (i : x ∈ [src q,dst q,src t,dst t]) : x ∈ nine a ∧ x ∈ nine c := by
      obtain ⟨l,j⟩ := exactRegion.mp (k.inside i)
      exact ⟨nineExact.mpr l,nineExact.mpr j⟩
    obtain ⟨x,i⟩ := mem (src q) (by simp)
    obtain ⟨y,j⟩ := mem (dst q) (by simp)
    obtain ⟨v,p,m,l,n⟩ := enough z bal hs a1 u
    obtain ⟨w,bw,eq,o,e,g⟩ := target a b _ _ (ends q) x y l n
    have path := (pairConnected a1 b1 h pos (mixedIff.mp m.1) (mixedIff.mp m.2)
      (mixedIff.mp bw.1) (mixedIff.mp bw.2) eq o).2
    refine ⟨w,p.app ?_,⟨_,i,e⟩,_,j,g⟩
    unfold active
    simp only [mixedIff]
    exact path
  exact separated a1 f u pos
#print axioms thirdWindow
end Torque.PairMoves
