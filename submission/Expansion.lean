import OtherFork
namespace Torque
variable {D : List Site} {o w : Site} {p q : Hop}
def LeafAt (D : List Site) (o w : Site) := ∀ p, Arm (disk D) w p → dst p = o
def SameHue (o : Site) (x : Site) : Bool := decide (color x = color o)
def SideList (D : List Site) (o : Site) := D.filter (SameHue o)
def FarList (D : List Site) (o : Site) := D.filter (fun v => !(SameHue o v))

theorem evenSplit (bal : Balanced D) (o : Site) :
    (SideList D o).length = (FarList D o).length := by
  unfold Balanced at bal
  unfold SideList FarList SameHue
  cases i : color o
  · simpa [SideList,FarList,SameHue,i] using bal.symm
  simpa [SideList,FarList,SameHue,i] using bal

def Spent (D : List Site) (U : Bits) (x : Site) :=
  ∀ p, Arm (disk D) x p → U (dst p) = true
open scoped Classical in
noncomputable def spent (D : List Site) (U : Bits) : Bits := fun x => decide (Spent D U x)

theorem spent_yes {U : Bits} : spent D U w = true ↔ Spent D U w := by simp [spent]

def Contacts (D : List Site) (U : Bits) (x : Site) :=
  ∃ p, Arm (disk D) x p ∧ U (dst p) = true

theorem rimBlack (conn : Connected (disk D)) {U : Bits} (oo : o ∈ D)
    (start : U o = true) (bad : w ∈ SideList D o) (out : U w = false) :
    ∃ x ∈ FarList D o, Contacts D U x ∧ ¬Spent D U x := by
  by_contra h
  let P := fun x => if color x = color o then U x = true else Contacts D U x
  have k : ∀ p, src p ∈ D → dst p ∈ D → P (src p) → P (dst p) := by
    intro p i j g
    by_cases l : color (src p) = color o
    · have b : U (src p) = true := by simpa [P,l] using g
      have ne : color (dst p) ≠ color o := by rw [colors,l];simp
      rw [show P (dst p) = Contacts D U (dst p) by simp [P,ne]]
      exact ⟨rev p,⟨rfl,j,by rw [revDst];exact i⟩,by rw [revDst];exact b⟩
    have r : Contacts D U (src p) := by simpa [P,l] using g
    have d : color (dst p) = color o := by
      rw [colors]
      cases x : color (src p) <;> cases y : color o <;> simp [x,y] at l ⊢
    have v : src p ∈ FarList D o := by simp [FarList,i,SameHue,l]
    have b : Spent D U (src p) := by by_contra n;exact h ⟨_,v,r,n⟩
    simpa [P,d] using b p ⟨rfl,i,j⟩
  obtain ⟨i,j⟩ := List.mem_filter.mp bad
  have r := conn P k o oo (by simp [P,start]) w i
  simp [P,of_decide_eq_true (show decide (color w = color o) = true from j),out] at r

theorem addingOne (U : Bits) (x : Site) (L : List Site) (nd : L.Nodup) :
    (L.filter (fun v => U v || decide (v=x))).length ≤ (L.filter U).length+1 := by
  by_cases h : x ∈ L
  · have e := List.perm_cons_erase h
    have k := (List.nodup_cons.mp (nd.perm e)).1
    have same : (L.erase x).filter (fun v => U v || decide (v=x)) = (L.erase x).filter U := by
      apply List.filter_congr
      intro v j
      have n : v ≠ x := fun a => k (a ▸ j)
      simp [n]
    rw [(e.filter _).length_eq,(e.filter U).length_eq,List.filter_cons,List.filter_cons,same]
    split_ifs <;> simp;omega
  have same : L.filter (fun v => U v || decide (v=x)) = L.filter U := by
    apply List.filter_congr
    intro v j
    have n : v ≠ x := fun a => h (a ▸ j)
    simp [n]
  rw [same];omega
#print axioms rimBlack
end Torque
