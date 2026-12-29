import Twin
namespace Torque
variable {D A C : List Site} {e f p r t : Hop} {s : Bits}

def OuterSplit (D A C : List Site) (e t : Hop) :=
  D.Perm (src e :: dst e :: src t :: dst t :: (A ++ C))

def Prepared (D A C : List Site) (e t : Hop) (i : Bool) (s : Bits) :=
  Reach (disk D) s ∧ live (disk D) s e ∧ Uniform A i s ∧
    s (src t) = !i ∧ s (dst t) = !i ∧ ∀ j, ¬ Uniform C j s

theorem prepareOuter (nd : D.Nodup) (bal : Balanced D) (conn : Connected (disk D))
    (sp : OuterSplit D A C e t)
    (x : A.length + 2 = (D.filter color).length)
    (y : C.length + 2 = (D.filter color).length) (sz : 2 ≤ C.length) :
    ∀ i, ∃ s, Prepared D A C e t i s := by
  intro i
  cases C with
  | nil => simp at sz
  | cons a C =>
    cases C with
    | nil => simp at sz
    | cons b W =>
      let L := a::A
      let R := src t :: dst t :: b :: W
      have m : D.Perm (src e :: dst e :: (L ++ R ++ [])) := by
        rw [List.append_nil]
        apply List.Perm.trans sp
        apply List.Perm.cons
        apply List.Perm.cons
        have k : (A ++ a::b::W).Perm (a:: (A ++ b::W)) := List.perm_middle
        have j : (src t :: dst t :: (a :: (A ++ b::W))).Perm (L ++ R) := by
          change (([src t,dst t] ++ (L ++ b::W))).Perm (L ++ ([src t,dst t] ++ b::W))
          rw [← List.append_assoc,← List.append_assoc]
          exact List.perm_append_comm.append_right _
        exact ((k.cons _).cons _).trans j
      have hl : L.length < (D.filter color).length := by simp [L];omega
      have hr : R.length < (D.filter color).length := by
        simp [R] at *;omega
      have k : D.Perm (src e :: dst e :: (R ++ L ++ [])) :=
        m.trans (((List.perm_append_comm.append_right []).cons _).cons _)
      have finish (s) (h : Reach (disk D) s) (v : live (disk D) s e)
          (l : Uniform L i s) (r : Uniform R (!i) s) : Prepared D A (a::b::W) e t i s := by
        refine ⟨h,v,fun u j => l _ (List.mem_cons_of_mem _ j),r _ (by simp [R]),r _ (by simp [R]),?_⟩
        intro j o
        have q := o a (by simp)
        have z := o b (by simp)
        rw [l a (by simp [L])] at q
        rw [r b (by simp [R])] at z
        cases i <;> simp_all
      cases i
      · obtain ⟨s,h,v,l,r⟩ := arrange nd bal conn k hr hl
        exact ⟨s,finish s h v r l⟩
      · obtain ⟨s,h,v,l,r⟩ := arrange nd bal conn m hl hr
        exact ⟨s,finish s h v l r⟩
#print axioms prepareOuter
end Torque
