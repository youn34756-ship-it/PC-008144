import Generators
namespace Torque

structure Arm (B : Board) (o : Site) (p : Hop) : Prop where
  root : src p = o
  start : B o
  tip : B (dst p)

structure Fork (B : Board) (o : Site) (p q r : Hop) : Prop where
  a : Arm B o p
  b : Arm B o q
  c : Arm B o r
  ab : dst p ≠ dst q
  bc : dst q ≠ dst r
  ca : dst r ≠ dst p

def NontrivialBase (B : Board) := ∃ o p q r, Fork B o p q r
def Connected (B : Board) := ∀ U : Site → Prop,
  (∀ p, B (src p) → B (dst p) → U (src p) → U (dst p)) →
    ∀ o, B o → U o → ∀ v, B v → U v
def Balanced (D : List Site) := (D.filter color).length = (D.filter (fun v => !(color v))).length

variable {B : Board} {o : Site} {p q r : Hop} {D : List Site}
theorem Arm.ne (h : Arm B o p) : o ≠ dst p := h.root ▸ ends p
theorem Arm.col (h : Arm B o p) : color (dst p) = !color o := by rw [colors,h.root]

theorem pairExists {l : List Site} {a b : Site} (x : a ∈ l) (y : b ∈ l) (m : a ≠ b) :
    2 ≤ l.length := by
  cases l with
  | nil => simp at x
  | cons u t =>
    cases t with
    | nil =>
      simp at x y
      exact False.elim (m (x.trans y.symm))
    | cons => simp

theorem remote (nd : D.Nodup) (e : Balanced D) (a : Fork (disk D) o p q r) :
    ∃ v ∈ D, v ≠ o ∧ color v = color o := by
  let S := D.filter (fun v => decide (color v = color o))
  have h : 2 ≤ S.length := by
    have b := a.a.col
    have c := a.b.col
    unfold Balanced at e
    have l : dst p ∈ D := a.a.tip
    have k : dst q ∈ D := a.b.tip
    cases i : color o
    · have f : S = D.filter (fun v => !color v) := by simp [S,i]
      rw [f,← e]
      exact pairExists (List.mem_filter.mpr ⟨l,by simp [b,i]⟩)
        (List.mem_filter.mpr ⟨k,by simp [c,i]⟩) a.ab
    · have f : S = D.filter color := by simp [S,i]
      rw [f,e]
      exact pairExists (List.mem_filter.mpr ⟨l,by simp [b,i]⟩)
        (List.mem_filter.mpr ⟨k,by simp [c,i]⟩) a.ab
  have u : o ∈ S := List.mem_filter.mpr ⟨a.a.start,by simp⟩
  have w := List.perm_cons_erase u
  have v := w.length_eq
  have m : S.Nodup := nd.filter _
  have n := (List.nodup_cons.mp (m.perm w)).1
  cases f : S.erase o with
  | nil => rw [f] at v;simp at v;omega
  | cons x l =>
    have t : x ∈ S.erase o := by rw [f];simp
    have j := List.mem_filter.mp (show x ∈ S from List.mem_of_mem_erase t)
    exact ⟨x,j.1,fun p => n (p ▸ t),of_decide_eq_true j.2⟩

structure OpenFork (B : Board) (o : Site) (p q r f : Hop) : Prop extends Fork B o p q r where
  beyond : Arm B (dst p) f
  extra : dst f ≠ o

theorem access (nd : D.Nodup) (e : Balanced D) (h : Connected (disk D))
    (a : NontrivialBase (disk D)) :
    ∃ o p q r f, OpenFork (disk D) o p q r f := by
  obtain ⟨o,p,q,r,m⟩ := a
  obtain ⟨v,hv,n,c⟩ := remote nd e m
  let U := fun x => x=o ∨ ∃ t, Arm (disk D) o t ∧ dst t = x
  have u : ¬ U v := by
    rintro (i|⟨t,b,j⟩)
    · exact n i
    · have l := b.col
      rw [j,c] at l
      cases i : color o <;> rw [i] at l <;> contradiction
  have z : ∃ t f, Arm (disk D) o t ∧ Arm (disk D) (dst t) f ∧ dst f ≠ o := by
    by_contra k
    apply u
    apply h U _ o m.a.start (Or.inl rfl) v hv
    intro f s t r
    rcases r with g|⟨w,j,i⟩
    · exact Or.inr ⟨f,⟨g,m.a.start,t⟩,rfl⟩
    · exact Or.inl (by by_contra l;exact k ⟨w,f,j,⟨i.symm,j.tip,t⟩,l⟩)
  obtain ⟨t,f,x,y,z⟩ := z
  by_cases i : dst t = dst p
  · exact ⟨o,p,q,r,f,m,i ▸ y,z⟩
  by_cases j : dst t = dst q
  · exact ⟨o,q,r,p,f,⟨m.b,m.c,m.a,m.bc,m.ca,m.ab⟩,j ▸ y,z⟩
  exact ⟨o,t,p,q,f,⟨x,m.a,m.b,i,m.ab,Ne.symm j⟩,y,z⟩
end Torque
