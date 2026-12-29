import SpineBase
namespace Torque.Spine
open Prune
variable {D : List Site} {p q : Hop} {P : Site → Prop}
structure Block (D : List Site) : Prop where
  nd : D.Nodup
  firm : Firm (disk D)
  size : 3 ≤ D.length
  solid : Solid D
namespace Block
theorem hasFace (z : Block D) (i : src p ∈ D) (j : dst p ∈ D) :
    Full D (dualL p) ∨ Full D (dualR p) := faceAt z.nd z.firm z.size i j

theorem bend (z : Block D) (i : src p ∈ D) (j : dst p ∈ D)
    (u : src q = src p) (v : dst q ∈ D) (w : dst q ≠ dst p) :
    ∃ l, Ground D l ∧ Circulation l ∧ current l p = 1 ∧
      ∀ r, src r = src p → dst r ≠ dst p → dst r ≠ dst q → current l r = 0 := by
  have c : Connected (disk (D.erase (src p))) := by rw [← cut_disk z.nd];exact z.firm.single _
  have m := List.perm_cons_erase i
  have n := (List.nodup_cons.mp (z.nd.perm m)).1
  have t : src p ≠ dst q := u ▸ ends q
  have a := (List.mem_cons.mp (m.mem_iff.mp j)).resolve_left (ends p).symm
  have b := (List.mem_cons.mp (m.mem_iff.mp v)).resolve_left t.symm
  obtain ⟨l,g,s,d⟩ := closeArms (a:=p) (b:=q) c (fun _ k => List.mem_of_mem_erase k) i rfl u a b
  refine ⟨l,g,s,?_,?_⟩
  · rw [d p n]
    simp [direction,w,t.symm,ends,u]
  intro r h e k
  rw [d r (by rwa [h])]
  simp [direction,h,e.symm,u,t.symm,(ends p).symm,k.symm]

theorem extraFace (z : Block D) (h : Full D (dualL p))
    (third : dst (rightArm p) ∈ D) :
    Full D (dualR p) ∨ Full D (dualL (leftArm p)) := by
  obtain ⟨i,j,_⟩ := front h
  obtain ⟨l,g,c,t,r⟩ := z.bend (p:=p) (q:=rightArm p) i j rfl third (perpendicular p).2.1
  have e := (dualDiff c p).trans t
  have k := (dualDiff c (leftArm p)).trans (r _ rfl (perpendicular p).1 (perpendicular p).2.2)
  rw [fanL] at k
  by_cases m : winding l (dualR p) = 0
  · exact .inr (filled z.solid g c (by omega))
  exact .inl (filled z.solid g c m)

theorem localLink (z : Block D) (rel : FaceLinked D P) (x y : ℤ) :
    let a := (x,y)
    let b := (x-1,y)
    let c := (x-1,y-1)
    let d := (x,y-1)
    (Full D a → Full D b → (P a ↔ P b)) ∧
    (Full D b → Full D c → (P b ↔ P c)) ∧
    (Full D c → Full D d → (P c ↔ P d)) ∧
    (Full D d → Full D a → (P d ↔ P a)) ∧
    (Full D a → Full D c → (P a ↔ P c)) ∧
    (Full D b → Full D d → (P b ↔ P d)) := by
  dsimp only
  have ab := rel ⟨x,y,.north⟩
  have bc := rel ⟨x,y,.west⟩
  have cd := rel ⟨x,y,.south⟩
  have da := rel ⟨x,y,.east⟩
  simp only [dualL,dualR,rev,opp,dx,dy,← sub_eq_add_neg,add_zero,add_sub_cancel_right] at ab bc cd da
  refine ⟨fun a b => (ab b a).symm,fun b c => (bc c b).symm,
    fun c d => (cd d c).symm,fun d a => (da a d).symm,?_,?_⟩
  · intro a c
    have f := z.extraFace (p:=⟨x,y,.east⟩) a
    simp [dualL,dualR,rev,opp,leftArm,rightArm,dst,dx,dy,← sub_eq_add_neg] at f
    have u := c.2.1
    simp at u
    rcases f u with d|b
    · exact (da a d).trans (cd d c)
    exact (ab b a).symm.trans (bc c b).symm
  intro b d
  have f := z.extraFace (p:=⟨x,y,.north⟩) b
  simp [dualL,dualR,rev,opp,leftArm,rightArm,dst,dx,dy] at f
  have u := d.2.2.2
  simp at u
  rcases f u with a|c
  · exact (ab b a).trans (da a d)
  exact (bc c b).symm.trans (cd d c).symm
#print axioms localLink

theorem transferFace (z : Block D) (rel : FaceLinked D P) {a b v : Site}
    (u : Full D a) (i : vertexOf a v) (w : Full D b) (j : vertexOf b v) : P a ↔ P b := by
  obtain ⟨x,y⟩ := v
  obtain ⟨ab,bc,cd,da,ac,bd⟩ := z.localLink rel x y
  rcases incidentCases i with rfl|rfl|rfl|rfl <;> rcases incidentCases j with rfl|rfl|rfl|rfl <;>
    first | rfl | exact ab u w | exact bc u w | exact cd u w | exact da u w |
      exact ac u w | exact bd u w | exact (ab w u).symm | exact (bc w u).symm |
      exact (cd w u).symm | exact (da w u).symm | exact (ac w u).symm | exact (bd w u).symm

theorem faceConnected (z : Block D) (rel : FaceLinked D P) {a b : Site}
    (u : Full D a) (w : Full D b) (h : P a) : P b := by
  let U := fun x => ∃ v, Full D v ∧ vertexOf v x ∧ P v
  have start : U a := ⟨a,u,.inl rfl,h⟩
  have step (q : Hop) (i : src q ∈ D) (j : dst q ∈ D) (m : U (src q)) : U (dst q) := by
    obtain ⟨v,f,t,g⟩ := m
    obtain ⟨⟨l,r⟩,c,d⟩ := sidesTouch q
    rcases z.hasFace i j with e|e
    · exact ⟨_,e,c,(z.transferFace rel f t e l).mp g⟩
    exact ⟨_,e,d,(z.transferFace rel f t e r).mp g⟩
  obtain ⟨v,f,t,g⟩ := z.firm.conn U step _ u.1 start _ w.1
  exact (z.transferFace rel f t w (.inl rfl)).mp g
#print axioms faceConnected
end Block
end Torque.Spine
