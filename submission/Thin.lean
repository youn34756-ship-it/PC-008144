import Negative
import Residual
namespace Torque
variable {D : List Site} {q r t p : Hop} {s : Bits}

theorem twoOnly (h : ¬NontrivialBase (disk D)) {o : Site} (a : Arm (disk D) o p)
    (b : Arm (disk D) o q) (z : dst p ≠ dst q) (c : Arm (disk D) o r) :
    dst r = dst p ∨ dst r = dst q := by
  by_cases k : dst r = dst p
  · exact Or.inl k
  by_cases l : dst r = dst q
  · exact Or.inr l
  exact False.elim (h ⟨o,p,q,r,a,b,c,z,(fun e => l e.symm),k⟩)

theorem fourOnly (nd : D.Nodup) (conn : Connected (disk D)) (thin : ¬ NontrivialBase (disk D))
    (b : Box q r t p) (i : src q ∈ D) (j : dst q ∈ D) (u : src t ∈ D) (v : dst t ∈ D) :
    D.Perm [src q,dst q,src t,dst t] := by
  let S := [src q,dst q,src t,dst t]
  have ac : src q ≠ src t := fun e => b.opposite _ (.inl rfl) (.inl e.symm)
  have ad : src q ≠ dst t := fun e => b.opposite _ (.inl rfl) (.inr e.symm)
  have bc : dst q ≠ src t := fun e => b.opposite _ (.inr rfl) (.inl e.symm)
  have bd : dst q ≠ dst t := fun e => b.opposite _ (.inr rfl) (.inr e.symm)
  have sd : S.Nodup := by simp [S,ends,ac,ad,bc,bd]
  have close (f : Hop) (x : src f ∈ D) (y : dst f ∈ D) (m : src f ∈ S) : dst f ∈ S := by
    have use {o : Site} {g k : Hop} (z : src f = o) (a : src g = o) (d : src k = o)
        (l : dst g ∈ S) (w : dst k ∈ S) (n : dst g ≠ dst k) : dst f ∈ S := by
      have sub : S ⊆ D := by simp [S,List.cons_subset,i,j,u,v]
      have e : o ∈ D := z ▸ x
      rcases twoOnly thin (p:=g) (q:=k) (r:=f) ⟨a,e,sub l⟩ ⟨d,e,sub w⟩ n ⟨z,e,y⟩ with E|E
      · rwa [E]
      rwa [E]
    simp [S] at m
    rcases m with z|z|z|z
    · apply use (g:=q) (k:=r) z rfl b.start <;> simp [S,b.left,bc]
    · apply use (g:=rev q) (k:=rev p) z rfl b.finish <;> simp [S,← b.right,ad]
    · apply use (g:=rev r) (k:=t) z b.left rfl <;> simp [S,b.start,ad]
    · apply use (g:=rev t) (k:=p) z rfl b.right.symm <;> simp [S,b.finish,bc.symm]
  exact (List.perm_ext_iff_of_nodup nd sd).mpr (fun x =>
    ⟨conn (fun z => z ∈ S) close _ i (by simp [S]) x, fun t => (show S ⊆ D by simp [S,List.cons_subset,i,j,u,v]) t⟩)
#print axioms fourOnly

theorem thinFlat {A : Type} [AddGroup A] (f : Bits → Hop → A) (nd : D.Nodup)
    (bal : Balanced D) (conn : Connected (disk D)) (thin : ¬ NontrivialBase (disk D)) :
    RimZero (disk D) f := by
  intro s q r t p reach b h
  have off (steps : ready (disk D) s [r,t,p] ∨ ready (disk D) s [p,t,r]) :
      s (src t) ≠ s (dst t) := by
    intro eq
    obtain ⟨i,j⟩ := boxInside b steps
    have m := fourOnly nd conn thin b h.1 h.2.1 i j
    obtain ⟨l,z⟩ := reach
    have a := z.count nd
    have c := halfSize bal
    rw [m.length_eq] at c
    rw [(m.filter s).length_eq] at a
    cases e : s (dst t) <;> simp [h.2.2.1,h.2.2.2,eq,e] at a c <;> omega
  constructor
  · intro y
    exfalso
    apply off (.inl y)
    have a := y.1.2.2.2
    have c := y.2.1.2.2.2
    rw [b.left] at a
    have z : src q ≠ dst t := fun e => b.opposite _ (.inl rfl) (.inr e.symm)
    simpa [step,hit,b.start,b.left,z,ends,a] using c.symm
  · intro y
    exfalso
    apply off (.inr y)
    have a := y.1.2.2.1
    have c := y.2.1.2.2.1
    rw [← b.right] at a
    have z : dst q ≠ src t := fun e => b.opposite _ (.inr rfl) (.inl e.symm)
    simpa [step,hit,b.finish,← b.right,z,(ends t).symm,a] using c

theorem thinObstruction (build : Assembly D) (nd : D.Nodup) (bal : Balanced D)
    (conn : Connected (disk D)) (thin : ¬ NontrivialBase (disk D)) : ¬ Complete nd := by
  intro h
  obtain ⟨x,m⟩ := h.2 1
  have a := build.vanish (twistHom nd) (thinFlat _ nd bal conn thin) x
  omega
#print axioms thinObstruction
end Torque
