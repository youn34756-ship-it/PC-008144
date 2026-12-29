import FrameTransfer
namespace Torque.Patch
open Mask
variable {B : Board} {G : Type} [AddGroup G] {f : Bits → Hop → G}
  {s t : Bits} {p : Hop} {x y z w : Site}

theorem arrowEq (f : Bits → Hop → G) (i : live B s p) (h : step s p=t) :
    arrow f s t = f s p := by
  have g : ∃ q, live (fun _ => True) s q ∧ step s q = t :=
    ⟨p,⟨trivial,trivial,i.2.2⟩,h⟩
  rw [arrow,dite_eq_left g,singleUnique g.choose_spec.1
    (show live (fun _ => True) _ p from ⟨trivial,trivial,i.2.2⟩) (g.choose_spec.2.trans h.symm)]

theorem twice (s : Bits) (x : Site) : Mask.toggle (Mask.toggle s x) x = s := by
  funext v;unfold Mask.toggle;split <;> simp

theorem adjacentStep (i : B x) (j : B y) (a : adjacentTo x y) (d : s x ≠ s y) :
    ∃ p, live B s p ∧ step s p = Mask.toggle (Mask.toggle s x) y ∧
      ∀ v, hit p v → x=v ∨ y=v := by
  obtain ⟨p,rfl,rfl⟩ := a
  have eq : step s p = Mask.toggle (Mask.toggle s (src p)) (dst p) := by
    funext v
    by_cases t : src p=v
    · subst v;simp [step,hit,Mask.toggle,(ends p).symm]
    simp [step,hit,Mask.toggle,t]
  cases h : s (src p)
  · rw [h] at d
    exact ⟨rev p,⟨j,by simpa using i,by simpa using Ne.symm d,by simpa using h⟩,
      (stepReverse _ _).trans eq,fun _ k => (hitRev _ _).mp k⟩
  rw [h] at d
  exact ⟨p,⟨i,j,h,by simpa using Ne.symm d⟩,eq,fun _ k => k⟩

structure Ring (B : Board) (x y z w : Site) : Prop where
  one : B x
  two : B y
  three : B z
  four : B w
  ab : adjacentTo x y
  bc : adjacentTo y z
  cd : adjacentTo z w
  da : adjacentTo w x
  ac : x ≠ z
  bd : y ≠ w

theorem Ring.rot (r : Ring B x y z w) : Ring B y z w x :=
  ⟨r.two,r.three,r.four,r.one,r.bc,r.cd,r.da,r.ab,r.bd,r.ac.symm⟩

def Sound (B : Board) (a : Motion B) (x y z w : Site) :=
  ∀ {s}, Reach B s → special s x y z w → Multiple a (tour (detector B) s x y z w)

theorem carryBack {a b c d : G} (h : Central a) (e : Core.Carries b c d)
    (r : Multiple a d) : Multiple a c := by
  obtain ⟨n,rfl⟩ := r
  exact ⟨n,Core.pull e (show Core.Carries b (n • a) (n • a) from (h b).zsmul_left n)⟩

theorem Ring.next (r : Ring B x y z w) (m : special s x y z w) :
    ∃ p, live B s p ∧ step s p = Mask.toggle (Mask.toggle s x) y ∧
      special (step s p) y z w x ∧ ∀ v, hit p v → x=v ∨ y=v := by
  obtain ⟨p,i,h,k⟩ := adjacentStep r.one r.two r.ab m.1
  refine ⟨p,i,h,?_,k⟩
  obtain ⟨d,a,b⟩ := m
  rw [h]
  simp only [special,Mask.toggle,r.ac,Prune.nearNe r.bc,r.bd,(Prune.nearNe r.da).symm,
    Prune.nearNe r.ab,(Prune.nearNe r.ab).symm,↓reduceIte]
  revert d
  rw [a,b]
  cases s x <;> cases s w <;> decide

theorem rotate {a : Motion B} (h : Central a) (r : Ring B x y z w)
    (g : Sound B a y z w x) : Sound B a x y z w := by
  intro s u d
  obtain ⟨p,i,e,m,_⟩ := r.next d
  have f := g ((Route.single i).reach.mp u) m
  apply carryBack h (b:=detector B s p) _ f
  rw [← arrowEq (detector B) i e,e]
  unfold Core.Carries tour
  simp only [twice,add_assoc]
#print axioms rotate
end Torque.Patch
