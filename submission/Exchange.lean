import Tripod
namespace Torque
def exchange (p q r : Hop) := [q,rev p,r,rev q,p,rev r]
def opposite (s : Bits) : Bits := fun x => !s x

variable {B : Board} {o : Site} {p q r f : Hop} {s t : Bits} {l : List Hop}

theorem dualStep (s : Bits) (p : Hop) : step (opposite s) (rev p) = opposite (step s p) := by
  funext v;simp only [opposite,step,hitRev];split <;> rfl
theorem dualRoute (a : Route B s t l) : Route B (opposite s) (opposite t) (l.map rev) := by
  induction l generalizing s with
  | nil =>
    have e : s=t := a.ends
    subst s;exact .nil _ _
  | cons p l ih =>
    obtain ⟨x,y⟩ := cutRoute a
    have u : live B (opposite s) (rev p) := by
      simp [live,opposite,x.1,x.2.1,x.2.2.1,x.2.2.2]
    have h := Route.single u
    rw [dualStep] at h
    exact h.app (ih y)

theorem Arm.here (h : Arm B o p) (s) : step s p o = !(s o) := by
  simp [step,hit,h.root]
theorem Arm.there (_h : Arm B o p) (s) : step s p (dst p) = !(s (dst p)) := by
  simp [step,hit]
theorem Arm.away (h : Arm B o p) {q} (k : Arm B o q) (d : dst p ≠ dst q) (s) :
    step s p (dst q) = s (dst q) := by simp [step,hit,h.root,k.ne,d]
theorem Arm.out (h : Arm B o p) (a : s o = true) (b : s (dst p) = false) : live B s p :=
  ⟨by rw [h.root];exact h.start,h.tip,by rw [h.root];exact a,b⟩
theorem Arm.into (h : Arm B o p) (a : s o = false) (b : s (dst p) = true) : live B s (rev p) := by
  simp [live,h.root,h.start,h.tip,a,b]

theorem stepReverse (s : Bits) (p : Hop) : step s (rev p) = step s p := by
  funext v;simp [step,hitRev]

theorem exchangeRoute (h : Fork B o p q r) (a : s o = true) (b : s (dst p) = true)
    (c : s (dst q) = false) (d : s (dst r) = false) :
    Route B s s (exchange p q r) := by
  constructor
  · simp only [exchange,ready,stepReverse]
    refine ⟨h.b.out a c,h.a.into ?_ ?_,h.c.out ?_ ?_,h.b.into ?_ ?_,h.a.out ?_ ?_,h.c.into ?_ ?_,
      trivial⟩ <;> simp only [h.a.here,h.b.here,h.c.here,h.a.there,h.b.there,h.c.there,
      h.a.away h.b h.ab,h.b.away h.a h.ab.symm,h.b.away h.c h.bc,h.c.away h.b h.bc.symm,
      h.a.away h.c h.ca.symm,h.c.away h.a h.ca,a,b,c,d] <;> rfl
  · funext v
    simp only [go,exchange,List.foldl_cons,List.foldl_nil,stepReverse,step]
    split_ifs <;> simp

theorem arrive (h : OpenFork B o p q r f) (a : s o = true) (b : s (dst f) = true)
    (c : s (dst p) = false) (d : s (dst q) = false) (e : s (dst r) = false) :
    Route B s s (rev f :: exchange p q r ++ [f]) := by
  have j := Route.single (h.beyond.into c b)
  have u : dst f ≠ dst q := fun k => by rw [k,d] at b;contradiction
  have v : dst f ≠ dst r := fun k => by rw [k,e] at b;contradiction
  have w := h.a.ne.symm
  have z : Route B (step s (rev f)) (step s (rev f)) (exchange p q r) := by
    apply exchangeRoute h.toFork <;>
      simp [step,hit,h.beyond.root,h.extra,u,v,h.ab,h.ca.symm,w,a,c,d,e]
  have t := j.back
  rw [backHead,revInvol] at t
  exact (j.app z).app t
end Torque
