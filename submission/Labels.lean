import Floors
namespace Torque
variable {A : Type*} [AddGroup A]

def rewired (p q u v : Hop) :=
  src p = src u ∧ src q = src v ∧ dst p = dst v ∧ dst q = dst u

/-- Labels of physical layers, in an arbitrary group. The empty matching
is normalized away. In the vertical flip the first layer has just the
opposite copy of p. Erasing the pair leaves the extra dominoes in l. -/
structure FloorLaws (B : Board) (w : Bits → List Hop → A) : Prop where
  idle : ∀ s, w s [] = 0
  vertical : ∀ {b s p l}, layer B b (p::l) → ready B s (p::l) →
    w (step s p) [rev p] + w s (p::l) = w (step s p) l
  order : ∀ {b s p q}, layer B b [p,q] → ready B s [p,q] → w s [p,q] = w s [q,p]
  square : ∀ {b s p q u v}, layer B b [p,q] → layer B b [u,v] →
    ready B s [p,q] → ready B s [u,v] → rewired p q u v → w s [p,q] = w s [u,v]

def path (f : Bits → Hop → A) : Bits → List Hop → A
  | _, [] => 0
  | s, p::l => f s p + path f (step s p) l

def floors (w : Bits → List Hop → A) : Bits → List (List Hop) → A
  | _, [] => 0
  | s, l::t => w s l + floors w (go s l) t

theorem pathApp (f : Bits → Hop → A) (s : Bits) (l t : List Hop) :
    path f s (l++t) = path f s l + path f (go s l) t := by
  induction l generalizing s with
  | nil => simp [path,go]
  | cons p l ih =>
    simp only [List.cons_append,path,ih,add_assoc]
    rfl

def edge (w : Bits → List Hop → A) (s : Bits) (p : Hop) := w s [p]

theorem twoLive {p q B s} (h : live B s p) (k : live B s q)
    (d : apart p q) (e : color (src p) = color (src q)) :
    layer B (color (src p)) [p,q] ∧ ready B s [p,q] := by
  refine ⟨⟨List.pairwise_pair.mpr d,?_⟩,h,d.other k,by trivial⟩
  simp [e,h.1,h.2.1,k.1,k.2.1]

namespace FloorLaws
variable {B : Board} {w : Bits → List Hop → A} (W : FloorLaws B w)
include W

theorem undo {s p} (h : live B s p) :
    edge w (step s p) (rev p) = -edge w s p := by
  have r := W.vertical (singleton h) (show ready B s [p] from ⟨h,trivial⟩)
  rw [W.idle] at r
  exact eq_neg_of_add_eq_zero_left r

theorem separate {s b l} (a : layer B b l) (h : ready B s l) :
    w s l = path (edge w) s l := by
  induction l generalizing s with
  | nil => exact W.idle s
  | cons p l ih =>
    have c := W.vertical a h
    rw [ready] at h
    have sub : layer B b l :=
      ⟨(List.pairwise_cons.mp a.1).2,fun q hq => a.2 q (List.mem_cons_of_mem _ hq)⟩
    have u := W.undo h.1
    unfold edge at u
    rw [u,ih sub h.2] at c
    rw [path,← c,edge,add_neg_cancel_left]

theorem flatten {s b L} (a : matchings B b L) (h : ready B s L.flatten) :
    floors w s L = path (edge w) s L.flatten := by
  induction L generalizing b s with
  | nil => rfl
  | cons l t ih =>
    rw [matchings] at a
    rw [List.flatten_cons,readyAppend] at h
    rw [floors,List.flatten_cons,pathApp,W.separate a.1 h.1,ih a.2 h.2]

theorem sameColor {s p q} (h : live B s p) (k : live B s q) (d : apart p q)
    (e : color (src p) = color (src q)) :
    edge w s p + edge w (step s p) q = edge w s q + edge w (step s q) p := by
  obtain ⟨a,b⟩ := twoLive h k d e
  obtain ⟨c,f⟩ := twoLive k h d.symm e.symm
  have t := W.order a b
  rw [W.separate a b,W.separate c f] at t
  simpa only [path,add_zero] using t

/-- Opposite parity: start at the state after p, use the ordinary
same-layer order identity on rev p and q, and cancel two inverse pairs. -/
theorem commute {s p q} (h : live B s p) (k : live B s q) (d : apart p q) :
    edge w s p + edge w (step s p) q = edge w s q + edge w (step s q) p := by
  by_cases e : color (src p) = color (src q)
  · exact W.sameColor h k d e
  have eq : color (src (rev p)) = color (src q) := by
    rw [revSrc,colors]
    cases a : color (src p) <;> cases b : color (src q) <;> simp_all
  have di : apart (rev p) q := fun x hx => d x ((hitRev p x).mp hx)
  have a := W.sameColor (reverseLive h) (d.other k) di eq
  rw [undoStep,W.undo h,swapStep s p q,W.undo (d.symm.other h)] at a
  calc
    _ = edge w s p + ((edge w (step s p) q + -edge w (step s q) p) + edge w (step s q) p) := by
      rw [add_assoc (edge w (step s p) q),neg_add_cancel,add_zero]
    _ = _ := by rw [← a,← add_assoc,add_neg_cancel_left]

theorem matching {s b p q u v} (l : layer B b [p,q]) (m : layer B b [u,v])
    (a : ready B s [p,q]) (d : ready B s [u,v]) (e : rewired p q u v) :
    edge w s p + edge w (step s p) q = edge w s u + edge w (step s u) v := by
  have k := W.square l m a d e
  rw [W.separate l a,W.separate m d] at k
  simpa only [path,add_zero] using k

#print axioms flatten
#print axioms commute
#print axioms matching
end FloorLaws
end Torque
