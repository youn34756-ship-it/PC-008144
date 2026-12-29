import Labels
namespace Torque
variable {A : Type*} [AddGroup A]

structure TokenLaws (B : Board) (f : Bits → Hop → A) : Prop where
  undo : ∀ {s p}, live B s p → f (step s p) (rev p) = -f s p
  commute : ∀ {s p q}, live B s p → live B s q → apart p q →
    f s p + f (step s p) q = f s q + f (step s q) p
  square : ∀ {s b p q u v}, layer B b [p,q] → layer B b [u,v] →
    ready B s [p,q] → ready B s [u,v] → rewired p q u v →
    f s p + f (step s p) q = f s u + f (step s u) v

theorem floorToToken {B : Board} {w : Bits → List Hop → A} (h : FloorLaws B w) :
    TokenLaws B (edge w) := ⟨h.undo,h.commute,h.matching⟩

theorem endSame {p q u v : Hop} (d : rewired p q u v) (s : Bits) :
    step (step s p) q = step (step s u) v := by
  obtain ⟨a,b,c,d⟩ := d
  funext x
  have ne := ends p
  have ne' := ends q
  have ne1 := ends u
  have ne2 := ends v
  simp only [step,hit,a,b,c,d]
  grind

namespace TokenLaws
variable {B : Board} {f : Bits → Hop → A} (h : TokenLaws B f)
include h

theorem reorder {s l r} (t : l.Perm r) (a : List.Pairwise apart l) (w : ready B s l) :
    path f s l = path f s r ∧ go s l = go s r := by
  induction t generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons p t ih =>
    obtain ⟨e,g⟩ := ih (List.pairwise_cons.mp a).2 (show ready B (step s p) _ from w.2)
    exact ⟨congrArg (f s p + ·) e,g⟩
  | swap p q l =>
    have liveAll := (prepare a).mp w
    have e := h.commute (liveAll q (by simp)) (liveAll p (by simp))
      ((List.pairwise_cons.mp a).1 _ (by simp))
    constructor
    · simp only [path,← add_assoc]
      rw [e,swapStep s q p]
    · simp only [go,List.foldl_cons,swapStep s q p]
  | trans t u i j =>
    have e := i a w
    have b := t.pairwise a apart.symm
    have k := j b ((prepare b).mpr (fun p hp => (prepare a).mp w p (t.mem_iff.mpr hp)))
    exact ⟨e.1.trans k.1,e.2.trans k.2⟩

theorem erase {s l p} (r : List Hop) (w : ready B s (l ++ p::rev p::r)) :
    path f s (l ++ p::rev p::r) = path f s (l ++ r) ∧
    go s (l ++ p::rev p::r) = go s (l ++ r) := by
  have ok := (readyAppend _ _ _ _).mp w
  have a : live B (go s l) p := ok.2.1
  constructor
  · rw [pathApp,pathApp f s l r,path,path,h.undo a,undoStep,add_neg_cancel_left]
  · simp only [go,List.foldl_append,List.foldl_cons,undoStep]

theorem replace {s b p q u v} (r : List Hop)
    (l : layer B b [p,q]) (m : layer B b [u,v])
    (a : ready B s [p,q]) (d : ready B s [u,v]) (e : rewired p q u v) :
    path f s (p::q::r) = path f s (u::v::r) ∧
    go s (p::q::r) = go s (u::v::r) := by
  constructor
  · simp only [path,← add_assoc]
    rw [h.square l m a d e,endSame e]
  · simp only [go,List.foldl_cons,endSame e]

theorem toFloor : FloorLaws B (path f) := by
  constructor
  · intro s; rfl
  · intro b s p l a w
    have u : live B s p := w.1
    rw [path,path,path,add_zero,h.undo u,neg_add_cancel_left]
  · intro b s p q a w
    exact (h.reorder (List.Perm.swap q p []) a.1 w).1
  · intro b s p q u v l m a d e
    exact (h.replace [] l m a d e).1

#print axioms toFloor
#print axioms reorder
#print axioms erase
end TokenLaws
end Torque
