import OuterExtend
namespace Torque.Outer
open PairMoves
variable {B K : Board} {s t : Bits} {p : Hop} {l : List Hop} {x : Site} {b : Bool}
    {I : Type} {tag : Site → I}

def lane (B K : Board) (tag : Site → I) (i : I) : Board :=
  fun x => B x ∧ ¬K x ∧ tag x=i

def AccessGate (B K : Board) (tag : Site → I) (i : I) (x : Site) :=
  ∃ p, lane B K tag i (src p) ∧ dst p=x

theorem Visit.touches (v : Visit B K tag s) (h : blank K s) :
    AccessGate B K tag v.comp v.gate := by
  by_contra no
  have f {u : Bits} {m : List Hop} (r : Route v.region u v.target m) :
      Route (lane B K tag v.comp) u v.target m := by
    induction m generalizing u with
    | nil => rw [show u=v.target from r.ends];exact .nil _ _
    | cons p m ih =>
      obtain ⟨⟨i,j,d,e⟩,k⟩ := cutRoute r
      have o {q : Hop} (y : v.region (src q)) (z : v.region (dst q)) :
          lane B K tag v.comp (src q) := by
        refine ⟨y.1,y.2.resolve_right ?_⟩
        intro t
        have n := z.2.resolve_right (fun l => ends q (t.trans l.symm))
        exact no ⟨rev q,⟨z.1,n⟩,by simpa using t⟩
      have l' : lane B K tag v.comp (dst p) := o (q:=rev p) j (by simpa using i)
      exact ⟨⟨⟨o i j,l',d,e⟩,(ih k).valid⟩,(ih k).ends⟩
  have r := f v.valid
  obtain ⟨⟨x,i,j⟩,y,n,o⟩ := v.mixed
  rw [← r.outside _ (fun w => w.2.1 i),h x i y n,r.outside _ (fun w => w.2.1 n),o] at j
  contradiction

def supplied (B K : Board) (tag : Site → I) (s : Bits) (b : Bool) (x : Site) :=
  B x ∧ ¬ K x ∧ ∃ t l, Route (lane B K tag (tag x)) s t l ∧ t x ≠ b

theorem forward (z : Labels B K tag) (m : supplied B K tag s b (src p))
    (j : B (dst p)) (k : ¬ K (dst p)) : supplied B K tag s b (dst p) := by
  obtain ⟨i,h,t,l,r,u⟩ := m
  have a := z p i j h k
  refine ⟨j,k,?_⟩
  rw [← a]
  by_cases n : t (dst p) = b
  · have g : lane B K tag (tag (src p)) (src p) := ⟨i,h,rfl⟩
    have f : lane B K tag (tag (src p)) (dst p) := ⟨j,k,a.symm⟩
    have op : live (lane B K tag (tag (src p))) t (Mask.inward p b) := by
      cases b <;> simp [live,Mask.inward,g,f,n] <;> simpa using u
    exact ⟨_,_,r.app (.single op),by cases b <;> simp [Mask.inward,step,hit,n]⟩
  exact ⟨_,_,r,n⟩

theorem into (k : rich K) (a : ∀ x, K x → B x)
    (h : ∀ x, K x → s x=b) (m : supplied B K tag s b (src p)) (j : K (dst p)) :
    ∃ v : Visit B K tag s, v.gate=dst p := by
  obtain ⟨i,n,t,l,r,u⟩ := m
  let P := sector B K tag (tag (src p)) (dst p)
  have r' : Route P s t l := subroute r (fun _ g => ⟨g.1,.inl g.2⟩)
  have eq (x) (m : K x) : t x=b := (r.outside _ (fun f => f.2.1 m)).symm.trans (h x m)
  have g : P (src p) := ⟨i,.inl ⟨n,rfl⟩⟩
  have f : P (dst p) := ⟨a _ j,.inr rfl⟩
  have op : live P t (Mask.inward p b) := by
    have y := eq _ j
    cases b <;> simp [live,Mask.inward,g,f,y] <;> simpa using u
  obtain ⟨x,q,v,w⟩ := k (src p) (dst p)
  have mixed : Mixed K (step t (Mask.inward p b)) := by
    apply Mask.diffMixed j q
    cases b <;> simp [Mask.inward,step,hit,v.symm,w.symm,eq _ j,eq _ q]
  exact ⟨⟨_,_,j,_,_,r'.app (.single op),mixed⟩,rfl⟩
#print axioms Visit.touches
#print axioms into
end Torque.Outer
