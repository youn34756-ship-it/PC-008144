import OuterGate
namespace Torque.Outer
open PairMoves
variable {D : List Site} {K : Board} {s : Bits} {p : Hop} {x : Site}
    {I : Type} {tag : Site → I}

def LargeSide (D : List Site) (K : Board) (p : Hop) :=
  K (src p) ∧ K (dst p) ∧ ∃ x, K x ∧ ¬hit p x ∧
    (D.filter color).length ≤ (componentOff D p x).length

def Bounded (D : List Site) (K : Board) (tag : Site → I) :=
  ∀ i, ∃ p, LargeSide D K p ∧ ∀ x, K x → AccessGate (disk D) K tag i x → hit p x

theorem notAllSame {L : List Site} (nd : D.Nodup) (bal : Balanced D)
    (u : Reach (disk D) s) (k : L.Nodup) (h : L ⊆ D)
    (v : (D.filter color).length < L.length) (x : Site) : ∃ y ∈ L, s y ≠ s x := by
  by_contra no
  have m := halfSize bal
  obtain ⟨_,r⟩ := u
  have eq := r.count nd
  have f : Uniform L (s x) s := fun y i => by by_contra q;exact no ⟨y,i,q⟩
  obtain ⟨W,g⟩ := pullList k h
  have t := g.length_eq
  rw [List.length_append] at t
  rw [(g.filter s).length_eq,List.filter_append,List.length_append,(uniformCount _ _ _).mp f] at eq
  have := List.length_filter_le s W
  split at eq <;> omega

theorem otherGate (nd : D.Nodup) (bal : Balanced D) (a : In K (disk D)) (k : rich K)
    (z : Labels (disk D) K tag) (r : Reach (disk D) s) (h : blank K s)
    (j : LargeSide D K p) : ∃ v : Visit (disk D) K tag s, ¬ hit p v.gate := by
  obtain ⟨m,n,x,i,_,d⟩ := j
  have q := a _ m
  have t := a _ n
  have perm := removeEnds q t
  let L := src p :: dst p :: componentOff D p x
  have sub : L.Sublist (src p :: dst p :: remainder D p) :=
    (List.filter_sublist (p:=inPart D p x) (l:=remainder D p)).cons_cons _ |>.cons_cons _
  obtain ⟨y,v,f⟩ := notAllSame nd bal r ((nd.perm perm).sublist sub)
    (fun _ h => perm.mem_iff.mpr (sub.subset h)) (by simp only [L,List.length_cons];omega) x
  have o : ¬K y := fun u => f (h y u x i)
  have c : y ∈ componentOff D p x := by
    rcases List.mem_cons.mp v with e|e
    · exact False.elim (o (e.symm ▸ m))
    exact (List.mem_cons.mp e).resolve_left (fun e => o (e.symm ▸ n))
  have path := inPart_iff.mp (List.mem_filter.mp c).2
  have g := (remainIff nd q t).mp (List.mem_filter.mp c).1
  by_contra no
  suffices ¬supplied (disk D) K tag s (s x) y by exact this ⟨g.1,o,_,_,.nil _ _,f⟩
  clear v f o c g
  induction path with
  | start => exact fun w => w.2.1 i
  | @extend e _ j _ l ih =>
    intro w
    have w' : supplied (disk D) K tag s (s x) (src (rev e)) := w
    by_cases y : K (dst (rev e))
    · obtain ⟨v,eq⟩ := into k a (fun _ o => h _ o _ i) w' y
      exact no ⟨v,by rw [eq,revDst];exact fun f => l _ f (.inl rfl)⟩
    exact ih (by simpa using forward z w' (by simpa using j) y)

theorem escape (nd : D.Nodup) (bal : Balanced D) (a : In K (disk D)) (k : rich K)
    (z : Labels (disk D) K tag) (g : Bounded D K tag) : Escape (disk D) K tag := by
  intro s r h i
  obtain ⟨p,m,n⟩ := g i
  obtain ⟨v,j⟩ := otherGate nd bal a k z r h m
  refine ⟨v,?_⟩
  intro w t e
  have y := w.touches h
  rw [t] at y
  exact j (e ▸ n _ w.mem y)

theorem extendMotion (nd : D.Nodup) (bal : Balanced D) (a : In K (disk D)) (k : rich K)
    (z : Labels (disk D) K tag) (g : Bounded D K tag)
    {L : Bits → Motion (disk D)} (h : OnMixed (disk D) K L) :
    Carries (disk D) (detector (disk D)) (extend K tag L) :=
  transport k h (escape nd bal a k z g) z
#print axioms extendMotion
end Torque.Outer
