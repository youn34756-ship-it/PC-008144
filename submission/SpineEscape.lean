import SpineScope
namespace Torque.Spine
open Prune
variable {D E F : List Site} {o w x y z : Site} {p q r t : Hop}
variable {a b c f g : Site} {P : Site → Prop}
variable {base : Patch.Faces}
open PairMoves

open Outer
variable {K : Board} {s : Bits}

theorem classified (d : Passed D) (cn : Connected (disk D)) (nt : NontrivialBase (disk D))
    (i : x ∈ D) (j : ¬Hub D x) : ∃ q y, profile D x q y := by
  obtain ⟨v,k⟩ := centreExists d nt
  let P := fun z => Hub D z ∨ ∃ q y, profile D z q y
  have step (p) (a : src p ∈ D) (b : dst p ∈ D) (m : P (src p)) : P (dst p) := by
    by_cases n : Hub D (dst p)
    · exact .inl n
    right
    by_cases h : Hub D (src p)
    · exact screened d cn nt h b n
    have eq := labels d p a b h n
    have r : profile D (src p) = profile D (dst p) := by
      rw [← (hasProfile D (src p)).choose_spec,← (hasProfile D (dst p)).choose_spec]
      exact congrArg (profile D) eq
    rw [← r]
    exact m.resolve_left h
  exact (cn P step v k.1.1 (.inl ⟨_,k,.inl rfl⟩) x i).resolve_left j

theorem gateInside (d : Passed D) (k : rich K) (a : In K (disk D))
    (z : Labels (disk D) K (tag D)) (u : Reach (disk D) s) (h : blank K s)
    (g : Guard D p x) (inc : In (Hub D) K) :
    ∃ v : Visit (disk D) K (tag D) s, v.gate ∈ componentOff D p x := by
  have m := g.2.2
  have e := m.base d.nd
  obtain ⟨_,b,_,_,t⟩ := holding d (g.1.core d) (g.2.1.core d) m
  have i := inc x ⟨_,b,t⟩
  have j : src p ∉ componentOff D p x :=
    fun v => (m.member d.nd v).2 (.inl rfl)
  obtain ⟨y,r,f⟩ := notAllSame d.nd d.bal u (List.nodup_cons.mpr ⟨j,m.nd d.nd⟩)
    (List.cons_subset.mpr ⟨m.a,fun _ v => (m.member d.nd v).1⟩)
    (by rw [List.length_cons];exact Nat.lt_succ_of_le m.big) x
  have o : ¬K y := fun v => f (h y v x i)
  have w := (List.mem_cons.mp r).resolve_left (fun l => o (l.symm ▸ inc _ g.1))
  by_contra no
  let P := fun z => ¬supplied (disk D) K (tag D) s (s x) z
  suffices P y from this ⟨(m.member d.nd w).1,o,_,_,.nil _ _,f⟩
  apply m.connected d.nd P _ x e (fun q => q.2.1 i) y w
  intro q c _ prev v
  have v' : supplied (disk D) K (tag D) s (s x) (src (rev q)) := v
  by_cases l : K (dst (rev q))
  · obtain ⟨v,eq⟩ := into k a (fun _ o => h _ o _ i) v' l
    exact no ⟨v,by rw [eq,revDst];exact c⟩
  exact prev (by simpa using forward z v' (by simpa using (m.member d.nd c).1) l)

theorem escapeHub (d : Passed D) (cn : Connected (disk D)) (nt : NontrivialBase (disk D))
    (k : rich K) (a : In K (disk D)) (inc : In (Hub D) K) : Escape (disk D) K (tag D) := by
  have z : Labels (disk D) K (tag D) :=
    fun p i j n m => labels d p i j (fun h => n (inc _ h)) (fun h => m (inc _ h))
  intro s r h i
  by_cases l : ∃ q x, profile D i q x
  · obtain ⟨q,x,g,n⟩ := l
    obtain ⟨v,j⟩ := gateInside d k a z r h g inc
    refine ⟨v,?_⟩
    intro w t e
    obtain ⟨p,⟨b,o,u⟩,f⟩ := w.touches h
    have eq : profile D i = profile D (src p) := by
      rw [← t,← u];exact (hasProfile D _).choose_spec
    have y : profile D (src p) q x := eq ▸ (show profile D i q x from ⟨g,n⟩)
    rw [← e,← f] at j
    exact y.2 (g.2.2.step d.nd j b
      (fun a => o (inc _ (a.elim (fun e => e ▸ g.1) (fun e => e ▸ g.2.1))))
        (nearSwap ⟨p,rfl,rfl⟩))
  obtain ⟨f,c⟩ := centreExists d nt
  obtain ⟨_,_,g,_⟩ := guardAt d cn (show Hub D f from ⟨_,c,.inl rfl⟩)
  obtain ⟨v,_⟩ := gateInside d k a z r h g inc
  refine ⟨v,?_⟩
  intro w t _
  obtain ⟨p,⟨b,o,u⟩,_⟩ := w.touches h
  have eq : profile D i = profile D (src p) := by
    rw [← t,← u];exact (hasProfile D _).choose_spec
  exact l (by rw [eq];exact classified d cn nt b (fun h => o (inc _ h)))
#print axioms escapeHub
end Torque.Spine
