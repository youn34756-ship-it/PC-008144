import MaskCluster
namespace Torque.Mask
open PairMoves
variable {D : List Site} {a v : Site} {s : Bits} {p q r t : Hop}

def CoveredEdges (D : List Site) (a : Site) :=
  ∀ p, cluster D a (src p) → cluster D a (dst p) →
    ∃ v, Chain D a v ∧ src p ∈ nine v ∧ dst p ∈ nine v

theorem clusterWitness (s : Bits) (m : Mixed (cluster D a) s) :
    ∃ v, Chain D a v ∧ Mixed (disk (nine v)) s := by
  obtain ⟨v,i,j,_⟩ := holdsOff a m m (fun _ _ _ => rfl)
  exact ⟨v,i,j⟩

open scoped Classical in
noncomputable def commonValue (D : List Site) (a : Site) (s : Bits) : Motion (disk D) :=
  if h : Mixed (cluster D a) s then
    value (detector (disk D)) s (clusterWitness s h).choose else 0

theorem commonEq (nd : D.Nodup) (cn : Connected (disk D)) (bal : Balanced D)
    (u : Reach (disk D) s) (z : Chain D a v) (n : Mixed (disk (nine v)) s) :
    commonValue D a s = value (detector (disk D)) s v := by
  obtain ⟨⟨x,i,j⟩,y,k,l⟩ := n
  have h : Mixed (cluster D a) s := ⟨⟨x,⟨v,z,i⟩,j⟩,y,⟨v,z,k⟩,l⟩
  rw [commonValue,dite_eq_left h]
  obtain ⟨t,r⟩ := (clusterWitness s h).choose_spec
  exact (z.rev.concat t).agree nd cn bal u ⟨r,⟨x,i,j⟩,y,k,l⟩

theorem commonCarry (nd : D.Nodup) (cn : Connected (disk D)) (bal : Balanced D)
    (e : CoveredEdges D a) (u : Reach (disk D) s) (h : live (disk D) s p)
    (m : Mixed (cluster D a) s) (n : Mixed (cluster D a) (step s p)) :
    Core.Carries (detector (disk D) s p) (commonValue D a s) (commonValue D a (step s p)) := by
  have ex : ∃ v, Chain D a v ∧ Mixed (disk (nine v)) s ∧ Mixed (disk (nine v)) (step s p) := by
    by_cases i : cluster D a (src p)
    · by_cases j : cluster D a (dst p)
      · obtain ⟨v,l,r,t⟩ := e p i j
        exact ⟨v,l,mixedEdge h r t⟩
      apply holdsOff (src p) m n
      intro x k ne
      have f : dst p ≠ x := fun l => j (l.symm ▸ k)
      simp [step,hit,ne.symm,f]
    apply holdsOff (dst p) m n
    intro x k ne
    have f : src p ≠ x := fun l => i (l.symm ▸ k)
    simp [step,hit,ne.symm,f]
  obtain ⟨v,j,x,y⟩ := ex
  rw [commonEq nd cn bal u j x,commonEq nd cn bal ((Route.single h).reach.mp u) j y]
  exact (j.last.law nd cn bal).cross j.last.1 u h x y

theorem commonTurn (nd : D.Nodup) (cn : Connected (disk D)) (bal : Balanced D)
    (u : Reach (disk D) s) (j : Chain D a v) {i : Bool}
    (b : Box q r t p) (h : Route (disk (nine v)) s s (around i q r t p)) :
    path (detector (disk D)) s (around i q r t p) = signed q t i (commonValue D a s) := by
  have d : Mixed (disk (nine v)) s := by
    cases i
    · have y := (cutRoute (show Route _ _ _ [r,t,p,rev q] from h)).1
      exact (mixedEdge y y.1 y.2.1).1
    have y := (cutRoute (show Route _ _ _ [p,t,r,rev q] from h)).1
    exact (mixedEdge y y.1 y.2.1).1
  rw [commonEq nd cn bal u j d]
  exact (j.last.law nd cn bal).turn u b h
#print axioms commonCarry
#print axioms commonTurn
end Torque.Mask
