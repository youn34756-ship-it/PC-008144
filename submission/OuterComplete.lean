import OuterCapacity
namespace Torque.Mask
open PairMoves
variable {D : List Site} {a v : Site} {s : Bits} {p q r t : Hop} {i : Bool}

structure ClusterData (D : List Site) (a : Site) where
  root : MainWindow D a
  covered : CoveredEdges D a
  tag : Site → Site
  labels : Outer.Labels (disk D) (cluster D a) tag
  bound : Outer.Bounded D (cluster D a) tag

def CoversFaces (D : List Site) (a : Site) :=
  ∀ {q r t p}, Box q r t p → src q ∈ D → dst q ∈ D → src t ∈ D → dst t ∈ D →
    ∃ v, Chain D a v ∧ src q ∈ nine v ∧ dst q ∈ nine v ∧ src t ∈ nine v ∧ dst t ∈ nine v

theorem ClusterData.rich (x : ClusterData D a) : Outer.rich (cluster D a) := by
  intro i j
  obtain ⟨z,k,m,n,_⟩ := spare a i j i
  exact ⟨z,⟨a,.start x.root,k⟩,m,n⟩

noncomputable def ClusterData.field (x : ClusterData D a) :=
  Outer.extend (cluster D a) x.tag (commonValue D a)

theorem ClusterData.carry (x : ClusterData D a) (nd : D.Nodup)
    (cn : Connected (disk D)) (bal : Balanced D) :
    Carries (disk D) (detector (disk D)) x.field :=
  Outer.extendMotion nd bal (fun _ m => clusterSub m) x.rich x.labels x.bound
    (fun u v m n => commonCarry nd cn bal x.covered u v m n)

theorem ClusterData.constant (x : ClusterData D a) (nd : D.Nodup)
    (cn : Connected (disk D)) (bal : Balanced D)
    (u : Reach (disk D) s) (m : Mixed (cluster D a) s) :
    commonValue D a s = x.field color := by
  have k := sameSection (x.carry nd cn bal) u
  unfold field at k
  rw [Outer.extend,ite_eq_left m] at k
  exact k

theorem ClusterData.power (x : ClusterData D a) (nd : D.Nodup)
    (cn : Connected (disk D)) (bal : Balanced D) (u : Reach (disk D) s)
    (j : Chain D a v) (b : Box q r t p) (h : Route (disk (nine v)) s s (around i q r t p)) :
    Multiple (x.field color) (path (detector (disk D)) s (around i q r t p)) := by
  have d : Mixed (cluster D a) s := by
    have f {e} (k : live (disk (nine v)) s e) : Mixed (cluster D a) s :=
      (mixedEdge k ⟨v,j,k.1⟩ ⟨v,j,k.2.1⟩).1
    cases i
    · exact f (cutRoute (show Route _ _ _ [r,t,p,rev q] from h)).1
    exact f (cutRoute (show Route _ _ _ [p,t,r,rev q] from h)).1
  rw [commonTurn nd cn bal u j b h,x.constant nd cn bal u d]
  unfold signed
  split
  · exact ⟨1,by simp⟩
  exact ⟨-1,by simp⟩

theorem ClusterData.rims (x : ClusterData D a) (nd : D.Nodup)
    (cn : Connected (disk D)) (bal : Balanced D) (c : CoversFaces D a) :
    RimCyclic (disk D) (detector (disk D)) (x.field color) := by
  intro s q r t p h b v
  constructor
  · intro f
    obtain ⟨l,k⟩ := boxInside b (Or.inl f)
    obtain ⟨w,j,o,y,g,d⟩ := c b v.1 v.2.1 l k
    have u := (boxSites (P:=disk (nine w)) b o y g d).1
    exact x.power (i:=false) nd cn bal h j b (localize (rimRoute s b v f) u)
  intro f
  obtain ⟨l,k⟩ := boxInside b (Or.inr f)
  obtain ⟨w,j,o,y,g,d⟩ := c b v.1 v.2.1 l k
  have u := (boxSites (P:=disk (nine w)) b o y g d).2
  exact x.power (i:=true) nd cn bal h j b (localize (holeRoute s b v f) u)

theorem ClusterData.criterion (x : ClusterData D a) (nd : D.Nodup)
    (cn : Connected (disk D)) (bal : Balanced D) (solid : Solid D)
    (nt : NontrivialBase (disk D)) (c : CoversFaces D a) :
    Complete nd ↔ ¬ Obstructed D := by
  refine ⟨fun h o => o.fails nd bal cn h,?_⟩
  intro no
  have d : Prune.Passed D := ⟨nd,solid,bal,no⟩
  have b := d.buildAll cn ⟨_,nineSub x.root.1 (mem a (by decide : 0<9))⟩
  exact b.cyclic nd bal cn nt _ (center_of_transport (x.carry nd cn bal)) (x.rims nd cn bal c)
#print axioms ClusterData.criterion
end Torque.Mask
