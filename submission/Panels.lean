import Interior
namespace Torque
variable {B : Board} {I : Type} {D : List Site}

/-- For a cover by genuine boards we need internal paths only for
edge transport and for the four-step return. -/
structure Panels (B : Board) (I : Type) where
  part : I → Board
  edge : ∀ p, B (src p) → B (dst p) → ∃ i, part i (src p) ∧ part i (dst p)
  face : ∀ {q r t p}, Box q r t p → B (src q) → B (dst q) → B (src t) → B (dst t) →
    ∃ i, part i (src q) ∧ part i (dst q) ∧ part i (src t) ∧ part i (dst t)
  loop : Bits → I → Motion B
  dist : I → I → Nat
  edgeLaw : ∀ {s p i}, Reach B s → live B s p → part i (src p) → part i (dst p) →
    Core.Carries (detector B s p) (loop s i) (loop (step s p) i)
  returnLaw : ∀ {s l i}, Reach B s → Mixed (part i) s → Route B s s l →
    OnPanel (part i) l → l.length = 4 → Multiple (loop s i) (path (detector B) s l)
  adjacent : ∀ s i j, Reach B s → Mixed (part i) s → Mixed (part j) s → dist i j ≤ 1 →
    ∃ g t, Core.Carries g (loop s i) t ∧ Core.Carries g (loop s j) t
  between : ∀ s i j, Reach B s → Mixed (part i) s → Mixed (part j) s → 1 < dist i j →
    ∃ r k g, Reach B r ∧ Mixed (part i) r ∧ Mixed (part k) r ∧ Mixed (part j) r ∧
      dist i k < dist i j ∧ dist k j < dist i j ∧
      Core.Carries g (loop s i) (loop r i) ∧ Core.Carries g (loop s j) (loop r j)

def Panels.atlas (a : Panels B I) (nt : NontrivialBase B) : Atlas B I where
  on s i := Reach B s ∧ Mixed (a.part i) s
  loop := a.loop
  dist := a.dist
  states := by
    intro s u
    obtain ⟨p,v⟩ := canMove nt u
    obtain ⟨i,x,y⟩ := a.edge p v.1 v.2.1
    exact ⟨i,u,(mixedEdge v x y).1⟩
  near := fun s i j h k => a.adjacent s i j h.1 h.2 k.2
  bridge := by
    intro s i j h k m
    obtain ⟨r,c,g,v,l,y,b,w⟩ := a.between s i j h.1 h.2 k.2 m
    exact ⟨r,c,g,⟨v,l⟩,⟨v,y⟩,⟨v,b⟩,w⟩
  transfer := by
    intro s u p v
    obtain ⟨i,x,y⟩ := a.edge p v.1 v.2.1
    obtain ⟨l,r⟩ := mixedEdge v x y
    exact ⟨i,i,⟨u,l⟩,⟨(Route.single v).reach.mp u,r⟩,a.edgeLaw u v x y⟩
  rim := by
    intro s q r t p u b v
    have obtainFace := a.face b v.1 v.2.1
    constructor
    · intro d
      obtain ⟨l,h⟩ := boxInside b (Or.inl d)
      obtain ⟨i,x,y,j,k⟩ := obtainFace l h
      have m := (mixedEdge v x y).1
      exact ⟨i,⟨u,m⟩,a.returnLaw u m (rimRoute _ b v d) (boxSites b x y j k).1 rfl⟩
    · intro d
      obtain ⟨l,h⟩ := boxInside b (Or.inr d)
      obtain ⟨i,x,y,j,k⟩ := obtainFace l h
      have m := (mixedEdge v x y).1
      exact ⟨i,⟨u,m⟩,a.returnLaw u m (holeRoute _ b v d) (boxSites b x y j k).2 rfl⟩

theorem Panels.complete (a : Panels (disk D) I) (build : Assembly D)
    (nd : D.Nodup) (bal : Balanced D) (conn : Connected (disk D))
    (nt : NontrivialBase (disk D)) : Complete nd :=
  (a.atlas nt).complete build nd bal conn nt

#print axioms Panels.complete
end Torque
