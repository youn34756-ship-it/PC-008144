import Incident
namespace Torque
variable {D : List Site} {a b w v : Site}

/-- The centres of two windows lie on a common unit face. -/
def Overlap (D : List Site) (a b : Site) :=
  ∃ f, Full D f ∧ vertexOf f a ∧ vertexOf f b

def WindowConnected (D : List Site) :=
  ∀ U : Site → Prop,
    (∀ a b, WindowAt D a → WindowAt D b → Overlap D a b → U a → U b) →
    ∀ a, WindowAt D a → U a → ∀ b, WindowAt D b → U b

theorem Clear.windowConnected (z : Clear D) : WindowConnected D := by
  intro U link a i h b j
  let P := fun f => ∃ v, WindowAt D v ∧ vertexOf f v ∧ U v
  have pair (f g v : Site) (x : Full D f) (y : Full D g) (k : WindowAt D v)
      (e : vertexOf f v) (r : vertexOf g v) : P f ↔ P g := by
    constructor
    · rintro ⟨t,m,q,l⟩
      exact ⟨_,k,r,link t v m k ⟨_,x,q,e⟩ l⟩
    rintro ⟨t,m,q,l⟩
    exact ⟨_,k,e,link t v m k ⟨_,y,q,r⟩ l⟩
  have rel : FaceLinked D P := by
    intro q f g
    obtain ⟨⟨u,v⟩,s,t⟩ := sidesTouch q
    rcases z.nn.adjacentFaces z.nd z.solid f g with k|k
    · exact pair _ _ _ f g k u v
    exact pair _ _ _ f g k s t
  have start : P a := ⟨a,i,.inl rfl,h⟩
  obtain ⟨v,k,e,r⟩ := z.faceConnected rel i.1 j.1 start
  exact link v b k j ⟨_,j.1,e,.inl rfl⟩ r

theorem WindowAt.includes (m : WindowAt D w) (i : InWindow w v) : v ∈ D :=
  m.covers i.1 i.2.1 i.2.2.1 i.2.2.2

theorem WindowAt.insideFace (m : WindowAt D w) (h : vertexOf v w) : Full D v := by
  obtain ⟨i,j,k,l⟩ := m
  rcases incidentCases h with rfl|rfl|rfl|rfl
  · exact i
  · exact j
  · exact l
  exact k

theorem Clear.windows (z : Clear D) :
    WindowConnected D ∧
    (∀ v ∈ D, ∃ w, WindowAt D w ∧ InWindow w v) ∧
    (∀ p, src p ∈ D → dst p ∈ D → ∃ w, WindowAt D w ∧ InWindow w (src p) ∧ InWindow w (dst p)) ∧
    (∀ f, Full D f → ∃ w, WindowAt D w ∧ ∀ v, vertexOf f v → InWindow w v) := by
  refine ⟨z.windowConnected,fun _ => z.siteWindow,fun _ => z.edgeWindow,?_⟩
  intro f h
  obtain ⟨w,m,i⟩ := z.faceWindow h
  exact ⟨w,m,fun _ => together i⟩
#print axioms Clear.windows
end Torque
