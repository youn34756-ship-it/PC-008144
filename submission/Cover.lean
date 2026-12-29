import Enclose
namespace Torque
variable {D : List Site} {v : Site} {p : Hop}

def vertexOf (w v : Site) := v = w ∨ v = (w.1+1,w.2) ∨
  v = (w.1,w.2+1) ∨ v = (w.1+1,w.2+1)

theorem Clear.hasNext (z : Clear D) (h : Full D v) : NeighbourFace D v := by
  by_contra no
  have rule (u : Site) (m : vertexOf v u) :
      ∃ a b, vertexOf v a ∧ vertexOf v b ∧
        ∀ q, src q = u → dst q ∈ D → dst q = a ∨ dst q = b := by
    have any (r : Hop) (i : src r = u) (j : dualL r = v)
        :
        ∀ q, src q = u → dst q ∈ D → dst q = dst r ∨ dst q = dst (leftArm r) :=
      fun q e a => z.corner (p:=r) (by rwa [j]) (by rwa [j]) (e.trans i.symm) a
    obtain ⟨x,y⟩ := v
    rcases m with rfl|rfl|rfl|rfl
    · refine ⟨dst ⟨x,y,.east⟩,dst (leftArm ⟨x,y,.east⟩),?_,?_,?_⟩
      case refine_3 => apply any <;> simp [src,dualL]
      all_goals simp [vertexOf,dst,leftArm,dx,dy]
    · refine ⟨dst ⟨x+1,y,.north⟩,dst (leftArm ⟨x+1,y,.north⟩),?_,?_,?_⟩
      case refine_3 => apply any <;> simp [src,dualL]
      all_goals simp [vertexOf,dst,leftArm,dx,dy,← sub_eq_add_neg]
    · refine ⟨dst ⟨x,y+1,.south⟩,dst (leftArm ⟨x,y+1,.south⟩),?_,?_,?_⟩
      case refine_3 => apply any <;> simp [src,dualL]
      all_goals simp [vertexOf,dst,leftArm,dx,dy,← sub_eq_add_neg]
    · refine ⟨dst ⟨x+1,y+1,.west⟩,dst (leftArm ⟨x+1,y+1,.west⟩),?_,?_,?_⟩
      case refine_3 => apply any <;> simp [src,dualL]
      all_goals simp [vertexOf,dst,leftArm,dx,dy,← sub_eq_add_neg]
  have closed (q : Hop) (_ : src q ∈ D) (k : dst q ∈ D) (m : vertexOf v (src q)) :
      vertexOf v (dst q) := by
    obtain ⟨a,b,l,r,g⟩ := rule _ m
    rcases g q rfl k with e|e
    · rwa [e]
    rwa [e]
  obtain ⟨o,p,q,r,f⟩ := z.nt
  obtain ⟨a,b,_,_,g⟩ := rule o (z.conn (vertexOf v) closed _ h.1 (.inl rfl) _ f.a.start)
  have x := g p f.a.root f.a.tip
  have y := g q f.b.root f.b.tip
  have w := g r f.c.root f.c.tip
  have j := f.ab
  have k := f.bc
  have t := f.ca
  grind
#print axioms Clear.hasNext

theorem bothEnds (p : Hop) :
    vertexOf (dualL p) (src p) ∧ vertexOf (dualL p) (dst p) := by
  obtain ⟨x,y,d⟩ := p
  cases d <;> simp [vertexOf,dualL,src,dst,dx,dy,← sub_eq_add_neg]

theorem sidesTouch (p : Hop) :
    (vertexOf (dualL p) (src p) ∧ vertexOf (dualR p) (src p)) ∧
    (vertexOf (dualL p) (dst p) ∧ vertexOf (dualR p) (dst p)) :=
  ⟨⟨(bothEnds p).1,by simpa [dualR] using (bothEnds (rev p)).2⟩,
    (bothEnds p).2,(bothEnds (rev p)).1⟩

theorem Clear.faceWindow (z : Clear D) (h : Full D v) :
    ∃ w, WindowAt D w ∧ vertexOf v w := by
  obtain ⟨q,i,j,a⟩ := z.hasNext h
  obtain ⟨b,c⟩ := sidesTouch q
  rcases z.nn.adjacentFaces z.nd z.solid i j with e|e
  · exact ⟨_,e,a.elim (fun t => t ▸ b.1) (fun t => t ▸ b.2)⟩
  exact ⟨_,e,a.elim (fun t => t ▸ c.1) (fun t => t ▸ c.2)⟩

def InWindow (w u : Site) :=
  w.1-1 ≤ u.1 ∧ u.1 ≤ w.1+1 ∧ w.2-1 ≤ u.2 ∧ u.2 ≤ w.2+1

theorem together {u w : Site} (a : vertexOf v w) (b : vertexOf v u) : InWindow w u := by
  simp only [vertexOf,Prod.ext_iff] at a b
  unfold InWindow
  omega

theorem Clear.edgeWindow (z : Clear D) (i : src p ∈ D) (j : dst p ∈ D) :
    ∃ w, WindowAt D w ∧ InWindow w (src p) ∧ InWindow w (dst p) := by
  obtain ⟨⟨a,b⟩,c,d⟩ := sidesTouch p
  rcases z.hasFace i j with k|k
  · obtain ⟨w,m,n⟩ := z.faceWindow k
    exact ⟨w,m,together n a,together n c⟩
  obtain ⟨w,m,n⟩ := z.faceWindow k
  exact ⟨w,m,together n b,together n d⟩

theorem Clear.siteWindow (z : Clear D) (m : v ∈ D) :
    ∃ w, WindowAt D w ∧ InWindow w v := by
  obtain ⟨x,i,n,_⟩ := z.nt.outside v v v
  obtain ⟨q,a,_⟩ := firstArm z.conn m i n
  obtain ⟨w,h,j,_⟩ := z.edgeWindow (p:=q) (by rwa [a.root]) a.tip
  exact ⟨w,h,a.root ▸ j⟩
#print axioms Clear.faceWindow
#print axioms Clear.edgeWindow
#print axioms Clear.siteWindow
end Torque
