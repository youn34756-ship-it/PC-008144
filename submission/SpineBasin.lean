import SpineBoundary
namespace Torque.Spine
open Prune
variable {D E F : List Site} {o w x y z : Site} {p q r t : Hop}

variable {a b c f g : Site} {P : Site → Prop}
open scoped Classical
inductive Via (D : List Site) (p : Hop) (x f : Site) : Site → Prop where
  | seed {z : Site} : z ∈ componentOff D p x → Via D p x f z
  | more {y z : Site} : Via D p x f y → z ∈ D → ¬vertexOf f z → adjacentTo y z → Via D p x f z

noncomputable def basin (D : List Site) (p : Hop) (x f : Site) :=
  D.filter fun v => decide (Via D p x f v)

theorem inBasin (d : Passed D) (h : Half D p x) :
    y ∈ basin D p x f ↔ Via D p x f y := by
  simp only [basin,List.mem_filter,decide_eq_true_eq,and_iff_right_iff_imp]
  intro v
  cases v with
  | seed j => exact (h.member d.nd j).1
  | more _ i _ _ => exact i

theorem viaConn (d : Passed D) (h : Half D p x) :
    Connected (Via D p x f) := by
  apply connIff.mpr
  intro P r a m b n
  have k : ConstantEdges (disk (componentOff D p x)) P := fun _ _ i j =>
    r (.seed i) (.seed j)
  have t (v) (u : Via D p x f v) : P x ↔ P v := by
    induction u with
    | seed j => exact connIff.mp (h.connected d.nd) P k x (h.base d.nd) _ j
    | more a b c e ih => exact ih.trans (r a (.more a b c e) e)
  exact (t _ m).symm.trans (t _ n)

theorem hasReserve (d : Passed D) (h : Half D p x) (n : ¬Meets D p x f) :
    PairMoves.Zone (disk D) (basin D p x f) ∧
      (D.filter color).length ≤ (basin D p x f).length ∧
      ∀ v, vertexOf f v → v ∉ basin D p x f := by
  have e : disk (basin D p x f) = Via D p x f :=
    funext fun _ => propext (inBasin d h)
  refine ⟨⟨d.nd.filter _,by rw [e];exact viaConn d h,fun _ m => (List.mem_filter.mp m).1⟩,
    h.big.trans (List.Nodup.length_le_of_subset (h.nd d.nd)
      (fun _ i => (inBasin d h).mpr (.seed i))),?_⟩
  intro v j m
  cases (inBasin d h).mp m with
  | seed i => exact n ⟨_,j,i⟩
  | more _ _ k _ => exact k j

theorem share (p : Hop) (f : Site) (i : dualL p ≠ f) (j : dualR p ≠ f) :
    ∃ v, vertexOf (dualL p) v ∧ vertexOf (dualR p) v ∧ ¬vertexOf f v := by
  by_cases a : vertexOf f (src p)
  · refine ⟨_,(sidesTouch p).2.1,(sidesTouch p).2.2,?_⟩
    obtain ⟨u,v,d⟩ := p
    cases d <;> simp only [vertexOf,src,dst,dualR,dualL,rev,opp,dx,dy,Ne,Prod.ext_iff] at * <;> omega
  exact ⟨_,(sidesTouch p).1.1,(sidesTouch p).1.2,a⟩

theorem spreadFace (h : Full D g) (n : g ≠ f)
    (a : vertexOf g y) (b : Via D p x f y)
    (j : vertexOf g z) (k : ¬vertexOf f z) : Via D p x f z := by
  have r := square h
  have e : ¬vertexOf f g ∨ ¬vertexOf f (g.1+1,g.2+1) := by
    by_contra! t
    simp only [vertexOf,Ne,Prod.ext_iff] at n t
    omega
  have l : ¬vertexOf f (g.1+1,g.2) ∨ ¬vertexOf f (g.1,g.2+1) := by
    by_contra! t
    simp only [vertexOf,Ne,Prod.ext_iff] at n t
    omega
  have v := nearSwap r.ab
  have w := nearSwap r.bc
  have u := nearSwap r.cd
  have t := nearSwap r.da
  rcases a with rfl|rfl|rfl|rfl <;> rcases j with rfl|rfl|rfl|rfl <;>
    first | exact b | exact .more b r.one k v | exact .more b r.one k r.da |
      exact .more b r.two k r.ab | exact .more b r.two k w |
      exact .more b r.three k r.bc | exact .more b r.three k u |
      exact .more b r.four k r.cd | exact .more b r.four k t | skip
  · exact l.elim (fun m => .more (.more b r.two m r.ab) r.three k r.bc)
      (fun m => .more (.more b r.four m t) r.three k u)
  · exact e.elim (fun m => .more (.more b r.one m v) r.four k t)
      (fun m => .more (.more b r.three m r.bc) r.four k r.cd)
  · exact e.elim (fun m => .more (.more b r.one m r.da) r.two k r.ab)
      (fun m => .more (.more b r.three m u) r.two k w)
  exact l.elim (fun m => .more (.more b r.two m w) r.one k v)
    (fun m => .more (.more b r.four m r.cd) r.one k r.da)
#print axioms spreadFace
end Torque.Spine
