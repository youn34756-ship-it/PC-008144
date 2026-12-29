import GridGeometry
namespace Torque.Geometry
noncomputable section
open Set Metric
variable {D : List Site}
def inner (z : ℂ) : Ball :=
  ⟨Homeomorph.unitBall z,ball_subset_closedBall (Homeomorph.unitBall z).property⟩
theorem innerCont : Continuous inner :=
  (continuous_subtype_val.comp Homeomorph.unitBall.continuous).subtype_mk _
theorem innerInj : Function.Injective inner := by
  intro x y h
  exact Homeomorph.unitBall.injective (Subtype.ext (congrArg (fun b : Ball => (b : ℂ)) h))
theorem innerDense : DenseRange inner := by
  intro z
  apply closure_subtype.mpr
  have k : ball (0:ℂ) 1 ⊆ Subtype.val '' range inner := by
    intro p hp
    obtain ⟨q,hq⟩ := Homeomorph.unitBall.surjective (⟨p,hp⟩ : ball (0:ℂ) 1)
    exact ⟨inner q,mem_range_self _,congrArg Subtype.val hq⟩
  apply closure_mono k
  rw [closure_ball _ one_ne_zero]
  exact z.property

/-- A closed topological disk has a connected dense subspace missing
the whole countable set of lattice vertices. -/
theorem densePiece (h : Disk D) : ∃ T : Set Plane, T ⊆ region D ∧
    region D ⊆ closure T ∧ IsPreconnected T ∧ Disjoint T (range vertex) := by
  obtain ⟨e⟩ := h
  let g := e ∘ inner
  have gc : Continuous g := e.continuous.comp innerCont
  have gd : DenseRange g := e.surjective.denseRange.comp innerDense e.continuous
  let f : ℂ → Plane := Subtype.val ∘ g
  have fc : Continuous f := continuous_subtype_val.comp gc
  have fi : Function.Injective f :=
    Subtype.val_injective.comp (e.injective.comp innerInj)
  let A := f ⁻¹' range vertex
  have count : A.Countable := (countable_range vertex).preimage fi
  have r : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex];norm_num
  have conn := (count.isConnected_compl_of_one_lt_rank r).isPreconnected
  refine ⟨f '' Aᶜ,?_,?_,conn.image f fc.continuousOn,?_⟩
  · rintro _ ⟨z,_,rfl⟩
    exact (g z).property
  · intro p hp
    have a := gd.dense_image gc (count.dense_compl ℝ) (⟨p,hp⟩ : region D)
    rw [show f = Subtype.val ∘ g by rfl,image_comp]
    exact closure_subtype.mp a
  · apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ hx'
    exact hx hx'

theorem occupied (h : Disk D) : Connected (disk D) := by
  classical
  intro U step s a u t b
  change s ∈ D at a
  change t ∈ D at b
  by_contra v
  obtain ⟨T,sub,dense,c,avoid⟩ := densePiece h
  let A := D.filter (fun x => decide (U x))
  let B := D.filter (fun x => decide (¬ U x))
  have cover : T ⊆ region A ∪ region B := by
    intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp (sub hz)
    obtain ⟨j,k⟩ := mem_iUnion.mp hi
    by_cases g : U i
    · exact .inl (cells (D:=A) (by simp [A,j,g]) k)
    · exact .inr (cells (D:=B) (by simp [B,j,g]) k)
  have meet {L M : List Site} (p : T ⊆ region L ∪ region M)
      {o : Site} (i : o ∈ D) (m : o ∉ M) : (T ∩ region L).Nonempty := by
    by_contra no
    have subset : T ⊆ region M := fun z hz =>
      (p hz).resolve_left fun g => no ⟨z,hz,g⟩
    have q := (closed M).closure_subset (closure_mono subset (dense (cells i (atMid o))))
    obtain ⟨x,hx⟩ := mem_iUnion.mp q
    obtain ⟨y,hy⟩ := mem_iUnion.mp hx
    exact m ((atMidUnique hy).symm ▸ y)
  obtain ⟨z,hz,l,r⟩ := isPreconnected_closed_iff.mp c _ _ (closed A) (closed B)
    cover (meet cover a (by simp [B,u]))
    (meet (by rw [union_comm];exact cover) b (by simp [A,v]))
  obtain ⟨x,k⟩ := mem_iUnion.mp l
  obtain ⟨i,w⟩ := mem_iUnion.mp k
  obtain ⟨y,k⟩ := mem_iUnion.mp r
  obtain ⟨j,g⟩ := mem_iUnion.mp k
  simp only [A,B,List.mem_filter,decide_eq_true_eq] at i j
  exact disjoint_left.mp avoid hz (propagate step i.1 j.1 i.2 j.2 w g)
#print axioms occupied
end
end Torque.Geometry
