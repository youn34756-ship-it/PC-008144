import Expansion
namespace Torque
variable {D : List Site} {o w : Site} {p q : Hop}

theorem noSurplus (nd : D.Nodup) (bal : Balanced D) (conn : Connected (disk D)) (oo : o ∈ D)
    (low : ∀ x ∈ FarList D o, ¬Nonempty {a : Hop // ∃ b c, Fork (disk D) x a b c})
    (U : Bits) (start : U o = true)
    (sur : ((SideList D o).filter U).length < ((FarList D o).filter (spent D U)).length) :
    False := by
  have top := List.length_filter_le (spent D U) (FarList D o)
  have exist : ∃ w ∈ SideList D o, U w = false := by
    by_contra z
    have e : (SideList D o).filter U = SideList D o := by
      apply List.filter_eq_self.mpr
      intro w i
      cases h : U w
      · exact (z ⟨w,i,h⟩).elim
      rfl
    rw [e,evenSplit bal] at sur
    omega
  obtain ⟨w,i,k⟩ := exist
  obtain ⟨x,j,⟨p,a,b⟩,out⟩ := rimBlack conn oo start i k
  have f : ∃ q, Arm (disk D) x q ∧ U (dst q) = false := by
    by_contra t
    apply out
    intro q y
    cases h : U (dst q)
    · exact (t ⟨q,y,h⟩).elim
    rfl
  obtain ⟨q,y,z⟩ := f
  let V : Bits := fun v => U v || decide (v=dst q)
  have sub (v) (l : U v = true) : V v = true := by simp [V,l]
  have px : spent D V x = true := by
    apply spent_yes.mpr
    intro r d
    by_cases h : dst r = dst p
    · exact sub _ (by rw [h,b])
    by_cases t : dst r = dst q
    · simp [V,t]
    have n : dst p ≠ dst q := by intro m;rw [m,z] at b;contradiction
    exact (low x j ⟨⟨p,q,r,a,y,d,n,Ne.symm t,h⟩⟩).elim
  have strict : ((FarList D o).filter (spent D U)).length <
      ((FarList D o).filter (spent D V)).length := by
    apply strictCount _ j _ px
    · intro v _ h
      exact spent_yes.mpr (fun r d => sub _ (spent_yes.mp h r d))
    · cases l : spent D U x
      · rfl
      exact (out (spent_yes.mp l)).elim
  have bound := addingOne U (dst q) (SideList D o) (nd.filter _)
  change ((SideList D o).filter V).length ≤ _ at bound
  exact noSurplus nd bal conn oo low V (sub _ start) (by omega)
termination_by (FarList D o).length - ((FarList D o).filter (spent D U)).length
decreasing_by
  have := List.length_filter_le (spent D V) (FarList D o)
  dsimp only [V] at strict this
  omega

theorem twoLeaves (nd : D.Nodup) (bal : Balanced D) (conn : Connected (disk D))
    (a : Arm (disk D) o p) (b : Arm (disk D) o q) (ne : dst p ≠ dst q)
    (lp : LeafAt D o (dst p)) (lq : LeafAt D o (dst q)) :
    ∃ w u v j, w ≠ o ∧ Fork (disk D) w u v j := by
  by_contra bad
  let U : Bits := fun x => decide (x=o)
  have small := addingOne (fun _ => false) o (SideList D o) (nd.filter _)
  have nilF : (SideList D o).filter (fun _ => false) = [] := by simp [List.eq_nil_iff_forall_not_mem]
  simp [nilF] at small
  have n : ((SideList D o).filter U).length ≤ 1 := small
  have hit {r} (g : Arm (disk D) o r) (l : LeafAt D o (dst r)) :
      dst r ∈ (FarList D o).filter (spent D U) := by
    refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨g.tip,?_⟩,spent_yes.mpr ?_⟩
    · simp [SameHue,g.col]
    intro p e
    simp [U,l p e]
  have tall := pairExists (hit a lp) (hit b lq) ne
  refine noSurplus nd bal conn a.start ?_ U (by simp [U]) (by omega)
  intro x i h
  obtain ⟨⟨r,u,v,f⟩⟩ := h
  have m : x ≠ o := by intro e;subst x;simp [FarList,SameHue] at i
  exact bad ⟨x,r,u,v,m,f⟩
#print axioms twoLeaves
end Torque
