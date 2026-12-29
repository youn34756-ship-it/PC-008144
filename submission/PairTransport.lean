import PairConnect
namespace Torque.PairMoves
variable {D : List Site} {B : Board} {a b : Site} {s w : Bits} {P : Bits → Prop}

theorem mixedIff : Mixed (disk (nine a)) s ↔ occupied 1 8 a s := by
  have n : (nine a).length = 9 := rfl
  unfold occupied num
  constructor
  · rintro ⟨⟨x,m,k⟩,⟨y,i,j⟩⟩
    have e := List.mem_filter.mpr (show x ∈ nine a ∧ s x = true from ⟨m,k⟩)
    have d : (nine a).filter s ≠ [] := fun f => by rw [f] at e;contradiction
    have t := List.length_pos_iff.mpr d
    have r : ((nine a).filter s).length < (nine a).length := by
      by_contra q
      have eq := (List.filter_sublist (l:=nine a) (p:=s)).eq_of_length_le (by omega)
      have z := List.filter_eq_self.mp eq y i
      rw [j] at z;contradiction
    omega
  rintro ⟨h,k⟩
  obtain ⟨x,r⟩ := List.exists_mem_of_ne_nil _ (show (nine a).filter s ≠ [] from
    fun e => by simp [e] at h)
  refine ⟨⟨x,List.mem_filter.mp r⟩,?_⟩
  by_contra f
  have e : (nine a).filter s = nine a := List.filter_eq_self.mpr (fun y m => by
    cases z : s y
    · exact False.elim (f ⟨y,m,z⟩)
    rfl)
  rw [e,n] at k
  omega

theorem Safe.both {G : Type} [AddGroup G] (A C : Bits → G)
    (move : ∀ u e, Reach B u → live B u e → P u → P (step u e) →
      ∃ g, Core.Carries g (A u) (A (step u e)) ∧ Core.Carries g (C u) (C (step u e)))
    (r : Safe B P s w) (h : Reach B s) :
    Reach B w ∧ ∃ g, Core.Carries g (A s) (A w) ∧ Core.Carries g (C s) (C w) := by
  induction r with
  | stay => exact ⟨h,0,by simp [Core.Carries]⟩
  | hop l i j => exact ⟨(Route.single l).reach.mp h,move _ _ h l i j⟩
  | app _ _ f k =>
    obtain ⟨q,g,i,j⟩ := f h
    obtain ⟨t,u,m,n⟩ := k q
    exact ⟨t,g+u,Core.compose i m,Core.compose j n⟩

def active (a b : Site) (s : Bits) := Mixed (disk (nine a)) s ∧ Mixed (disk (nine b)) s

theorem compare {G : Type} [AddGroup G] {A C : Bits → G}
    (a1 : WindowAt D a) (b1 : WindowAt D b) (h : a ≠ b)
    (pos : 0 < (region a b).length) (hs : Reach (disk D) s)
    (u : active a b s) (v : active a b w)
    (eq : total a b s = total a b w) (outside : ∀ x, ¬unionBoard a b x → s x = w x)
    (move : ∀ z e, Reach (disk D) z → live (disk D) z e → active a b z → active a b (step z e) →
      ∃ g, Core.Carries g (A z) (A (step z e)) ∧ Core.Carries g (C z) (C (step z e)))
    (target : Reach (disk D) w → A w = C w) : A s = C s := by
  have r := (pairConnected a1 b1 h pos (mixedIff.mp u.1) (mixedIff.mp u.2)
    (mixedIff.mp v.1) (mixedIff.mp v.2) eq outside).2
  have t : Safe (disk D) (active a b) s w := by
    unfold active
    simp only [mixedIff]
    exact r
  obtain ⟨k,g,i,j⟩ := t.both A C move hs
  rw [target k] at i
  exact Core.pull i j
#print axioms compare
end Torque.PairMoves
