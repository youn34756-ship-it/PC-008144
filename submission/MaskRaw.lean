import MaskLabel
namespace Torque.Mask
variable {a : Site} {G : Type} [AddGroup G] {B : Board} {f : Bits → Hop → G}

theorem raw (h : TokenLaws B f) (i : Covers B a) (s : Bits) (b : Bool) :
    Window.Raw (label f a s b) := by
  refine ⟨idle _ _ _ _ _,reversed h i s b,?_⟩
  intro u v w z ok
  simp only [Window.cycleOK,Bool.and_eq_true,List.contains_iff_mem,Bool.or_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨l,m⟩,n⟩,o⟩,r⟩,t⟩,y⟩,p⟩,d⟩ := ok
  have x := pairs h i s b (u:=u) (v:=v) (w:=w) (z:=z) ⟨l,r⟩ ⟨m,t⟩ ⟨n,y⟩ ⟨o,p⟩
  have j := pairs h i s b (u:=v) (v:=w) (w:=z) (z:=u) ⟨m,t⟩ ⟨n,y⟩ ⟨o,p⟩ ⟨l,r⟩
  unfold Window.circuit
  rcases d with ⟨⟨c,e⟩,_⟩|⟨⟨c,e⟩,_⟩
  · rw [← add_assoc,x c e,reversed h i s b z w,reversed h i s b u z]
    simp only [add_assoc,add_neg_cancel_left,add_neg_cancel]
  rw [← add_assoc (label _ _ _ _ v w),j c e,reversed h i s b u v,reversed h i s b u z]
  simp only [add_assoc,add_neg_cancel,add_zero]

theorem middle (h : TokenLaws B f) (i : Covers B a) (s : Bits) (b : Bool)
    {k : ℕ} (j : k=3 ∨ k=4) : ∃ g, Window.Certified (label f a s b) k g := by
  rcases j with rfl|rfl
  · exact Window.three (raw h i s b)
  exact Window.four (raw h i s b)
#print axioms middle
end Torque.Mask
