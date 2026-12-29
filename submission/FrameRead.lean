import OuterComplete
namespace Torque.Patch
open Mask
open scoped Classical
variable {B : Board} {G : Type} [AddGroup G] {f : Bits → Hop → G}
  {n : ℕ} {s : Bits} {b : Bool} {x : Site} {p q : Hop} {u v w z : ℕ}

structure Frame (B : Board) (n : ℕ) where
  pt : Fin n → Site
  inj : Function.Injective pt
  sub : ∀ i, B (pt i)

variable {E : Frame B n}
noncomputable def get (E : Frame B n) (s : Bits) (b : Bool) (u : ℕ) : Bits :=
  fun x => if h : ∃ i, E.pt i=x then u.testBit h.choose.val ^^ b else s x

theorem atNode (E : Frame B n) (s : Bits) (b : Bool) (u : ℕ) (i : Fin n) :
    get E s b u (E.pt i) = (u.testBit i.val ^^ b) := by
  have h : ∃ j, E.pt j=E.pt i := ⟨i,rfl⟩
  rw [get,dite_eq_left h,E.inj h.choose_spec]

theorem fixed (h : ¬∃ i, E.pt i=x) : get E s b u x = s x := by rw [get,dite_eq_right h]

theorem toggleAt (E : Frame B n) (s : Bits) (b : Bool) (u : ℕ) (i : Fin n) :
    Mask.toggle (get E s b u) (E.pt i) = get E s b (u ^^^ 2^i.val) := by
  funext x
  by_cases h : ∃ j, E.pt j=x
  · obtain ⟨j,rfl⟩ := h
    simp only [Mask.toggle,atNode,E.inj.eq_iff,Nat.testBit_xor,Nat.testBit_two_pow,Fin.val_inj]
    by_cases h : i=j <;> simp [h]
  simp [Mask.toggle,fixed h,show E.pt i≠x from fun m => h ⟨i,m⟩]

structure Act (E : Frame B n) (s : Bits) (b : Bool) (u v : ℕ) (p : Hop) : Prop where
  ok : live B (get E s b u) p
  eq : step (get E s b u) p = get E s b v

theorem Act.reverse (m : Act E s b u v p) : Act E s b v u (rev p) :=
  ⟨by rw [← m.eq]; exact reverseLive m.ok,by rw [← m.eq,undoStep]⟩

theorem Act.weight (f : Bits → Hop → G) (m : Act E s b u v p) :
    arrow f (get E s b u) (get E s b v) = f (get E s b u) p := by
  have h : ∃ q, live (fun _ => True) (get E s b u) q ∧ step (get E s b u) q = get E s b v :=
    ⟨p,⟨trivial,trivial,m.ok.2.2⟩,m.eq⟩
  rw [arrow,dite_eq_left h,singleUnique h.choose_spec.1
    (show live (fun _ => True) _ p from ⟨trivial,trivial,m.ok.2.2⟩) (h.choose_spec.2.trans m.eq.symm)]

theorem changeAt (i j : Fin n) (a : src p=E.pt i) (c : dst p=E.pt j)
    (l : u ^^^ v = Mask.edge i.val j.val) : step (get E s b u) p = get E s b v := by
  funext x
  by_cases h : ∃ k, E.pt k=x
  · obtain ⟨k,rfl⟩ := h
    have d : get E s b u (E.pt k) ≠ get E s b v (E.pt k) ↔ hit p (E.pt k) := by
      simp only [atNode,hit,a,c,E.inj.eq_iff]
      have r := diff u v k.val
      rw [l,bit,Fin.val_inj,Fin.val_inj] at r
      cases b <;> simpa using r.symm
    unfold step
    split
    · rename_i e
      have m := d.mpr e
      revert m; cases get E s b u (E.pt k) <;> cases get E s b v (E.pt k) <;> decide
    exact Classical.byContradiction (fun e => by have := d.mp e;contradiction)
  have y : ¬hit p x := fun t => t.elim (fun e => h ⟨i,a.symm.trans e⟩) (fun e => h ⟨j,c.symm.trans e⟩)
  simp [step,y,fixed h]

theorem chooseHop (s : Bits) (b : Bool) (i j : Fin n) (h : adjacentTo (E.pt i) (E.pt j))
    (l : u ^^^ v = Mask.edge i.val j.val) (d : Window.hop u (u ^^^ v) = true) :
    ∃ p, Act E s b u v p := by
  obtain ⟨p,a,c⟩ := h
  have y := changeAt (s:=s) (b:=b) i j a c l
  rw [l,pairHop] at d
  have r : get E s b u (src p) ≠ get E s b u (dst p) := by
    rw [a,c,atNode,atNode];cases b <;> simpa using d
  have m : B (src p) := a.symm ▸ E.sub _
  have t : B (dst p) := c.symm ▸ E.sub _
  cases k : get E s b u (src p)
  · rw [k] at r
    exact ⟨rev p,⟨by simpa using t,by simpa using m,by simpa using Ne.symm r,by simpa using k⟩,
      (stepReverse _ _).trans y⟩
  rw [k] at r
  exact ⟨p,⟨m,t,k,by simpa using Ne.symm r⟩,y⟩
#print axioms chooseHop
end Torque.Patch
