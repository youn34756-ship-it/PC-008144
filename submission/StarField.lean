import StarIndex
namespace Torque.Star
open PairMoves
variable {B : Board} {S : Shape} {A : Type} [AddGroup A] {f : Bits → Hop → A}
  {n u v i j k : ℕ} {s t w : Bits} {b : Bool} {p e : Hop} {l : List Hop}
  {E : Patch.Frame B n} {c : Fin n}
variable {L : List Site} {H : ℕ} {P : ℕ → Prop} {E' : Patch.Frame B S.n}

open scoped Classical

def Induced (S : Shape) (E : Patch.Frame B S.n) :=
  ∀ i j, adjacentTo (E.pt i) (E.pt j) → Mask.edge i.val j.val ∈ S.edges

theorem encode (m : Induced S E') (d : live (disk (sites E')) s p) (b : Bool) :
    Patch.Step S.edges (index E' s b) (index E' (step s p) b) := by
  obtain ⟨a,r⟩ := (mem E' _).mp d.1
  obtain ⟨c,t⟩ := (mem E' _).mp d.2.1
  have eq : index E' s b ^^^ index E' (step s p) b = Mask.edge a.val c.val := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Bool.eq_iff_iff,Mask.diff,Mask.bit]
    by_cases h : i<S.n
    · let j : Fin S.n := ⟨i,h⟩
      change _ ≠ _ ↔ a.val=j.val ∨ c.val=j.val
      rw [bit E' s b j,bit E' (step s p) b j,Fin.val_inj,Fin.val_inj]
      have x := Mask.changed s p (E'.pt j)
      rw [hit,← r,← t,E'.inj.eq_iff,E'.inj.eq_iff] at x
      cases b <;> simpa [ne_comm] using x
    have y (w) : (index E' w b).testBit i=false := by
      rw [← Nat.mod_eq_of_lt (limit E' w b),Nat.testBit_mod_two_pow]
      simp [h]
    rw [y,y];simp;omega
  rw [Patch.Step,eq,Mask.pairHop,bit,bit,r,t,d.2.2.1,d.2.2.2]
  exact ⟨m a c ⟨p,r.symm,t.symm⟩,by cases b <;> decide⟩

theorem sameGet (d : live (disk (sites E)) s p) (b : Bool) (u : ℕ) :
    Patch.get E (step s p) b u = Patch.get E s b u := by
    funext x
    by_cases h : ∃ i, E.pt i=x
    · obtain ⟨i,rfl⟩ := h
      rw [Patch.atNode,Patch.atNode]
    have n : ¬hit p x := by
      rintro (rfl|rfl)
      · exact h ((mem E _).mp d.1)
      exact h ((mem E _).mp d.2.1)
    rw [Patch.fixed h,Patch.fixed h,step,ite_eq_right n]

theorem sameLab (f : Bits → Hop → A) (d : live (disk (sites E)) s p) (b : Bool) :
    Patch.lab E f (step s p) b = Patch.lab E f s b := by
  funext u v;unfold Patch.lab
  rw [sameGet d,sameGet d]

noncomputable def gen (S : Shape) (k : ℕ) (f : Window.Label A) : ℕ → A :=
  if h : Result S k f then h.choose else fun _ => 0

theorem spec {F : Window.Label A} (m : Result S k F) : Cert S k F (gen S k F) := by
  rw [gen,dite_eq_left m];exact m.choose_spec

noncomputable def value (S : Shape) (E : Patch.Frame B S.n) (f : Bits → Hop → A) (s : Bits) :=
  let j := num (sites E) s
  let b := invert S.n j
  gen S (small S.n j) (Patch.lab E f s b) (index E s b)

def Ready (S : Shape) (E : Patch.Frame B S.n) (f : Bits → Hop → A) (s : Bits) :=
  let j := num (sites E) s
  Result S (small S.n j) (Patch.lab E f s (invert S.n j))

theorem state (E : Patch.Frame B S.n) (s : Bits) :
    index E s (invert S.n (num (sites E) s)) ∈ states S (small S.n (num (sites E) s)) := by
  exact List.mem_filter.mpr ⟨List.mem_range.mpr (limit _ _ _),
    beq_iff_eq.mpr ((total E s _).trans (count E s))⟩

theorem carry (m : Induced S E') (d : live (disk (sites E')) s p) (h : Ready S E' f s) :
    Core.Carries (f s p) (value S E' f s) (value S E' f (step s p)) := by
  have j : num (sites E') s = num (sites E') (step s p) := (Route.single d).count (nodup E')
  let b := invert S.n (num (sites E') s)
  have y := (spec h).2 _ (state E' s) _ ((moveIff _ _ _).mpr (encode m d b))
  have l : live B s p := ⟨sub E' _ d.1,sub E' _ d.2.1,d.2.2⟩
  have q : Patch.lab E' f s b (index E' s b) (index E' (step s p) b) = f s p := by
    unfold Patch.lab
    rw [readBack,← sameGet d b (index E' (step s p) b),readBack,Patch.arrowEq f l rfl]
  rw [q] at y
  simp only [value,← j,sameLab f d]
  exact y
#print axioms carry
end Torque.Star
