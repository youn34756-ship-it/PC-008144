import StarJoin
namespace Torque.Star
open PairMoves
variable {B : Board} {S : Shape} {A : Type} [AddGroup A] {f : Bits → Hop → A}
  {n u v i j k : ℕ} {s t w : Bits} {b : Bool} {p e : Hop} {l : List Hop}
  {E : Patch.Frame B n} {c : Fin n}
variable {L : List Site} {H : ℕ} {P : ℕ → Prop} {E' : Patch.Frame B S.n}

variable {D : List Site}
def sites (E : Patch.Frame B n) := (List.finRange n).map E.pt
theorem nodup (E : Patch.Frame B n) : (sites E).Nodup := (List.nodup_finRange n).map E.inj
theorem size (E : Patch.Frame B n) : (sites E).length = n := by simp [sites]
theorem mem (E : Patch.Frame B n) (x : Site) : x ∈ sites E ↔ ∃ i, E.pt i=x := by simp [sites]
theorem sub (E : Patch.Frame B n) : ∀ x, disk (sites E) x → B x := by
  intro x h
  obtain ⟨i,rfl⟩ := (mem E x).mp h
  exact E.sub i

theorem represent (E : Patch.Frame B n) (s : Bits) (b : Bool) :
    ∃ u, u<2^n ∧ Patch.get E s b u=s := by
  obtain ⟨u,h,x⟩ := Mask.pack n (fun i => if h : i<n then s (E.pt ⟨i,h⟩) ^^ b else false)
  refine ⟨u,h,?_⟩
  funext y
  by_cases m : ∃ i, E.pt i=y
  · obtain ⟨i,rfl⟩ := m
    rw [Patch.atNode,x i.val i.isLt,dite_eq_left i.isLt]
    simp
  exact Patch.fixed m

noncomputable def index (E : Patch.Frame B n) (s : Bits) (b : Bool) := (represent E s b).choose
theorem limit (E : Patch.Frame B n) (s : Bits) (b : Bool) : index E s b < 2^n :=
  (represent E s b).choose_spec.1
theorem readBack (E : Patch.Frame B n) (s : Bits) (b : Bool) :
    Patch.get E s b (index E s b)=s := (represent E s b).choose_spec.2
theorem bit (E : Patch.Frame B n) (s : Bits) (b : Bool) (i : Fin n) :
    (index E s b).testBit i.val = (s (E.pt i) ^^ b) := by
  have y := Patch.atNode E s b (index E s b) i
  rw [readBack] at y
  rw [y];simp

theorem total (E : Patch.Frame B S.n) (s : Bits) (b : Bool) :
    weight S (index E s b) = num (sites E) (Mask.marks s b) := by
  have q : (List.finRange S.n).map Fin.val = List.range S.n := by
    apply List.ext_getElem <;> simp
  unfold weight num sites
  rw [← q,List.filter_map,List.filter_map,List.length_map,List.length_map]
  congr 1
  apply List.filter_congr
  intro x _
  simp only [Function.comp_apply,bit]
  cases b <;> simp [Mask.marks]

def invert (n i : ℕ) := decide (n/2 < i)
def small (n i : ℕ) := if n/2 < i then n-i else i
theorem count (E : Patch.Frame B n) (s : Bits) :
    num (sites E) (Mask.marks s (invert n (num (sites E) s))) =
      small n (num (sites E) s) := by
  have r := Mask.splitMark (sites E) s
  rw [size] at r
  unfold num invert small
  split_ifs with h <;> simp [Mask.marks,h] <;> omega

theorem bounds (m : Mixed (disk (sites E)) s) :
    0 < small n (num (sites E) s) ∧ small n (num (sites E) s) ≤ n/2 := by
  have a : num (sites E) s ≠ 0 := by
    intro h
    obtain ⟨x,i,t⟩ := m.1
    have e := (uniformCount _ _ false).mpr h x i
    simp [t] at e
  have c : num (sites E) s ≠ n := by
    intro h
    obtain ⟨x,i,t⟩ := m.2
    have e := (uniformCount (sites E) s true).mpr (by simpa [size,num] using h) x i
    simp [t] at e
  have l : num (sites E) s ≤ n := (List.length_filter_le s _).trans_eq (size E)
  unfold small;split <;> omega

theorem balance {Z : Patch.Frame (disk D) n} (nd : D.Nodup) (bal : Balanced D)
    (d : D.Perm (sites Z ++ L)) (r : Reach (disk D) s) :
    Account L s (invert n (num (sites Z) s)) (small n (num (sites Z) s)) (D.filter color).length := by
  obtain ⟨_,u⟩ := r
  have i := u.count nd
  have y := halfSize bal
  have j := Mask.splitMark D s
  have x (b) : (D.filter (Mask.marks s b)).length = (D.filter color).length := by
    cases b <;> simp only [Mask.marks,Bool.false_eq_true,↓reduceIte] <;> omega
  unfold Account
  rw [← count,← x (invert n (num (sites Z) s)),(d.filter _).length_eq,List.filter_append,
    List.length_append,Nat.add_comm]
  rfl
#print axioms balance
end Torque.Star
