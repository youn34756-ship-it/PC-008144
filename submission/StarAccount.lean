import StarSupply
namespace Torque.Star
open PairMoves
variable {B : Board} {S : Shape} {A : Type} [AddGroup A] {f : Bits → Hop → A}
  {n u v i j k : ℕ} {s t w : Bits} {b : Bool} {p e : Hop} {l : List Hop}
  {E : Patch.Frame B n} {c : Fin n}
variable {L : List Site} {H : ℕ} {P : ℕ → Prop} {E' : Patch.Frame B S.n}

structure Exterior (E : Patch.Frame B n) (L : List Site) : Prop where
  nd : L.Nodup
  eq : out E = disk L

def Account (L : List Site) (s : Bits) (b : Bool) (k H : ℕ) :=
  (L.filter (Mask.marks s b)).length + k = H

theorem accountMove (h : Exterior E L) (m : Account L s b k H)
    (r : Route (out E) s t l) : Account L t b k H := by
  rw [h.eq] at r
  have x := r.count h.nd
  have y := Mask.splitMark L s
  have z := Mask.splitMark L t
  cases b <;> simp only [Account,Mask.marks,Bool.false_eq_true,↓reduceIte] at m ⊢ <;> omega

theorem debit (h : Exterior E L) (m : Account L t b k H)
    (g : Slot E c e) (a : t (src e) = !b) : Account L (step t e) b (k+1) H := by
  have i : src e ∈ L := by change disk L _;rw [← h.eq];exact g.1
  have j : dst e ∉ L := by
    change ¬ disk L _
    rw [← h.eq]
    exact fun x => x.2 ⟨c,g.2.symm⟩
  have r := List.perm_cons_erase i
  have d : (L.erase (src e)).filter (Mask.marks (step t e) b) =
      (L.erase (src e)).filter (Mask.marks t b) := by
    apply List.filter_congr
    intro x u
    have no : ¬hit e x := by
      rintro (rfl|rfl)
      · exact (List.nodup_cons.mp (h.nd.perm r)).1 u
      exact j (List.mem_of_mem_erase u)
    cases b <;> simp [Mask.marks,step,no]
  have yes := (Mask.marksEq t b _).mpr a
  have no : Mask.marks (step t e) b (src e) = false := by
    cases b <;> simp [Mask.marks,step,hit,a]
  unfold Account at *
  rw [(r.filter _).length_eq] at m ⊢
  simp only [List.filter_cons,no,yes,↓reduceIte,Bool.false_eq_true,List.length_cons,d] at m ⊢
  omega

def contact (E : Patch.Frame B n) (x : Site) (i : ℕ) :=
  ∃ (c : Fin n) (e : Hop), c.val=i ∧ Slot E c e ∧ Mask.access (out E) x (src e)
def available (E : Patch.Frame B n) (L : List Site) (s : Bits) (b : Bool) (i : ℕ) :=
  ∃ x ∈ L, s x= !b ∧ contact E x i

def Capacity (E : Patch.Frame B n) (L : List Site) (H k : ℕ) (good : (ℕ → Prop) → Prop) :=
  ∀ (U : List Site), U.Nodup → U ⊆ L → U.length + k = H →
    good (fun i => ∃ x ∈ U, contact E x i)

theorem sufficient {good : (ℕ → Prop) → Prop} (h : Exterior E L) (m : Account L s b k H)
    (g : Capacity E L H k good) : good (available E L s b) := by
  have r := g _ (h.nd.filter _) (fun _ j => (List.mem_filter.mp j).1) m
  have eq : available E L s b = fun i => ∃ x ∈ L.filter (Mask.marks s b), contact E x i := by
    funext i
    simp [available,List.mem_filter,Mask.marksEq,and_assoc]
  exact eq.symm ▸ r

theorem prepare {x y : Site} (m : Mask.access B x y) (d : s x=b) :
    ∃ t l, Route B s t l ∧ t y=b := by
  by_cases a : s y=b
  · exact ⟨s,[],.nil _ _,a⟩
  cases b
  · obtain ⟨_,c⟩ := m.2
    obtain ⟨_,_,r,_,u,_,_⟩ := c s (by simpa using a) d
    exact ⟨_,_,r,u⟩
  obtain ⟨_,c⟩ := m.1
  obtain ⟨_,_,r,_,_,u,_⟩ := c s d (by simpa using a)
  exact ⟨_,_,r,u⟩

def Layer (S : Shape) (E : Patch.Frame B S.n) (L : List Site) (H k : ℕ)
    (f : Bits → Hop → A) := ∀ s b, Account L s b k H → Result S k (Patch.lab E f s b)

theorem borrow (law : TokenLaws B f) (emb : Patch.Embeds E' S.edges) (p : Proper S)
    (h : Exterior E' L) (m : Account L s b k H) (next : Layer S E' L H (k+1) f)
    (g : available E' L s b i) : Offer S k i (Patch.lab E' f s b) := by
  obtain ⟨x,_,a,c,e,rfl,d,l⟩ := g
  obtain ⟨t,r,z,v⟩ := prepare l a
  obtain ⟨_,y⟩ := supply law emb z d v
  exact offer p c.isLt y (next _ _ (debit h (accountMove h m z) d v))
#print axioms borrow
end Torque.Star
