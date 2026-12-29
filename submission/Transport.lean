import Mathlib.Algebra.Group.Basic

/-! Occupation changes, comparison of transported loops and extension over empty cores.
All group operations below are in a possibly noncommutative group. -/
namespace Core

structure Counts (m p i q : Nat) : Prop where
  left : p + m ≤ 9
  right : q + m ≤ 9
  shared : i ≤ m
  activeA : 1 ≤ p+i ∧ p+i ≤ 8
  activeB : 1 ≤ q+i ∧ q+i ≤ 8

def Shift (p i q a b c : Nat) : Prop :=
  (a = p ∧ b = i ∧ c = q) ∨
  (a+1 = p ∧ b = i+1 ∧ c = q) ∨
  (a = p+1 ∧ b+1 = i ∧ c = q) ∨
  (a = p ∧ b = i+1 ∧ c+1 = q) ∨
  (a = p ∧ b+1 = i ∧ c = q+1)

theorem sharedFace {m p i q : Nat} (hm : m = 4 ∨ m = 6) (h : Counts m p i q) :
    ∃ a b c, Counts m a b c ∧ Shift p i q a b c ∧
      ∃ t, (t = 1 ∨ t = 3) ∧ t ≤ b ∧ b + 4 ≤ m + t := by
  obtain ⟨l,r,s,u,v⟩ := h
  by_cases hi : i = 0
  · refine ⟨p-1,1,q,?_,?_,1,?_⟩
    · constructor <;> omega
    · unfold Shift; omega
    · omega
  by_cases ht : i = m
  · refine ⟨p+1,m-1,q,?_,?_,3,?_⟩
    · constructor <;> omega
    · unfold Shift; omega
    · omega
  by_cases h2 : m = 4 ∧ i = 2
  · by_cases hp : 0 < p
    · refine ⟨p-1,3,q,?_,?_,3,?_⟩
      · constructor <;> omega
      · unfold Shift; omega
      · omega
    by_cases hq : 0 < q
    · refine ⟨p,3,q-1,?_,?_,3,?_⟩
      · constructor <;> omega
      · unfold Shift; omega
      · omega
    refine ⟨1,1,q,?_,?_,1,?_⟩
    · constructor <;> omega
    · unfold Shift; omega
    · omega
  refine ⟨p,i,q,⟨l,r,s,u,v⟩,.inl ⟨rfl,rfl,rfl⟩,?_⟩
  by_cases ht : i+4 ≤ m+1
  · exact ⟨1, by omega⟩
  exact ⟨3, by omega⟩

/-- Orient the axes from the lower left of A toward the lower left of B.
When their offset is (2,2) all grid neighbours of (2,2) belong to the union. -/
def inside (a b x y : Int) : Prop := a ≤ x ∧ x ≤ a+2 ∧ b ≤ y ∧ y ≤ b+2

theorem noBlockedEntry {a b x y : Int}
    (ha : 0 ≤ a ∧ a ≤ 2) (hb : 0 ≤ b ∧ b ≤ 2)
    (unique : ∀ u v, inside 0 0 u v → inside a b u v → u = 2 ∧ v = 2)
    (edge : (x = 2 ∧ (y = 1 ∨ y = 3)) ∨ (y = 2 ∧ (x = 1 ∨ x = 3))) :
    inside 0 0 x y ∨ inside a b x y := by
  have z := unique a b (by unfold inside; omega) (by unfold inside; omega)
  unfold inside
  omega

/-- For non-adjacent intersecting windows a private particle is available after
at most one transfer, unless the entire union has just one shared particle. -/
theorem privateParticle {m p i q : Nat} (hm : m ≤ 3) (h : Counts m p i q) :
    (p = 0 ∧ i = 1 ∧ q = 0) ∨
    ∃ a b, Counts m a b q ∧ Shift p i q a b q ∧ 1 ≤ a := by
  by_cases hp : 0 < p
  · exact .inr ⟨p,i,h,.inl ⟨rfl,rfl,rfl⟩,hp⟩
  obtain ⟨l,r,s,u,v⟩ := h
  by_cases hb : i+q = 1
  · left; omega
  right
  refine ⟨1,i-1,?_,?_,by omega⟩
  · constructor <;> omega
  · unfold Shift; omega

theorem secondParticle {m : Nat} (hm : 1 ≤ m ∧ m ≤ 3)
    {p i q : Nat} (added : (p = 1 ∧ i = 1 ∧ q = 0) ∨
    (p = 0 ∧ i = 2 ∧ q = 0 ∧ 2 ≤ m) ∨ (p = 0 ∧ i = 1 ∧ q = 1)) :
    Counts m p i q ∧ 1 < p+i+q := by
  constructor
  · constructor <;> omega
  · omega

variable {A : Type*} [AddGroup A]
def Carries (g u v : A) := u + g = g + v

theorem pull {g u v w : A} (h : Carries g u w) (k : Carries g v w) : u = v :=
  add_right_cancel (Eq.trans h (Eq.symm k))

theorem compose {g h u v w : A} (a : Carries g u v) (b : Carries h v w) :
    Carries (g+h) u w := by
  unfold Carries at *
  rw [← add_assoc, a, add_assoc, b, add_assoc]

theorem square {g h j k u v w z : A}
    (hg : Carries g u w) (hh : Carries h v z)
    (eq : g+j = h+k) {t : A} (hj : Carries j w t) (hk : Carries k z t) : u = v := by
  have a := compose hg hj
  rw [eq] at a
  exact pull a (compose hh hk)

variable {S I : Type*}

/-- Compare arbitrary active windows by induction on distance in the cover.
The third alternative allows an intermediate window to become active after
a common rearrangement, without requiring the whole chain to be active. -/
theorem agreement (on : S → I → Prop) (loop : S → I → A) (dist : I → I → Nat)
    (nearby : ∀ s a b, on s a → on s b → dist a b ≤ 1 →
      ∃ g t : A, Carries g (loop s a) t ∧ Carries g (loop s b) t)
    (bridge : ∀ s a b, on s a → on s b → 1 < dist a b →
      ∃ r c g, on r a ∧ on r c ∧ on r b ∧
        dist a c < dist a b ∧ dist c b < dist a b ∧
        Carries g (loop s a) (loop r a) ∧ Carries g (loop s b) (loop r b))
    (s : S) (a b : I) (ha : on s a) (hb : on s b) : loop s a = loop s b := by
  suffices ∀ n : Nat, ∀ x i j, on x i → on x j → dist i j ≤ n →
      loop x i = loop x j from this (dist a b) s a b ha hb (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro x i j hi hj d
    obtain ⟨_,_,l,r⟩ := nearby x i j hi hj (by omega)
    exact pull l r
  | succ n ih =>
    intro x i j hi hj d
    by_cases hn : dist i j ≤ 1
    · obtain ⟨_,_,l,r⟩ := nearby x i j hi hj hn
      exact pull l r
    obtain ⟨y,c,g,yi,yc,yj,di,dj,l,r⟩ := bridge x i j hi hj (by omega)
    rw [ih y i c yi yc (by omega),ih y c j yc yj (by omega)] at l
    exact pull l r
end Core

namespace Core
variable {C G X : Type*}

/-- A choice includes all details of the preparation. Equal components or
gates need not have any direct commutation relation. -/
theorem entries {V : Type*} (component : X → C) (gate : X → G) (value : X → V)
    (escape : ∀ x, ∃ y, ∀ z, component z = component x → gate z ≠ gate y)
    (commute : ∀ x y, component x ≠ component y → gate x ≠ gate y → value x = value y)
    (x y : X) : value x = value y := by
  have same : ∀ a b, component a = component b → value a = value b := by
    intro a b e
    obtain ⟨z,hz⟩ := escape a
    have h : component a ≠ component z := fun q => hz z q.symm rfl
    exact (commute a z h (hz a rfl)).trans
      (commute b z (e ▸ h : component b ≠ component z) (hz b e.symm)).symm
  by_cases h : component x = component y
  · exact same x y h
  by_cases k : gate x = gate y
  · obtain ⟨z,hz⟩ := escape x
    have gx := hz x rfl
    have gy : gate y ≠ gate z := k ▸ gx
    have cx : component x ≠ component z := fun q => hz z q.symm rfl
    have a := commute x z cx gx
    by_cases cy : component y = component z
    · exact a.trans (same y z cy).symm
    exact a.trans (commute y z cy gy).symm
  exact commute x y h k

variable {I : Type*}
/-- Across an insertion a cover cannot lose all active members while
gaining others. The separation bound is weaker than sharing a whole face. -/
theorem surviving (before after : I → Nat) (adj : I → I → Prop)
    (connected : ∀ p : I → Prop, (∀ i j, adj i j → p i → p j) → ∀ i j, p i → p j)
    (overlap : ∀ i j, adj i j → before j ≤ before i + 7)
    (step : ∀ i, before i ≤ after i ∧ after i ≤ before i + 1)
    (was : ∃ i, 1 ≤ before i ∧ before i ≤ 8)
    (now : ∃ j, 1 ≤ after j ∧ after j ≤ 8) :
    ∃ i, (1 ≤ before i ∧ before i ≤ 8) ∧ (1 ≤ after i ∧ after i ≤ 8) := by
  apply Classical.byContradiction
  intro h
  have bad (i : I) : ¬ ((1 ≤ before i ∧ before i ≤ 8) ∧ (1 ≤ after i ∧ after i ≤ 8)) :=
    fun w => h ⟨i,w⟩
  obtain ⟨a,ha⟩ := was
  obtain ⟨b,hb⟩ := now
  have zero : before b = 0 := by
    have := bad b
    have := step b
    omega
  have prop : ∀ i j, adj i j → before i = 0 → before j = 0 := by
    intro i j e z
    have := overlap i j e
    have := step j
    have := bad j
    omega
  have := connected (fun i => before i = 0) prop b a zero
  omega

variable {A : Type*} [AddGroup A] {S : Type*}
inductive Trace (move : S → S → A → Prop) : S → S → A → Prop where
  | nil (s) : Trace move s s 0
  | cons {s t u g h} : move s t g → Trace move t u h → Trace move s u (g + h)

/-- Local sections of a loop transported by a cover glue to a section along
every path. In particular every based loop commutes with that section. -/
theorem globalTransport (move : S → S → A → Prop) (on : S → I → Prop)
    (L : S → I → A) (cover : ∀ x, ∃ i, on x i)
    (agree : ∀ x i j, on x i → on x j → L x i = L x j)
    (localStep : ∀ s t g, move s t g → ∃ i j,
      on s i ∧ on t j ∧ Carries g (L s i) (L t j)) :
    ∃ U : S → A, (∀ x i, on x i → U x = L x i) ∧
      ∀ s t g, Trace move s t g → Carries g (U s) (U t) := by
  let U (x : S) := L x (Classical.choose (cover x))
  have eq (x i) (h : on x i) : U x = L x i :=
    agree x _ _ (Classical.choose_spec (cover x)) h
  refine ⟨U,eq,?_⟩
  intro s t g p
  induction p with
  | nil s => simp [Carries]
  | @cons s t u g h m _ ih =>
    obtain ⟨i,j,hi,hj,k⟩ := localStep s t g m
    rw [← eq s i hi, ← eq t j hj] at k
    exact compose k ih
end Core
