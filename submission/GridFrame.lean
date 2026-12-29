import GridCurl
namespace Torque.Geometry
noncomputable section
open Finset
variable {D : List Site} {o : Site} {F : Site → ℝ} {U : Site → Prop}

def boxed (D : List Site) (a b : ℤ) :=
  ∀ s ∈ D, a < s.1 ∧ s.1 + 1 < b ∧ a < s.2 ∧ s.2 + 1 < b
theorem enclose (D : List Site) : ∃ a b, boxed D a b := by
  induction D with
  | nil => exact ⟨0,1,by simp [boxed]⟩
  | cons s t ih =>
    obtain ⟨a,b,h⟩ := ih
    refine ⟨min a (min s.1 s.2 - 1),max b (max s.1 s.2 + 2),?_⟩
    intro q i
    rcases List.mem_cons.mp i with rfl|k
    · omega
    have := h q k
    omega

variable {a b : ℤ}
theorem border (h : boxed D a b) (p : Potential D o F) (x y : ℤ)
    (e : x=a ∨ x=b ∨ y=a ∨ y=b) : F (x,y) = 0 := by
  apply p.1
  intro m
  obtain ⟨s,t⟩ := Set.mem_iUnion.mp m
  obtain ⟨i,j⟩ := Set.mem_iUnion.mp t
  have q := h s i
  simp only [tile,vertex,Set.mem_prod,Set.mem_Icc] at j
  have x₁ : s.1 ≤ x := by exact_mod_cast j.1.1
  have x₂ : x ≤ s.1+1 := by exact_mod_cast j.1.2
  have y₁ : s.2 ≤ y := by exact_mod_cast j.2.1
  have y₂ : y ≤ s.2+1 := by exact_mod_cast j.2.2
  omega

def total (U : Site → Prop) (F : Site → ℝ) (o : Site) (a b x : ℤ) :=
  ∑ y ∈ Ico a b, (ver U F o x y + marker U o * cut o (x,y))

theorem equalTotals (st : Stable D U) (p : Potential D o F) (box : boxed D a b)
    (le : a ≤ b) : total U F o a b b = total U F o a b a := by
  have step (x : ℤ) : total U F o a b (x+1) - total U F o a b x = 0 := by
    unfold total
    rw [← sum_sub_distrib]
    have s : ∑ y ∈ Ico a b, (hor U F x (y+1) - hor U F x y) = 0 := by
      rw [telescopeZ _ le]
      simp [hor,border box p x b (by simp),border box p (x+1) b (by simp),
        border box p x a (by simp),border box p (x+1) a (by simp)]
    refine Eq.trans ?_ s
    apply sum_congr rfl
    intro y _
    linear_combination curl st p x y
  apply sub_eq_zero.mp
  rw [← telescopeZ _ le]
  exact sum_eq_zero (fun x _ => step x)

theorem rowToEast (h : Disk D) (st : Stable D U) (no : o ∉ D) (box : boxed D a b)
    (xo : a < o.1 ∧ o.1 < b) (yo : a < o.2 ∧ o.2 < b) :
    marker U (b,o.2) = marker U o := by
  obtain ⟨F,p⟩ := potential h no
  have left : total U F o a b a = 0 := by
    apply sum_eq_zero
    intro y _
    have l : ¬ o.1 < a := by omega
    simp [ver,cut,l,border box p a y (by simp),border box p a (y+1) (by simp)]
  have right := (equalTotals st p box (by omega)).trans left
  unfold total at right
  have i : o.2 ∈ Ico a b := mem_Ico.mpr ⟨yo.1.le,yo.2⟩
  rw [sum_eq_single_of_mem o.2 i] at right
  · simp [ver,cut,xo.2,border box p b o.2 (by simp),
      border box p b (o.2+1) (by simp)] at right
    linarith
  intro y _ ne
  simp [ver,cut,ne,border box p b y (by simp),border box p b (y+1) (by simp)]
#print axioms rowToEast
end
end Torque.Geometry
