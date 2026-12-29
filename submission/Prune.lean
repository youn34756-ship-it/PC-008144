import Dozen
namespace Torque.Prune
variable {B C : Board} {a b c x y z : Site}

def cut (B : Board) (x : Site) : Board := fun v => B v ∧ v ≠ x
def out (B : Board) : Board := fun v => ¬B v
structure Firm (B : Board) : Prop where
  conn : Connected B
  single : ∀ v, Connected (cut B v)
  outer : Connected (out B)

theorem cut_comm (B : Board) (x y : Site) : cut (cut B x) y = cut (cut B y) x := by
  funext v; apply propext; unfold cut; tauto

theorem nearSwap (h : adjacentTo x y) : adjacentTo y x := by
  obtain ⟨p,rfl,rfl⟩ := h
  exact ⟨rev p,rfl,revDst _⟩

theorem nearNe (h : adjacentTo x y) : x ≠ y := by
  obtain ⟨p,rfl,rfl⟩ := h
  exact ends p

def ConstantEdges (B : Board) (P : Site → Prop) :=
  ∀ ⦃x y⦄, B x → B y → adjacentTo x y → (P x ↔ P y)

theorem connIff : Connected B ↔
    ∀ P : Site → Prop, ConstantEdges B P → ∀ x, B x → ∀ y, B y → (P x ↔ P y) := by
  constructor
  · intro h P k x i y j
    have f := h P (fun e a b => (k a b ⟨_,rfl,rfl⟩).mp)
    exact ⟨fun r => f x i r y j,fun r => f y j r x i⟩
  intro h P k x i r y j
  have f : ConstantEdges B P := by
    intro a b u v e
    obtain ⟨p,rfl,rfl⟩ := e
    exact ⟨k p u v,fun s => by simpa using k (rev p) v (by simpa using u) s⟩
  exact (h P f x i y j).mp r

theorem drop (conn : Connected B)
    (join : ∀ P, ConstantEdges (cut B x) P → ∀ a b, B a → B b →
      adjacentTo x a → adjacentTo x b → (P a ↔ P b)) :
    Connected (cut B x) := by
  apply connIff.mpr
  intro P k a i b j
  let V := fun z => if z=x then ∃ w, B w ∧ adjacentTo x w ∧ P w else P z
  have off {v} (n : v ≠ x) : V v ↔ P v := by simp [V,n]
  have edge (v) (m : B v) (d : adjacentTo x v) : V x ↔ V v := by
    rw [off (nearNe d).symm]
    simp only [V,ite_true]
    exact ⟨fun ⟨w,h,e,f⟩ => (join P k w v h m e d).mp f,fun f => ⟨v,m,d,f⟩⟩
  have g : ConstantEdges B V := by
    intro y z r t d
    by_cases u : y=x
    · subst y;exact edge _ t d
    by_cases v : z=x
    · subst z;exact (edge _ r (nearSwap d)).symm
    rw [off u,off v]
    exact k ⟨r,u⟩ ⟨t,v⟩ d
  simpa only [off i.2,off j.2] using (connIff.mp conn V g a i.1 b j.1)

theorem outerDrop (h : Connected (out B)) (d : adjacentTo x y) (n : ¬B y) :
    Connected (out (cut B x)) := by
  apply connIff.mpr
  intro P k a i b j
  have sub (v) (z : out B v) : out (cut B x) v := fun l => z l.1
  have f (v) (m : out (cut B x) v) : P v ↔ P y := by
    by_cases e : v=x
    · subst v; exact k m (sub _ n) d
    exact connIff.mp h P (fun _ _ r t z => k (sub _ r) (sub _ t) z)
      v (fun s => m ⟨s,e⟩) y n
  exact (f a i).trans (f b j).symm

theorem cut_disk {D : List Site} (h : D.Nodup) (x : Site) :
    cut (disk D) x = disk (D.erase x) := by
  funext y
  apply propext
  by_cases m : x ∈ D
  · have p := List.perm_cons_erase m
    have e := (List.nodup_cons.mp (h.perm p)).1
    change (y ∈ D ∧ y ≠ x) ↔ y ∈ D.erase x
    rw [p.mem_iff,List.mem_cons]
    grind
  simp [cut,disk,List.erase_of_not_mem m]
  grind
#print axioms drop
end Torque.Prune
