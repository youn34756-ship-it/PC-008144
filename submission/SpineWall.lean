import SpineSeparate
namespace Torque.Spine
open Prune
variable {D E F : List Site} {o w x y z : Site} {p q r t : Hop}
variable {a b c f g : Site} {P : Site → Prop}
variable {base : Patch.Faces}
open PairMoves
open Torque.Star
variable {n k : ℕ} {Z : Patch.Frame (disk D) n} {L U W : List Site}

variable {i j u v : Fin n}
theorem singleHub (s : Single D a) : Hub D x ↔ vertexOf a x := by
  constructor
  · rintro ⟨_,m,t⟩
    rwa [← s.2 _ m]
  exact fun h => ⟨_,s.1,h⟩

theorem outsideArm (d : Passed D) (h : Guard D p x) (m : Entry D p y) (n : ¬Hub D y) :
    y ∉ componentOff D p x := by
  intro i
  have k : Half D p y := ⟨h.2.2.a,h.2.2.b,m,rebase d h.2.2 i⟩
  obtain ⟨_,c,_,_,v⟩ := holding d (h.1.core d) (h.2.1.core d) k
  exact n ⟨_,c,v⟩

def Wall (Z : Patch.Frame (disk D) n) (T : List (Fin n)) :=
  ∃ p x, Guard D p x ∧ ∀ i ∈ T, Z.pt i ∉ componentOff D p x

def Contains (Z : Patch.Frame (disk D) n) := ∀ x, Hub D x → x ∈ sites Z

theorem force (d : Passed D) (inc : Contains Z) (ext : Exterior Z L)
    (u : U.Nodup) (v : U ⊆ L) (e : U.length+k = (D.filter color).length)
    {T : List (Fin n)} (wall : Wall Z T) (m : T.Nodup) (j : k<T.length) :
    ∃ c : Fin n, Port Z c ∧ c ∉ T ∧ EntryAt Z U c.val := by
  obtain ⟨p,x,h,out⟩ := wall
  obtain ⟨f,g,_,_,y⟩ := holding d (h.1.core d) (h.2.1.core d) h.2.2
  have sub : T.map Z.pt ⊆ sites Z := by
    intro x t
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp t
    exact (Star.mem Z _).mpr ⟨_,rfl⟩
  have off (z) (t : z ∈ T.map Z.pt) : z ∉ componentOff D p x := by
    obtain ⟨i,l,rfl⟩ := List.mem_map.mp t
    exact out i l
  obtain ⟨c,t,r,w⟩ := forced d h.2.2 (inc _ ⟨_,g,y⟩) ext u v e (m.map Z.inj) sub
    (by simpa using j) off
  exact ⟨c,t,fun l => r (List.mem_map.mpr ⟨_,l,rfl⟩),w⟩

def Line (Z : Patch.Frame (disk D) n) (i j : Fin n) :=
  Hub D (Z.pt i) ∧ Hub D (Z.pt j) ∧ adjacentTo (Z.pt i) (Z.pt j)

theorem Line.wall (d : Passed D) (cn : Connected (disk D)) (l : Line Z i j) :
    Wall Z [i,j] := by
  obtain ⟨m,k,p,a,b⟩ := l
  rw [← a] at m
  rw [← b] at k
  obtain ⟨x,h⟩ := goodEdge d cn m k
  refine ⟨p,x,⟨m,k,h⟩,?_⟩
  intro c y r
  apply (h.member d.nd r).2
  simp at y
  rcases y with rfl|rfl
  · exact .inl a
  exact .inr b

structure ArmFace (Z : Patch.Frame (disk D) n) (i j u v : Fin n) : Prop where
  line : Line Z i j
  distinct : [i,j,u,v].Nodup
  near : adjacentTo (Z.pt i) (Z.pt u)
  far : adjacentTo (Z.pt u) (Z.pt v)
  back : adjacentTo (Z.pt v) (Z.pt j)
  extra : ¬Hub D (Z.pt u)

theorem ArmFace.block (d : Passed D) (cn : Connected (disk D)) (m : ArmFace Z i j u v) :
    ∃ p x, Guard D p x ∧ src p=Z.pt i ∧ dst p=Z.pt j ∧
      Z.pt u ∉ componentOff D p x ∧ Z.pt v ∉ componentOff D p x := by
  obtain ⟨⟨l,r,p,a,b⟩,n,g,h,k,t⟩ := m
  rw [← a] at l
  rw [← b] at r
  obtain ⟨x,o⟩ := goodEdge d cn l r
  have z : Guard D p x := ⟨l,r,o⟩
  have e : Entry D p (Z.pt u) := by
    rw [← a] at g
    rw [← b] at k
    exact makesEntry _ _ (Z.sub _) (Z.sub _) g h k
      (by rw [b,Z.inj.ne_iff];simp at n;tauto) (by rw [a,Z.inj.ne_iff];simp at n;tauto)
  have w := outsideArm d z e t
  refine ⟨p,x,z,a,b,w,fun y => w (o.step d.nd y (Z.sub _) ?_ (nearSwap h))⟩
  simp [hit,a,b,Z.inj.eq_iff]
  simp at n;tauto

theorem ArmFace.wall (d : Passed D) (cn : Connected (disk D)) (m : ArmFace Z i j u v) :
    Wall Z [i,j,u,v] := by
  obtain ⟨p,x,h,a,b,l,r⟩ := m.block d cn
  refine ⟨p,x,h,?_⟩
  intro c y
  simp at y
  rcases y with rfl|rfl|rfl|rfl
  · exact fun t => (h.2.2.member d.nd t).2 (.inl a)
  · exact fun t => (h.2.2.member d.nd t).2 (.inr b)
  · exact l
  exact r
#print axioms ArmFace.wall
#print axioms force
end Torque.Spine
