import SpineForms
namespace Torque.Spine
open Prune
variable {D E F : List Site} {o w x y z : Site} {p q r t : Hop}
variable {a b c f g : Site} {P : Site → Prop}
variable {base : Patch.Faces}
open PairMoves
open Torque.Star
variable {n k : ℕ} {Z : Patch.Frame (disk D) n} {L U W : List Site}

def Corners (x y z w v : Site) := v=x ∨ v=y ∨ v=z ∨ v=w

structure Chart (D : List Site) (a : Site) where
  atPt : Site → Site
  inj : Function.Injective atPt
  onto : Function.Surjective atPt
  metric : ∀ x y, radius (atPt x) (atPt y) = radius x y
  four : ∀ v, vertexOf a v ↔ Corners (atPt (0,0)) (atPt (1,0)) (atPt (1,1)) (atPt (0,1)) v
  own : ∀ base, Won D base a ↔ Own D base (atPt (0,0)) (atPt (1,0)) (atPt (1,1)) (atPt (0,1))
namespace Chart
variable (c : Chart D a)

def start (D : List Site) (a : Site) : Chart D a where
  atPt := fun x => (a.1+x.1,a.2+x.2)
  inj := by rintro ⟨_,_⟩ ⟨_,_⟩;simp
  onto := by rintro ⟨x,y⟩;exact ⟨(x-a.1,y-a.2),by simp⟩
  metric := by intros;simp [radius]
  four := by intro v;cases a;simp [vertexOf,Corners];tauto
  own := by intro b;cases a;simp [Won]

theorem near (x y) : adjacentTo (c.atPt x) (c.atPt y) ↔ radius x y=1 := by
  rw [nearOne,c.metric]

theorem hub (s : Single D a) (x) : Hub D (c.atPt x) ↔ Corners (0,0) (1,0) (1,1) (0,1) x := by
  simp only [singleHub s,c.four,Corners,c.inj.eq_iff]

theorem inside (s : Single D a) {x} (i : Corners (0,0) (1,0) (1,1) (0,1) x) :
    c.atPt x ∈ D := by
  have e := (singleHub s).mp ((c.hub s x).mpr i)
  rcases e with e|e|e|e <;> rw [e]
  · exact s.1.1.1
  · exact s.1.1.2.1
  · exact s.1.1.2.2.1
  exact s.1.1.2.2.2

theorem ring (s : Single D a) :
    Patch.Ring (disk D) (c.atPt (0,0)) (c.atPt (1,0)) (c.atPt (1,1)) (c.atPt (0,1)) :=
  ⟨c.inside s (.inl rfl),c.inside s (.inr (.inl rfl)),c.inside s (.inr (.inr (.inl rfl))),
   c.inside s (.inr (.inr (.inr rfl))),(c.near _ _).mpr (by decide),(c.near _ _).mpr (by decide),
   (c.near _ _).mpr (by decide),(c.near _ _).mpr (by decide),c.inj.ne (by decide),c.inj.ne (by decide)⟩

def rot (s : Single D a) : Chart D a where
  atPt := fun x => c.atPt (1-x.2,x.1)
  inj := by rintro ⟨_,_⟩ ⟨_,_⟩;simp [c.inj.eq_iff];tauto
  onto := by
    intro x
    obtain ⟨⟨u,v⟩,rfl⟩ := c.onto x
    exact ⟨(v,1-u),by simp⟩
  metric := by intros;rw [c.metric];simp [radius];omega
  four := by intro x;rw [c.four];simp [Corners];tauto
  own := by intro b;simpa using (c.own b).trans (ownNext (c.ring s))

def flip : Chart D a where
  atPt := fun x => c.atPt (1-x.1,x.2)
  inj := by rintro ⟨_,_⟩ ⟨_,_⟩;simp [c.inj.eq_iff]
  onto := by
    intro x
    obtain ⟨⟨u,v⟩,rfl⟩ := c.onto x
    exact ⟨(1-u,v),by simp⟩
  metric := by intros;rw [c.metric];simp [radius];omega
  four := by intro x;rw [c.four];simp [Corners];tauto
  own := by intro b;simpa using (c.own b).trans ownFlip
#print axioms rot
end Chart
end Torque.Spine
