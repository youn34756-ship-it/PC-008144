import Residual
namespace Torque
variable {A : Type} [AddGroup A] {B : Board} {D : List Site}

def Multiple (a x : A) := ∃ n : ℤ, x = n • a

def RimCyclic (B : Board) (f : Bits → Hop → A) (a : A) :=
  ∀ {s q r t p}, Reach B s → Box q r t p → live B s q →
    (ready B s [r,t,p] → Multiple a (path f s [r,t,p,rev q])) ∧
    (ready B s [p,t,r] → Multiple a (path f s [p,t,r,rev q]))

theorem powersRim {a : A} {f : Bits → Hop → A} (T : A →+ ℤ)
    (h : Central a) (u : T a = -1) (w : RimCyclic B f a) :
    RimZero B (afterMap (residual T a h) f) := by
  intro s q r t p e k m
  obtain ⟨x,y⟩ := w e k m
  simp only [mapPath,residual_zero T h u]
  exact ⟨x,y⟩

theorem Assembly.rimTest (build : Assembly D) (nd : D.Nodup) :
    Complete nd ↔ ∃ a : Motion (disk D), twistHom nd a = -1 ∧ Central a ∧
      RimCyclic (disk D) (detector (disk D)) a := by
  constructor
  · intro h
    obtain ⟨a,u⟩ := h.2 (-1)
    refine ⟨a,u,?_,?_⟩
    · intro x
      change a+x = x+a
      apply h.1
      rw [map_add,map_add,add_comm]
    have all (x : Motion (disk D)) : Multiple a x := by
      refine ⟨-twistHom nd x,h.1 ?_⟩
      rw [map_zsmul,u,Int.zsmul_eq_mul];omega
    intro s q r t p e k m
    exact ⟨fun _ => all _, fun _ => all _⟩
  · rintro ⟨a,u,h,w⟩
    have v := build.vanish _ (powersRim (twistHom nd) h u w)
    apply (edgeTest nd).mpr
    exact ⟨a,u,fun _ _ _ _ => (residual_zero _ h u _).mp (v _)⟩

def Carries (B : Board) (f : Bits → Hop → A) (G : Bits → A) :=
  ∀ s, Reach B s → ∀ p, live B s p → G s + f s p = f s p + G (step s p)

theorem carriesPath {f : Bits → Hop → A} {G : Bits → A} {s t l}
    (h : Carries B f G) (u : Reach B s) (v : Route B s t l) :
    G s + path f s l = path f s l + G t := by
  induction l generalizing s with
  | nil => rw [show s=t from v.ends,path,add_zero,zero_add]
  | cons p l ih =>
    obtain ⟨a,b⟩ := cutRoute v
    rw [path,← add_assoc,h s u p a,add_assoc,ih ((Route.single a).reach.mp u) b,add_assoc]

theorem center_of_transport {G : Bits → Motion B} (h : Carries B (detector B) G) :
    Central (G color) := by
  intro x
  obtain ⟨L,u,rfl⟩ := ontoLoops B x
  have v := Route.loop (flattenLoop u)
  have e := carriesPath h (Reach.start B) v
  rw [evLoop v] at e
  exact e
#print axioms Assembly.rimTest
#print axioms center_of_transport
end Torque
