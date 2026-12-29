import Bridge
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Group.Hom.Basic

namespace Torque
variable {D : List Site} {B : Board}
def twistValue (nd : D.Nodup) : Motion (disk D) → Int :=
  Quotient.lift (s:=rel (disk D)) (fun w => path (weight D) color w.val / 2)
    (fun _ _ h => congrArg (fun x : Int => x/2) (Change.sound (fieldLaws nd) h))

theorem valueOnCylinder (nd : D.Nodup) {L} (a : Cylinder (disk D) L) :
    twistValue nd (element a) = twist L := by
  change path (weight D) color L.flatten / 2 = _
  unfold twist quarters
  rw [fieldLoop nd (flattenLoop a)];omega

def twistHom (nd : D.Nodup) : Motion (disk D) →+ Int where
  toFun := twistValue nd
  map_zero' := rfl
  map_add' := by
    intro a b
    obtain ⟨L,h,rfl⟩ := ontoLoops _ a
    obtain ⟨R,k,rfl⟩ := ontoLoops _ b
    obtain ⟨u,e⟩ := elementStack h k
    rw [← e,valueOnCylinder nd u,valueOnCylinder nd h,valueOnCylinder nd k,twistStack nd h k]

def Complete (nd : D.Nodup) := Function.Bijective (twistHom nd)
noncomputable def identification {nd : D.Nodup} (h : Complete nd) :
    Motion (disk D) ≃+ Int := AddEquiv.ofBijective (twistHom nd) h

theorem physicalTest (nd : D.Nodup) : Complete nd ↔
    (∀ L R, Cylinder (disk D) L → Cylinder (disk D) R → twist L = twist R → Linked (disk D) L R) ∧
    (∀ z : Int, ∃ L, Cylinder (disk D) L ∧ twist L = z) := by
  constructor
  · intro h
    constructor
    · intro L R a b e
      apply (isoLoops a b).mpr
      apply h.1
      exact (valueOnCylinder nd a).trans (e.trans (valueOnCylinder nd b).symm)
    · intro z
      obtain ⟨x,e⟩ := h.2 z
      obtain ⟨L,a,rfl⟩ := ontoLoops _ x
      exact ⟨L,a,(valueOnCylinder nd a).symm.trans e⟩
  · rintro ⟨a,b⟩
    constructor
    · intro x y e
      obtain ⟨L,h,rfl⟩ := ontoLoops _ x
      obtain ⟨R,k,rfl⟩ := ontoLoops _ y
      exact (isoLoops h k).mp (a _ _ h k ((valueOnCylinder nd h).symm.trans
        (e.trans (valueOnCylinder nd k))))
    · intro z
      obtain ⟨L,h,e⟩ := b z
      exact ⟨element h,(valueOnCylinder nd h).trans e⟩

def Spans (B : Board) (a : Motion B) :=
  ∀ s, Reach B s → ∀ p, live B s p → ∃ n : Int, detector B s p = n • a

theorem allPowers {a : Motion B} (h : Spans B a) (x : Motion B) :
    ∃ n : Int, x = n • a := by
  have aux {s l} (u : Reach B s) (v : ready B s l) :
      ∃ n : Int, path (detector B) s l = n • a := by
    induction l generalizing s with
    | nil => exact ⟨0,by simp [path]⟩
    | cons p t ih =>
      rw [ready] at v
      obtain ⟨n,w⟩ := h s u p v.1
      obtain ⟨m,z⟩ := ih ((Route.single v.1).reach.mp u) v.2
      exact ⟨n+m,by rw [path,w,z,add_zsmul]⟩
  obtain ⟨L,k,rfl⟩ := ontoLoops _ x
  have e := Route.loop (flattenLoop k)
  obtain ⟨n,r⟩ := aux (Reach.start _) e.valid
  rw [detectRoute e,readBase e] at r
  exact ⟨n,r⟩

theorem edgeTest (nd : D.Nodup) : Complete nd ↔
    ∃ a, twistHom nd a = -1 ∧ Spans (disk D) a := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := h.2 (-1)
    refine ⟨a,ha,fun s _ p _ => ⟨-twistHom nd (detector (disk D) s p),?_⟩⟩
    apply h.1
    rw [map_zsmul,ha,Int.zsmul_eq_mul];omega
  · rintro ⟨a,ha,h⟩
    constructor
    · intro x y e
      obtain ⟨m,rfl⟩ := allPowers h x
      obtain ⟨n,rfl⟩ := allPowers h y
      rw [map_zsmul,map_zsmul,ha,Int.zsmul_eq_mul,Int.zsmul_eq_mul] at e
      rw [show m=n by omega]
    · intro z
      refine ⟨(-z) • a,?_⟩
      rw [map_zsmul,ha,Int.zsmul_eq_mul];omega

#print axioms physicalTest
#print axioms edgeTest
end Torque
