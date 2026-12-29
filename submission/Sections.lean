import RimTest
import Mathlib.Data.ZMod.Basic
namespace Torque
variable {B : Board} {s : Bits} {D : List Site} {G : Bits → Motion B}

/-- The access paths of the detector have zero label by construction. -/
theorem leadZero (u : Reach B s) : path (detector B) color (lead B s) = 0 := by
  have a := leadOk u
  rw [detectRoute a,readPath,dite_eq_left (And.intro (Reach.start _) a)]
  apply clEq.mpr
  have k : lead B color = [] := by simp [lead]
  simp only [k,List.nil_append]
  exact Change.cancel a

theorem sameSection (h : Carries B (detector B) G) (u : Reach B s) :
    G s = G color := by
  have e := carriesPath h (Reach.start B) (leadOk u)
  rw [leadZero u,add_zero,zero_add] at e
  exact e.symm

/-- When all based square turns are powers, their common generator
automatically has unit twist up to sign. No normalization of a window
by a guessed sign is required. -/
theorem Assembly.cyclic (build : Assembly D) (nd : D.Nodup) (bal : Balanced D)
    (conn : Connected (disk D)) (nt : NontrivialBase (disk D))
    (a : Motion (disk D)) (z : Central a) (w : RimCyclic (disk D) (detector (disk D)) a) :
    Complete nd := by
  have sur := ontoTwist nd bal conn nt
  let T := twistHom nd
  obtain ⟨b,hb⟩ := sur 1
  let n := (T a).natAbs
  let F := (Int.castAddHom (ZMod n)).comp T
  have fa : F a = 0 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (T a) n).mpr
    apply Int.natAbs_dvd_natAbs.mp
    simp [n]
  have zero : RimZero (disk D) (afterMap F (detector (disk D))) := by
    intro s q r t p e k m
    obtain ⟨x,y⟩ := w e k m
    simp only [mapPath]
    constructor
    · intro v;obtain ⟨i,rw'⟩ := x v;rw [rw',map_zsmul,fa,smul_zero]
    · intro v;obtain ⟨i,rw'⟩ := y v;rw [rw',map_zsmul,fa,smul_zero]
  have dvd := (ZMod.intCast_zmod_eq_zero_iff_dvd (T b) n).mp (build.vanish F zero b)
  change T b = 1 at hb
  rw [hb] at dvd
  have absOne : n = 1 := Nat.dvd_one.mp (by simpa using Int.natAbs_dvd_natAbs.mpr dvd)
  have cases : T a = -1 ∨ T a = 1 := by unfold n at absOne;omega
  apply (build.rimTest nd).mpr
  rcases cases with h|h
  · exact ⟨a,h,z,w⟩
  refine ⟨-a,?_,fun x => (z x).neg_left,?_⟩
  · change T (-a) = -1
    rw [map_neg,h]
  have flip {x} (m : Multiple a x) : Multiple (-a) x := by
    obtain ⟨i,rfl⟩ := m
    exact ⟨-i,by rw [neg_zsmul,zsmul_neg,neg_neg]⟩
  intro s q r t p e k m
  obtain ⟨x,y⟩ := w e k m
  exact ⟨fun v => flip (x v),fun v => flip (y v)⟩

#print axioms Assembly.cyclic
#print axioms sameSection
end Torque
