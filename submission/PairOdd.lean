import PairTransport
import ForkValue
namespace Torque.PairMoves
variable {a b x y z v : Site} {U L R : List Site} {s : Bits}

def joint (a b : Site) := privateSites a b ++ nine b

theorem memJoint : x ∈ joint a b ↔ unionBoard a b x := by
  unfold joint unionBoard
  rw [List.mem_append,privateExact,nineExact]
  tauto

theorem jointND (a b : Site) : (joint a b).Nodup := by
  refine List.nodup_append.mpr ⟨(nineND _).filter _,nineND _,?_⟩
  rintro x p y q rfl
  exact (privateExact.mp p).2 (nineExact.mp q)

theorem jointNum (a b : Site) (s : Bits) : num (joint a b) s = total a b s := by
  have h : num (region b a) s = num (region a b) s := ((flipRegion b a).filter s).length_eq
  have e : num (joint a b) s = num (privateSites a b) s + num (nine b) s := by
    simp [num,joint,List.filter_append]
  rw [e,parts b a,h,total]
  omega

theorem plant (s : Bits) (nd : U.Nodup) (p : U.Perm (L ++ R)) :
    ∃ w : Bits, num U w = L.length ∧ Uniform L true w ∧ Uniform R false w ∧
      ∀ x, x ∉ U → s x = w x := by
  let w : Bits := fun x => if x ∈ U then decide (x ∈ L) else s x
  have l : Uniform L true w := by
    intro x i
    simp [w,p.mem_iff.mpr (List.mem_append_left R i),i]
  have r : Uniform R false w := by
    intro x i
    have b : x ∉ L := fun h => (List.nodup_append.mp (nd.perm p)).2.2 x h x i rfl
    simp [w,p.mem_iff.mpr (List.mem_append_right L i),b]
  refine ⟨w,?_,l,r,by intro x i;simp [w,i]⟩
  have e : R.filter w = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x j
    obtain ⟨a,b⟩ := List.mem_filter.mp j
    rw [r x a] at b
    contradiction
  unfold num
  rw [(p.filter w).length_eq,List.filter_append,List.filter_eq_self.mpr l,e,List.append_nil]

theorem oddFace (s : Bits) (nd : U.Nodup) (p : U.Perm ([x,y,z,v] ++ R))
    (n : 5 ≤ U.length) (h : 1 ≤ num U s) (k : num U s < U.length) :
    ∃ w : Bits, num U s = num U w ∧ w x = true ∧ w y = false ∧ w z = w v ∧
      ∀ x, x ∉ U → s x = w x := by
  have len := p.length_eq
  simp at len
  by_cases t : num U s ≤ R.length + 1
  · let m := num U s - 1
    have a : U.Perm ((x :: R.take m) ++ (y :: z :: v :: R.drop m)) := by
      apply p.trans
      apply List.Perm.cons
      have e : (R.take m ++ [y,z,v]).Perm ([y,z,v] ++ R.take m) := List.perm_append_comm
      have b := e.symm.append_right (R.drop m)
      simpa [List.append_assoc] using b
    obtain ⟨w,b,c,d,e⟩ := plant s nd a
    refine ⟨w,by rw [b,List.length_cons,List.length_take];unfold m;omega,
      c x (by simp),d y (by simp),?_,e⟩
    rw [d z (by simp),d v (by simp)]
  let m := num U s - 3
  have a : U.Perm ((x :: z :: v :: R.take m) ++ (y :: R.drop m)) := by
    apply p.trans
    apply List.Perm.cons
    have e : ((z :: v :: R.take m) ++ y :: R.drop m).Perm (y :: ((z :: v :: R.take m) ++ R.drop m)) := List.perm_middle
    simpa using e.symm
  obtain ⟨w,b,c,d,e⟩ := plant s nd a
  refine ⟨w,by rw [b];simp only [List.length_cons,List.length_take];unfold m;omega,
    c x (by simp),d y (by simp),?_,e⟩
  rw [c z (by simp),c v (by simp)]
#print axioms oddFace
end Torque.PairMoves
