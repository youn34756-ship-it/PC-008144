import Diameter
namespace Torque
variable {B : Board} {D : List Site}
def limit (D : List Site) := 2*(D.length * D.length)+1

theorem backLength (l : List Hop) : (retrace l).length = l.length := by simp [retrace]

theorem evLoop {l} (h : Route B color color l) : path (detector B) color l = cl h := by
  rw [detectRoute h,readBase h]

theorem shortGeneration (nd : D.Nodup) (c : Connected (disk D)) (g : Motion (disk D))
    (h : ∀ l, ∀ a : Route (disk D) color color l, l.length ≤ limit D →
      ∃ z : Int, cl a = z • g) (x : Motion (disk D)) : ∃ z : Int, x = z • g := by
  let B := disk D
  let F := detector B
  have aux (l : List Hop) {s m} (a : Route B s color l) (b : Route B color s m)
      (w : m.length ≤ D.length * D.length) :
      ∃ z : Int, path F color (m++l) = z • g := by
    induction l generalizing m s with
    | nil =>
      have j := b.app a
      rw [show F=detector B by rfl,evLoop j]
      exact h _ j (by simp [limit];omega)
    | cons p t ih =>
      obtain ⟨u,v⟩ := cutRoute a
      have q := b.app (.single u)
      obtain ⟨r,k,e⟩ := shortLead nd c (s:=step s p) ⟨_,q⟩
      have f := q.app k.back
      obtain ⟨z,d⟩ := h _ f (by rw [List.length_append,List.length_append,backLength]
                                simp [limit];omega)
      obtain ⟨y,j⟩ := ih v k e
      have rev := (Change.cancel k.back)
      rw [doubleBack] at rev
      have same := ((Change.same q).app rev).app (.same v)
      have eq := same.sound (detectorLaws B)
      have eq' : path F color ((m++[p]++retrace r)++(r++t)) = path F color (m++p::t) := by
        simpa only [List.append_assoc,List.nil_append,List.cons_append,F] using eq
      refine ⟨z+y,?_⟩
      rw [← eq',pathApp,f.ends,add_zsmul,j]
      exact congrArg (· + y • g) ((evLoop f).trans d)
  obtain ⟨L,k,rfl⟩ := ontoLoops B x
  have q := Route.loop (flattenLoop k)
  obtain ⟨z,j⟩ := aux _ q (.nil _ _) (by simp)
  exact ⟨z,(evLoop q).symm.trans j⟩

theorem criterion (nd : D.Nodup) (c : Connected (disk D)) (g : Motion (disk D))
    (one : twistHom nd g = 1 ∨ twistHom nd g = -1) :
    Complete nd ↔ ∀ l, ∀ a : Route (disk D) color color l, l.length ≤ limit D →
      ∃ z : Int, cl a = z • g := by
  have val (x : Int) : ∃ z : Int, twistHom nd (z • g) = x := by
    rcases one with j|j
    · exact ⟨x,by rw [map_zsmul,j,Int.zsmul_eq_mul];omega⟩
    · exact ⟨-x,by rw [map_zsmul,j,Int.zsmul_eq_mul];omega⟩
  constructor
  · intro a l b _
    obtain ⟨z,j⟩ := val (twistHom nd (cl b))
    exact ⟨z,a.1 j.symm⟩
  · intro h
    constructor
    · intro x y k
      obtain ⟨m,rfl⟩ := shortGeneration nd c g h x
      obtain ⟨n,rfl⟩ := shortGeneration nd c g h y
      rw [map_zsmul,map_zsmul,Int.zsmul_eq_mul,Int.zsmul_eq_mul] at k
      have a : m=n := by rcases one with j|j <;> rw [j] at k <;> omega
      rw [a]
    · intro x;obtain ⟨z,j⟩ := val x;exact ⟨_,j⟩
#print axioms criterion
end Torque
