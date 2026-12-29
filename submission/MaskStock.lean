import MaskContact
namespace Torque.Mask
open PairMoves
variable {D Z : List Site} {a : Site} {s t : Bits} {b : Bool} {e : Hop} {l : List Hop}

def deficit (Z : List Site) (s : Bits) (b : Bool) :=
  if b then num Z s else Z.length - num Z s

theorem fullIff (Z : List Site) (s : Bits) (b : Bool) :
    deficit Z s b = 0 ↔ Uniform Z (!b) s := by
  rw [uniformCount,deficit,num]
  have k := List.length_filter_le s Z
  cases b <;> simp only [Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte]; omega

theorem reserve (z : Clear D) (bal : Balanced D) (w : WindowAt D a)
    (u : Reach (disk D) s) (d : sparse a s b) (g : Zone (PairMoves.beyond D a) Z)
    (n : Z.length ≤ 5) (h : 0 < deficit Z s b) :
    ∃ x, PairMoves.beyond D a x ∧ x ∉ Z ∧ s x = !b := by
  have nd : (nine a ++ Z).Nodup := List.nodup_append.mpr
    ⟨nineND _,g.nd,fun x j y k e => (g.sub y k).2 (e ▸ j)⟩
  have sub : nine a ++ Z ⊆ D := by
    intro x j
    exact (List.mem_append.mp j).elim (fun j => nineSub w j) (fun k => (g.sub x k).1)
  obtain ⟨R,m⟩ := pullList nd sub
  have y := (List.nodup_append.mp (z.nd.perm m)).2.2
  by_contra no
  have flat : Uniform R b s := by
    intro x i
    have a1 : x ∈ D := m.mem_iff.mpr (List.mem_append_right _ i)
    have k : x ∉ nine a ++ Z := fun j => y x j x i rfl
    simp only [List.mem_append,not_or] at k
    have v : s x ≠ !b := fun t => no ⟨x,⟨a1,k.1⟩,k.2,t⟩
    cases b <;> simpa using v
  obtain ⟨_,r⟩ := u
  have size := z.dozen bal
  have j := halfSize bal
  have ht := m.length_eq
  rw [List.length_append,List.length_append,show (nine a).length = 9 from rfl] at ht
  rw [r.count z.nd,(m.filter s).length_eq,List.filter_append,List.filter_append,
    List.length_append,List.length_append,(uniformCount _ _ _).mp flat] at j
  unfold sparse num at d
  unfold deficit num at h
  cases b <;> simp only [Bool.false_eq_true,↓reduceIte] at d h j <;> omega

theorem enterStock (g : Zone (PairMoves.beyond D a) Z)
    (h : PairMoves.beyond D a (src e)) (k : src e ∉ Z) (m : dst e ∈ Z)
    (v : t (src e) = !b) (d : 0 < deficit Z t b) :
    ∃ w l, Route (PairMoves.beyond D a) t w l ∧ deficit Z w b < deficit Z t b := by
  have r := g.sub _ m
  obtain ⟨x,l,p,u⟩ := PairMoves.prepare (s:=t) g.conn m b
    (fun i => by rw [i] at d;exact d) (fun i => by rw [i] at d;unfold deficit at d;simp at d;exact d)
  have n : num Z t = num Z x := p.count g.nd
  have i := (p.outside _ k).symm.trans v
  have j := subroute p g.sub
  cases b
  · have a1 : live (PairMoves.beyond D a) x e := ⟨h,r,i,u⟩
    refine ⟨_,_,j.app (.single a1),?_⟩
    simp only [deficit,Bool.false_eq_true,↓reduceIte,takeOne g.nd k m u,n] at d ⊢
    omega
  have a1 : live (PairMoves.beyond D a) x (rev e) := by
    rw [live,revSrc,revDst];exact ⟨r,h,u,i⟩
  refine ⟨_,_,j.app (.single a1),?_⟩
  have y := lose (e:=rev e) g.nd (by simpa using m) (by simpa using k) (s:=x) (by simpa using u)
  simp only [deficit,↓reduceIte,n];omega
#print axioms reserve
#print axioms enterStock
end Torque.Mask
