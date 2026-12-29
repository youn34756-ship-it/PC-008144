import Pocket
namespace Torque.Prune
variable {B : Board} {D S : List Site} {e : Hop} {u v x y z : Site}

def radius (u v : Site) := (u.1-v.1).natAbs + (u.2-v.2).natAbs

theorem nearOne : adjacentTo u v ↔ radius u v = 1 := by
  constructor
  · rintro ⟨⟨a,b,d⟩,rfl,rfl⟩
    cases d <;> simp [radius,src,dst,dx,dy]
  obtain ⟨i,j⟩ := u
  obtain ⟨k,l⟩ := v
  simp only [radius]
  intro h
  by_cases a : i < k
  · exact ⟨⟨i,j,.east⟩,rfl,by simp [dst,dx,dy];omega⟩
  by_cases b : k < i
  · exact ⟨⟨i,j,.west⟩,rfl,by simp [dst,dx,dy];omega⟩
  by_cases c : j < l
  · exact ⟨⟨i,j,.north⟩,rfl,by simp [dst,dx,dy];omega⟩
  exact ⟨⟨i,j,.south⟩,rfl,by simp [dst,dx,dy];omega⟩

theorem furthest (o : Site) {L : List Site} (h : ∃ v, v ∈ L) :
    ∃ x ∈ L, ∀ y ∈ L, radius o y ≤ radius o x := by
  induction L with
  | nil => simp at h
  | cons a L ih =>
    by_cases k : ∃ v, v ∈ L
    · obtain ⟨x,i,m⟩ := ih k
      rcases le_total (radius o a) (radius o x) with p|p
      · exact ⟨x,List.mem_cons_of_mem _ i,by
          intro v l;rcases List.mem_cons.mp l with rfl|r;exact p;exact m _ r⟩
      exact ⟨a,List.mem_cons_self ..,by
        intro v l;rcases List.mem_cons.mp l with rfl|r;exact le_rfl;exact (m _ r).trans p⟩
    exact ⟨a,List.mem_cons_self ..,by
      intro v l;rw [(List.mem_cons.mp l).resolve_right (fun t => k ⟨v,t⟩)]⟩

def Extreme (B : Board) (x : Site) :=
  (∃ a, adjacentTo x a ∧ ¬B a) ∧
  ∀ y z, B y → B z → adjacentTo x y → adjacentTo x z → y ≠ z →
    ∀ v, B v → adjacentTo x v → v=y ∨ v=z

theorem twoDirections (o : Site)
    (h : ∀ v, B v → adjacentTo x v → radius o v ≤ radius o x) :
    Extreme B x := by
  have directions : ∃ a b c, adjacentTo x c ∧ radius o x < radius o c ∧
      ∀ v, B v → adjacentTo x v → v=a ∨ v=b := by
    obtain ⟨i,j⟩ := x
    obtain ⟨k,l⟩ := o
    let a := (if k < i then i-1 else i+1,j)
    let b := (i,if l < j then j-1 else j+1)
    let c := (if k < i then i+1 else i-1,j)
    refine ⟨a,b,c,?_,?_,?_⟩
    · simp only [nearOne,c,radius];split <;> omega
    · simp only [c,radius];split <;> omega
    intro v m d
    have g := h v m d
    rw [nearOne] at d
    simp only [radius,a,b,Prod.ext_iff] at d g ⊢
    split_ifs <;> omega
  obtain ⟨a,b,c,d,i,j⟩ := directions
  refine ⟨⟨c,d,fun m => i.not_ge (h c m d)⟩,?_⟩
  intro y z u v g k l w n p
  have r := j y u g
  have s := j z v k
  have t := j w n p
  grind

theorem Pocket.extreme (a : Pocket D S e) : ∃ x ∈ S, Extreme (disk D) x := by
  obtain ⟨x,m,k⟩ := furthest (src e) a.existsSite
  have n : src e ≠ x := fun q => a.avoids x m (.inl q)
  have p : 1 ≤ radius (src e) x := by
    rw [Ne,Prod.ext_iff] at n
    unfold radius
    omega
  refine ⟨_,m,twoDirections (src e) ?_⟩
  intro v i h
  rcases a.bound x m v i h with t|t
  · exact k _ t
  rcases t with rfl|rfl
  · simp [radius]
  rw [nearOne.mp (show adjacentTo (src e) (dst e) from ⟨e,rfl,rfl⟩)]
  exact p
#print axioms Pocket.extreme
end Torque.Prune
