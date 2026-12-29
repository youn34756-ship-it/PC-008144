import SpineCap9
import SpineCap10
import SpineCap12
namespace Torque.Spine
open Prune
variable {D E F : List Site} {o w x y z : Site} {p q r t : Hop}
variable {a b c f g : Site} {P : Site → Prop}
variable {base : Patch.Faces}
open PairMoves
open Torque.Star
variable {n k : ℕ} {Z : Patch.Frame (disk D) n} {L U W : List Site}

variable {S : Shape} {Y : Patch.Frame (disk D) S.n}
def Accurate (S : Shape) (Y : Patch.Frame (disk D) S.n) :=
  ∀ i j, adjacentTo (Y.pt i) (Y.pt j) ↔ Mask.edge i.val j.val ∈ S.edges

theorem Accurate.embed (m : Accurate S Y)
    (e : ∀ a ∈ S.edges, ∃ i j : Fin S.n, a=Mask.edge i.val j.val) :
    Patch.Embeds Y S.edges := by
  intro a h
  obtain ⟨i,j,rfl⟩ := e a h
  exact ⟨i,j,(m i j).mpr h,rfl⟩

def grown (edges : List ℕ) : List (Fin n) → Bool
  | [] => true
  | i::t => (t.isEmpty || t.any (fun j => decide (Mask.edge i.val j.val ∈ edges))) && grown edges t

theorem grownConn (m : Accurate S Y) {T : List (Fin S.n)} (r : grown S.edges T) :
    Connected (disk (T.map Y.pt)) := by
  induction T with
  | nil => intro _ _ _ h; simp [disk] at h
  | cons i t ih =>
    rw [grown,Bool.and_eq_true,Bool.or_eq_true] at r
    have ih' := connIff.mp (ih r.2)
    rw [List.map_cons,connIff]
    intro P h
    have k : ConstantEdges (disk (t.map Y.pt)) P :=
      fun _ _ a b => h (List.mem_cons_of_mem _ a) (List.mem_cons_of_mem _ b)
    have u (x) (a : x ∈ t.map Y.pt) : P (Y.pt i) ↔ P x := by
      rcases r.1 with e|e
      · simp at e
        simp [e] at a
      obtain ⟨j,v,w⟩ := List.any_eq_true.mp e
      have b := List.mem_map_of_mem (f:=Y.pt) v
      exact (h (List.mem_cons_self ..) (List.mem_cons_of_mem _ b)
        ((m _ _).mpr (of_decide_eq_true w))).trans (ih' P k _ b x a)
    intro x a y b
    rw [disk,List.mem_cons] at a b
    rcases a with rfl|a <;> rcases b with rfl|b
    · rfl
    · exact u _ b
    · exact (u _ a).symm
    exact ih' P k _ a _ b

theorem portCut (i : disk D (src p)) (j : disk D (dst p))
    (k : ¬(src p ∈ sites Z ∧ dst p ∈ sites Z)) :
    ∃ c : ℕ, (c=n ∨ ∃ b, Port Z b ∧ b.val=c) ∧ ∀ b, hit p (Z.pt b) ↔ b.val=c := by
  rw [Star.mem,Star.mem] at k
  by_cases h : ∃ b, Z.pt b=src p
  · have o := fun g => k ⟨h,g⟩
    obtain ⟨b,r⟩ := h
    refine ⟨_,.inr ⟨b,⟨rev p,by rw [Slot,revSrc,revDst];exact ⟨⟨j,o⟩,r.symm⟩⟩,rfl⟩,?_⟩
    intro l
    have t : dst p ≠ Z.pt l := fun e => o ⟨l,e.symm⟩
    simp [hit,t,← r,Z.inj.eq_iff,Fin.ext_iff,eq_comm]
  by_cases u : ∃ b, Z.pt b=dst p
  · obtain ⟨b,r⟩ := u
    refine ⟨_,.inr ⟨b,⟨p,⟨i,h⟩,r.symm⟩,rfl⟩,?_⟩
    intro l
    have t : src p ≠ Z.pt l := fun e => h ⟨l,e.symm⟩
    simp [hit,t,← r,Z.inj.eq_iff,Fin.ext_iff,eq_comm]
  refine ⟨n,.inl rfl,fun l => iff_of_false ?_ (Nat.ne_of_lt l.isLt)⟩
  rintro (e|e)
  · exact h ⟨l,e.symm⟩
  exact u ⟨l,e.symm⟩
def Remnant (S : Shape) (c : ℕ) :=
  ∃ (T : List (Fin S.n)) (i j k l : Fin S.n),
    (∀ b, b ∈ T ↔ b.val≠c) ∧ T.Nodup ∧ grown S.edges T ∧ 5 ≤ T.length ∧
    (i.val,j.val,k.val,l.val) ∈ S.faces ∧
    Mask.edge i.val j.val ∈ S.edges ∧ Mask.edge j.val k.val ∈ S.edges ∧
    Mask.edge k.val l.val ∈ S.edges ∧ Mask.edge l.val i.val ∈ S.edges ∧
    [i,j,k,l].Nodup ∧ i ∈ T ∧ j ∈ T ∧ k ∈ T ∧ l ∈ T

theorem Accurate.buffer (m : Accurate S Y) {gates : List ℕ}
    (p : ∀ i, Port Y i → i.val ∈ gates)
    (test : ∀ c ∈ S.n::gates, Remnant S c) : Buffer S Y := by
  intro q i j a
  obtain ⟨c,v,h⟩ := portCut i j a
  have u : c ∈ S.n::gates := by
    rw [List.mem_cons]
    rcases v with r|⟨b,t,rfl⟩
    · exact .inl r
    exact .inr (p b t)
  obtain ⟨T,b,e,f,g,r,n,s,t,o,l₁,l₂,l₃,l₄,z,j₁,j₂,j₃,j₄⟩ := test c u
  refine ⟨T.map Y.pt,?_,n.map Y.inj,grownConn m s,by simpa using t,
    Y.pt b,Y.pt e,Y.pt f,Y.pt g,⟨_,_,_,_,rfl,rfl,rfl,rfl,.inl o⟩,
    ⟨Y.sub _,Y.sub _,Y.sub _,Y.sub _,(m _ _).mpr l₁,(m _ _).mpr l₂,
     (m _ _).mpr l₃,(m _ _).mpr l₄,?_,?_⟩,z.map Y.inj,?_⟩
  · intro x
    rw [Star.mem,List.mem_map]
    constructor
    · rintro ⟨d,y,rfl⟩
      exact ⟨⟨_,rfl⟩,fun a => (r d).mp y ((h d).mp a)⟩
    rintro ⟨⟨d,rfl⟩,w⟩
    exact ⟨d,(r d).mpr (fun a => w ((h d).mpr a)),rfl⟩
  · simp at z;exact Y.inj.ne (by tauto)
  · simp at z;exact Y.inj.ne (by tauto)
  intro x w
  simp at w
  rcases w with rfl|rfl|rfl|rfl <;> exact List.mem_map_of_mem (by assumption)

theorem plenty (h : 3≤n) : Outer.rich (disk (sites Z)) := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  let c : Fin n := ⟨2,by omega⟩
  intro x y
  have u : Z.pt a ≠ Z.pt b := Z.inj.ne (by simp [a,b])
  have v : Z.pt a ≠ Z.pt c := Z.inj.ne (by simp [a,c])
  have w : Z.pt b ≠ Z.pt c := Z.inj.ne (by simp [b,c])
  by_contra! no
  have f (i) := no (Z.pt i) ((Star.mem _ _).mpr ⟨i,rfl⟩)
  by_cases l : Z.pt a=x
  · exact w ((f b (fun e => u (l.trans e.symm))).trans (f c (fun e => v (l.trans e.symm))).symm)
  by_cases r : Z.pt b=x
  · exact v ((f a l).trans (f c (fun e => w (r.trans e.symm))).symm)
  exact u ((f a l).trans (f b r).symm)

theorem splitOff (Z : Patch.Frame (disk D) n) (nd : D.Nodup) :
    ∃ L, D.Perm (sites Z ++ L) ∧ Exterior Z L := by
  obtain ⟨L,e⟩ := pullList (Star.nodup Z) (Star.sub Z)
  obtain ⟨_,l,a⟩ := List.nodup_append.mp (e.nodup_iff.mp nd)
  refine ⟨L,e,l,funext fun x => propext ?_⟩
  simp only [Star.out,disk,← Star.mem,e.mem_iff,List.mem_append]
  exact ⟨fun h => h.1.resolve_left h.2,fun h => ⟨.inr h,fun b => a x b x h rfl⟩⟩
#print axioms Accurate.buffer
end Torque.Spine
