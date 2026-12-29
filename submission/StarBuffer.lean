import StarFace
namespace Torque.Star
open PairMoves
variable {B : Board} {S : Shape} {A : Type} [AddGroup A] {f : Bits → Hop → A}
  {n u v i j k : ℕ} {s t w : Bits} {b : Bool} {p e : Hop} {l : List Hop}
  {E : Patch.Frame B n} {c : Fin n}
variable {L : List Site} {H : ℕ} {P : ℕ → Prop} {E' : Patch.Frame B S.n}
variable {D : List Site} {x y z w : Site}

def Buffer (S : Shape) (E : Patch.Frame B S.n) :=
  ∀ p, B (src p) → B (dst p) → ¬(src p ∈ sites E ∧ dst p ∈ sites E) →
    ∃ L : List Site, (∀ v, v ∈ L ↔ v ∈ sites E ∧ ¬hit p v) ∧ L.Nodup ∧
      Connected (disk L) ∧ 5 ≤ L.length ∧
      ∃ x y z w, Face S E x y z w ∧ Patch.Ring B x y z w ∧
        [x,y,z,w].Nodup ∧ [x,y,z,w] ⊆ L

theorem remains (v : live B s p) (i : ¬(src p ∈ sites E ∧ dst p ∈ sites E))
    (a : Mixed (disk (sites E)) s) (d : Mixed (disk (sites E)) (step s p))
    (h : ∀ x, x ∈ L ↔ x ∈ sites E ∧ ¬hit p x) : Mixed (disk L) s := by
  by_cases m : src p ∈ sites E
  · have j : dst p ∉ sites E := fun t => i ⟨m,t⟩
    obtain ⟨x,r,t⟩ := d.1
    obtain ⟨y,k,u⟩ := a.2
    have n : ¬hit p x := by
      rintro (rfl|rfl)
      · simp [step,hit,v.2.2.1] at t
      exact j r
    refine ⟨⟨x,(h x).mpr ⟨r,n⟩,by simpa [step,n] using t⟩,y,(h y).mpr ⟨k,?_⟩,u⟩
    rintro (rfl|rfl)
    · rw [v.2.2.1] at u;contradiction
    exact j k
  obtain ⟨x,r,t⟩ := a.1
  obtain ⟨y,k,u⟩ := d.2
  have n : ¬hit p y := by
    rintro (rfl|rfl)
    · exact m k
    simp [step,hit,v.2.2.2] at u
  refine ⟨⟨x,(h x).mpr ⟨r,?_⟩,t⟩,y,(h y).mpr ⟨k,n⟩,by simpa [step,n] using u⟩
  rintro (rfl|rfl)
  · exact m r
  rw [v.2.2.2] at t;contradiction

theorem arrange (nd : L.Nodup) (cn : Connected (disk L)) (len : 5 ≤ L.length)
    (u : Mixed (disk L) s) (o : Face S E' x y z w) (g : Patch.Ring B x y z w)
    (n : [x,y,z,w].Nodup) (q : [x,y,z,w] ⊆ L) :
    ∃ t l, Route (disk L) s t l ∧ ∃ x y z w, Face S E' x y z w ∧ Patch.Ring B x y z w ∧
      Mask.special t x y z w ∧ [x,y,z,w] ⊆ L := by
  obtain ⟨⟨a,i,r⟩,b,j,k⟩ := u
  have lo : 1 ≤ num L s := List.length_pos_of_mem (List.mem_filter.mpr ⟨i,r⟩)
  have hi : num L s < L.length := by
    by_contra no
    have t := List.filter_eq_self.mp ((List.filter_sublist (l:=L) (p:=s)).eq_of_length_le
      (Nat.le_of_not_lt no)) b j
    rw [k] at t;contradiction
  obtain ⟨_,e⟩ := pullList n q
  obtain ⟨t,m,h₁,h₂,h₃,h₄⟩ := oddFace s nd e len lo hi
  obtain ⟨l,v,_⟩ := diameter nd cn m h₄
  cases a : t z
  · exact ⟨_,_,v,x,y,z,w,o,g,⟨by simp [h₁,h₂],h₂.trans a.symm,h₃⟩,q⟩
  refine ⟨_,_,v,y,z,w,x,o.next,g.rot,⟨by simp [h₂,a],h₃,h₃.symm.trans (a.trans h₁.symm)⟩,?_⟩
  intro p t
  apply q
  simp at t ⊢;tauto
#print axioms arrange
end Torque.Star
