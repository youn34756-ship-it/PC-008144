import OddFlux
namespace Torque.Odd
open Spine Prune
open scoped Classical
variable {D E : List Site} {a x : Site} {l : List Hop}

theorem matchTile (nd : D.Nodup) (sol : Solid D) (g : Ground D l) (c : Circulation l) (a : Site) :
    mass (tile l a) (D.filter color) = mass (tile l a) (D.filter (fun v => !color v)) := by
  by_cases m : winding l a=0
  · have no (E : List Site) : mass (tile l a) E=0 := by
      induction E with
      | nil => rfl
      | cons u E ih => rw [mass,tileValue,ih];simp [m]
    rw [no,no]
  have h := filled sol g c m
  let y := (a.1+1,a.2)
  let z := (a.1+1,a.2+1)
  let w := (a.1,a.2+1)
  have u := square h
  have n : [a,y,z,w].Nodup := by cases a;simp [y,z,w]
  have r : [a,y,z,w] ⊆ D := by
    simp [List.cons_subset,h.1,show y ∈ D from u.two,show z ∈ D from u.three,show w ∈ D from u.four]
  obtain ⟨L,e⟩ := pullList n r
  have off (E : List Site) (i : E ⊆ L) : mass (tile l a) E=0 := by
    induction E with
    | nil => rfl
    | cons x E ih =>
      obtain ⟨v,j⟩ := List.cons_subset.mp i
      have b : ¬vertexOf a x := by
        intro t
        apply (List.nodup_append.mp (nd.perm e)).2.2 x _ x v rfl
        rcases t with rfl|rfl|rfl|rfl <;> simp [y,z,w]
      rw [mass,tileValue,ite_eq_right b,ih j,add_zero]
  have zero (f : Bits) : mass (tile l a) (L.filter f)=0 := off _ List.filter_sublist.subset
  have g : color y = !color a := oppositeCol u.ab
  have j : color z = !color y := oppositeCol u.bc
  have k : color w = !color a := oppositeCol (nearSwap u.da)
  rw [mass_perm _ (e.filter color),mass_perm _ (e.filter (fun v => !color v))]
  cases v : color a <;> simp [mass,zero,j,g,k,v,tileValue,vertexOf,y,z,w]

theorem evenMass (nd : D.Nodup) (sol : Solid D) (g : Ground D l) (c : Circulation l) :
    mass (potential l) (D.filter color) = mass (potential l) (D.filter (fun v => !color v)) := by
  have sum (E : List Site) (f g : Site → ℤ) :
      mass (fun v => f v + g v) E = mass f E + mass g E := by
    induction E with
    | nil => rfl
    | cons x E ih => rw [mass,ih,mass,mass];omega
  have all (E : List Site) :
      mass (fun x => mass (fun a => tile l a x) E) (D.filter color) =
      mass (fun x => mass (fun a => tile l a x) E) (D.filter (fun v => !color v)) := by
    induction E with
    | nil =>
      have zero (F : List Site) : mass (fun _ => 0) F = 0 := by
        induction F with
        | nil => rfl
        | cons x F ih => rw [mass,ih,add_zero]
      simp [mass,zero]
    | cons a E ih =>
      simp only [mass]
      rw [sum,sum,matchTile nd sol g c a,ih]
  have eq (E : List Site) : mass (potential l) E + mass (fun x => mass (fun a => tile l a x) D) E = 0 := by
    induction E with
    | nil => rfl
    | cons x E ih => rw [mass,mass];have := potentials nd sol g c x;omega
  have v := eq (D.filter color)
  rw [all D] at v
  have := eq (D.filter fun v => !color v)
  omega
#print axioms evenMass
end Torque.Odd
