import PC8144
namespace Torque.Odd
open Spine
open scoped Classical
variable {D E : List Site} {a x : Site} {l : List Hop}

def levels (x v : Site) := side v.2 x.2
def aroundFace (f : Site → ℤ) (x : Site) :=
  f x + f (x.1-1,x.2) + f (x.1,x.2-1) + f (x.1-1,x.2-1)

theorem aboutOne (x : Site) (p : Hop) :
    pot p x + aroundFace (fun a => crossRay a p) x =
      levels x (dst p) - levels x (src p) := by
  obtain ⟨i,j⟩ := x
  obtain ⟨u,v,d⟩ := p
  cases d <;> simp [pot,aroundFace,crossRay,levels,src,dst,dx,dy,side,atRow] <;>
    split_ifs <;> omega

theorem about (x : Site) (l : List Hop) :
    potential l x + aroundFace (winding l) x = flux (levels x) l := by
  induction l with
  | nil => simp [potential,aroundFace,winding,flux]
  | cons p l ih =>
    have j := aboutOne x p
    simp only [potential,aroundFace,winding,List.map_cons,List.sum_cons,flux] at ih j ⊢
    omega

def incident (x a : Site) (l : List Hop) : ℤ := if x=a then winding l a else 0

theorem lookup (nd : D.Nodup) (sol : Solid D) (g : Ground D l) (c : Circulation l) (a : Site) :
    mass (fun v => incident v a l) D = winding l a := by
  have absent (E : List Site) (h : a ∉ E) : mass (fun v => incident v a l) E = 0 := by
    induction E with
    | nil => rfl
    | cons u E ih =>
      simp only [List.mem_cons,not_or] at h
      rw [mass,ih h.2];simp [incident,Ne.symm h.1]
  by_cases i : a ∈ D
  · have p := List.perm_cons_erase i
    rw [mass_perm _ p,mass,absent _ (List.nodup_cons.mp (nd.perm p)).1]
    simp [incident]
  rw [absent _ i,(exterior sol g c i).1]

def tile (l : List Hop) (a x : Site) :=
  aroundFace (fun v => incident a v l) x

theorem tileValue (a x : Site) (l : List Hop) :
    tile l a x = if vertexOf a x then winding l a else 0 := by
  have f (v) : incident a v l = if a=v then winding l a else 0 := by
    by_cases u : a=v
    · subst v;simp [incident]
    simp [incident,u]
  simp only [tile,aroundFace,f,vertexOf,Prod.ext_iff]
  split_ifs <;> omega

theorem potentials (nd : D.Nodup) (sol : Solid D) (g : Ground D l) (c : Circulation l) (x : Site) :
    potential l x + mass (fun a => tile l a x) D = 0 := by
  have r (E : List Site) : mass (fun a => tile l a x) E =
      aroundFace (fun v => mass (fun u => incident u v l) E) x := by
    induction E with
    | nil => simp [mass,aroundFace]
    | cons a E ih =>
      rw [mass,ih]
      simp only [tile,aroundFace,mass];omega
  rw [r,show (fun v => mass (fun u => incident u v l) D) = winding l from
    funext (lookup nd sol g c),about,c]
#print axioms potentials
end Torque.Odd
