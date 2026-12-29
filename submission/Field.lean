import StackCylinder
import Mathlib.Algebra.Group.Int.Defs

namespace Torque
/-- The vertical component of the row potential, with no contribution
from a horizontal step. -/
theorem partialGradient (l : List Hop) (p : Hop) :
    against p l = potential l (dst p) - potential l (src p) - flux (pot p) l := by
  have V (x y : Int) : against ⟨x,y,.north⟩ l =
      potential l (x,y+1) - potential l (x,y) - flux (pot ⟨x,y,.north⟩) l := by
    have e : flux (pot ⟨x,y,.north⟩) l = -flux (border x y) l := by
      have k (v : Site) : pot ⟨x,y,.north⟩ v = -border x y v := by
        simp [pot,border,dy,side,atRow]
        split_ifs <;> omega
      induction l with
      | nil => simp [flux]
      | cons q r ih => rw [flux,flux,k,k,ih];omega
    rw [e,vgrad];omega
  have H (x y : Int) : flux (pot ⟨x,y,.east⟩) l = 0 := by
    clear V
    induction l with
    | nil => rfl
    | cons q r ih => rw [flux,ih];simp [pot,dy]
  have revpot (q : Hop) : flux (pot (rev q)) l = -flux (pot q) l := by
    have k (v : Site) : pot (rev q) v = -pot q v := by
      obtain ⟨x,y,d⟩ := q
      cases d <;> simp [pot,rev,opp,dy,dx,add_comm,side] <;> split_ifs <;> omega
    clear V H
    induction l with
    | nil => simp [flux]
    | cons q r ih => rw [flux,flux,k,k,ih];omega
  have R (q : Hop) (h : against q l =
      potential l (dst q) - potential l (src q) - flux (pot q) l) :
      against (rev q) l = potential l (dst (rev q)) - potential l (src (rev q)) -
        flux (pot (rev q)) l := by
    rw [revAg,revpot,h]
    have e : dst (rev q) = src q := by simp [dst,src,rev,revX,revY]
    rw [e,show src (rev q) = dst q by rfl];omega
  have E (x y : Int) : against ⟨x,y,.east⟩ l =
      potential l (dst ⟨x,y,.east⟩) - potential l (src ⟨x,y,.east⟩) -
      flux (pot ⟨x,y,.east⟩) l := by
    rw [H];simp [dst,src,dx,dy,hgrad]
  have N (x y : Int) : against ⟨x,y,.north⟩ l =
      potential l (dst ⟨x,y,.north⟩) - potential l (src ⟨x,y,.north⟩) -
      flux (pot ⟨x,y,.north⟩) l := by simpa [src,dst,dx,dy] using V x y
  obtain ⟨x,y,d⟩ := p
  cases d with
  | east => exact E x y
  | north => exact N x y
  | west => simpa [rev,opp,dx,dy] using R _ (E (x-1) y)
  | south => simpa [rev,opp,dx,dy] using R _ (N x (y-1))

theorem totalInc (l : List Hop) (p : Hop) (s : List Site) :
    mass (potential (p::l)) s = mass (pot p) s + mass (potential l) s := by
  induction s with
  | nil => simp [mass]
  | cons v t ih =>
    rw [mass,mass,mass,ih];simp only [potential,List.map_cons,List.sum_cons];omega

def weight (D : List Site) (s : Bits) (p : Hop) :=
  mass (pot p) (D.filter color) - mass (pot p) (D.filter s)

theorem rowEndpoints (p : Hop) : pot p (src p) = 0 ∧ pot p (dst p) = 0 := by
  obtain ⟨x,y,d⟩ := p
  cases d <;> simp [src,dst,dx,dy,pot,side]


variable {D : List Site}
theorem one_mass (nd : D.Nodup) {s p} (h : live (disk D) s p) (f : Site → Int) :
    mass f (D.filter (step s p)) - mass f (D.filter s) = f (dst p) - f (src p) := by
  obtain ⟨a,t,u,_⟩ := oneStep nd h
  rw [mass_perm _ t,mass_perm _ u,mass,mass];omega

def boundaryTerm (D : List Site) (s : Bits) (l : List Hop) :=
  mass (potential l) (D.filter s) - mass (potential l) (D.filter color)

theorem fieldStep (nd : D.Nodup) {s p l} (h : live (disk D) s p)
    (k : Walk (D.filter color) l (D.filter s)) :
    score (p::l) - boundaryTerm D (step s p) (p::l) =
    score l - boundaryTerm D s l + 2 * weight D s p := by
  unfold boundaryTerm weight
  rw [score,partialGradient,telescope k,totalInc,totalInc]
  have m := one_mass nd h (pot p)
  rw [(rowEndpoints p).1,(rowEndpoints p).2] at m
  have n := one_mass nd h (potential l)
  omega

theorem fieldPath (nd : D.Nodup) {s l r} (h : ready (disk D) s l)
    (k : Walk (D.filter color) r (D.filter s)) :
    score (l.reverse ++ r) - boundaryTerm D (go s l) (l.reverse ++ r) =
    score r - boundaryTerm D s r + 2 * path (weight D) s l := by
  induction l generalizing r s with
  | nil => simp [path,go]
  | cons p t ih =>
    rw [ready] at h
    obtain ⟨a,u,v,w⟩ := oneStep nd h.1
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append,path]
    change score _ - boundaryTerm D (go (step s p) t) _ = _
    rw [ih h.2 (Walk.hop p k u v w),fieldStep nd h.1 k];omega

theorem fieldLoop (nd : D.Nodup) {l} (h : Loop (disk D) l) :
    score l.reverse = 2 * path (weight D) color l := by
  have m := fieldPath nd h.1 (Walk.stop _)
  have e : D.filter (go color l) = D.filter color := List.filter_congr h.2
  simp [boundaryTerm,e,score] at m
  exact m

#print axioms fieldLoop
end Torque
