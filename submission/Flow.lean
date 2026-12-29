import Twist

namespace Torque
abbrev Site := Int × Int

def src (p : Hop) : Site := (p.x,p.y)
def dst (p : Hop) : Site := (p.x + dx p.d,p.y + dy p.d)

def mass (f : Site → Int) : List Site → Int
  | [] => 0
  | x :: t => f x + mass f t

theorem mass_perm (f : Site → Int) {s t : List Site} (h : s.Perm t) :
    mass f s = mass f t := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [mass,ih]
  | swap => simp only [mass]; omega
  | trans _ _ a b => exact a.trans b

/-- Entries are stored from top to bottom as in score. A list of
occupied sites may be permuted before and after an update. -/
inductive Walk : List Site → List Hop → List Site → Prop where
  | stop (s) : Walk s [] s
  | hop {s l t u a} (p : Hop) (past : Walk s l t)
      (take : t.Perm (src p :: a)) (put : u.Perm (dst p :: a))
      (empty : dst p ∉ a) : Walk s (p::l) u

def flux (f : Site → Int) : List Hop → Int
  | [] => 0
  | p::l => f (dst p) - f (src p) + flux f l

theorem telescope {s l t} (h : Walk s l t) (f : Site → Int) :
    flux f l = mass f t - mass f s := by
  induction h with
  | stop => simp [flux]
  | hop p past take put empty ih =>
    rw [flux, ih, mass_perm f take, mass_perm f put,mass,mass]
    omega

/-- The potential of a single directed segment on a horizontal row.
The endpoint convention assigns zero when the abscissas coincide. -/
def side (x u : Int) : Int := if x < u then -1 else if u < x then 1 else 0
def atRow (y v : Int) : Int := if y = v then 1 else 0

def pot (q : Hop) (v : Site) : Int :=
  side v.1 q.x * (dy q.d * (atRow v.2 q.y + atRow v.2 (q.y + dy q.d)))

def border (x y : Int) (v : Site) : Int :=
  side x v.1 * (atRow y v.2 + atRow (y+1) v.2)

theorem east (x y : Int) (q : Hop) :
    pot q (x+1,y) - pot q (x,y) = det ⟨x,y,.east⟩ q := by
  obtain ⟨a,b,d⟩ := q
  cases d <;> simp [pot,det,dx,dy,common,touches,atRow,side] <;> split_ifs <;> omega

theorem north (x y : Int) (q : Hop) :
    pot q (x,y+1) - pot q (x,y) =
      det ⟨x,y,.north⟩ q + (border x y (src q) - border x y (dst q)) := by
  obtain ⟨a,b,d⟩ := q
  cases d <;>
    simp [pot,border,src,dst,det,dx,dy,common,touches,atRow,side] <;>
    grind

end Torque
