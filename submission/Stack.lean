import Flow

namespace Torque

def potential (l : List Hop) (v : Site) := (l.map (fun p => pot p v)).sum

theorem hgrad (l : List Hop) (x y : Int) :
    potential l (x+1,y) - potential l (x,y) = against ⟨x,y,.east⟩ l := by
  induction l with
  | nil => simp [potential,against]
  | cons q l ih =>
    have eq := east x y q
    unfold potential at *
    simp only [List.map_cons,List.sum_cons,against]
    omega

theorem vgrad (l : List Hop) (x y : Int) :
    potential l (x,y+1) - potential l (x,y) =
      against ⟨x,y,.north⟩ l - flux (border x y) l := by
  induction l with
  | nil => simp [potential,against,flux]
  | cons q l ih =>
    have eq := north x y q
    unfold potential at *
    simp only [List.map_cons,List.sum_cons,against,flux]
    omega

theorem gradient {s l} (h : Walk s l s) (p : Hop) :
    against p l = potential l (dst p) - potential l (src p) := by
  have V (x y : Int) :
      potential l (x,y+1) - potential l (x,y) = against ⟨x,y,.north⟩ l := by
    rw [vgrad, telescope h, Int.sub_self,Int.sub_zero]
  obtain ⟨x,y,d⟩ := p
  cases d with
  | east => simpa [dst,src,dx,dy] using (hgrad l x y).symm
  | north => simpa [dst,src,dx,dy] using (V x y).symm
  | west =>
    have t := revAg ⟨x + -1,y,.east⟩ l
    rw [← hgrad] at t
    simp [rev,opp,dx,dy] at t
    simp [dst,src,dx,dy]
    rw [show x + -1 + 1 = x by omega] at t
    omega
  | south =>
    have t := revAg ⟨x,y + -1,.north⟩ l
    rw [← V] at t
    simp [rev,opp,dx,dy] at t
    simp [dst,src,dx,dy]
    rw [show y + -1 + 1 = y by omega] at t
    omega

theorem crossFlux {s l} (h : Walk s l s) (u : List Hop) :
    cross u l = flux (potential l) u := by
  induction u with
  | nil => rfl
  | cons q t ih => rw [cross,flux,ih,gradient h]

theorem stack {s t l u} (h : Walk s l s) (g : Walk t u t) :
    score (u ++ l) = score u + score l := by
  rw [scoreApp,crossFlux h,telescope g,Int.sub_self,Int.add_zero]

def inFace (v : Site) := inside v.1 v.2

theorem entries {s t l} (h : Walk s l t) :
    net l = mass inFace t - mass inFace s := by
  rw [← telescope h]
  have e (w : List Hop) : net w = flux inFace w := by
    induction w with
    | nil => rfl
    | cons p r ih => rw [net,flux,ih]; rfl
  exact e l

theorem turnAtOne {s t l} (h : Walk s l t)
    (base : mass inFace s = 2) (one : mass inFace t = 1) :
    score (retrace l ++ (turn.reverse ++ l)) = -4 := by
  apply turnTwist
  rw [entries h,base,one]
  decide

theorem turnAtThree {s t l} (h : Walk s l t)
    (base : mass inFace s = 2) (three : mass inFace t = 3) :
    score (retrace l ++ (hole.reverse ++ l)) = -4 := by
  apply holeTwist
  rw [entries h,base,three]
  decide

#print axioms stack
#print axioms turnAtOne
#print axioms turnAtThree
end Torque
