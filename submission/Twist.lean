import Mathlib.Algebra.Group.Basic

/-! Local torque of a turn, measured in quarter units. The reference face is the
unit square with southwest corner at the origin. A directed hop has the same
vector at both endpoints, with zero contribution at every other vertex. -/
namespace Torque

inductive Dir where
  | east | north | west | south
def dx : Dir → Int
  | .east => 1
  | .west => -1
  | _ => 0
def dy : Dir → Int
  | .north => 1
  | .south => -1
  | _ => 0

structure Hop where
  x : Int
  y : Int
  d : Dir

def inside (x y : Int) : Int := if 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1 then 1 else 0
def gain (p : Hop) : Int :=
  inside (p.x + dx p.d) (p.y + dy p.d) - inside p.x p.y

def touches (p : Hop) (x y : Int) : Prop :=
  (p.x = x ∧ p.y = y) ∨ (p.x + dx p.d = x ∧ p.y + dy p.d = y)
instance (p : Hop) (x y : Int) : Decidable (touches p x y) := by
  unfold touches; infer_instance

def common (upper lower : Hop) : Prop :=
  touches lower upper.x upper.y ∨
  touches lower (upper.x + dx upper.d) (upper.y + dy upper.d)
instance (p q : Hop) : Decidable (common p q) := by
  unfold common; infer_instance

def det (p q : Hop) : Int :=
  if common p q then dx p.d * dy q.d - dy p.d * dx q.d else 0

def southEdge : Hop := ⟨0,0,.east⟩
def eastEdge : Hop := ⟨1,0,.north⟩
def northEdge : Hop := ⟨1,1,.west⟩
def westEdge : Hop := ⟨0,1,.south⟩

def pairing (p : Hop) : Int :=
  det southEdge p + det eastEdge p + det northEdge p + det westEdge p

theorem netEntry (p : Hop) : pairing p = gain p := by
  obtain ⟨x,y,d⟩ := p
  cases d <;>
    simp [pairing, det, common, touches, gain, inside, southEdge, eastEdge,
      northEdge, westEdge, dx, dy] <;>
    split_ifs <;> omega

def against (p : Hop) : List Hop → Int
  | [] => 0
  | q :: qs => det p q + against p qs
def score : List Hop → Int
  | [] => 0
  | p :: ps => against p ps + score ps

def turn : List Hop := [southEdge,eastEdge,northEdge,westEdge]
def hole : List Hop := [⟨1,0,.west⟩,⟨1,1,.south⟩,⟨0,1,.east⟩,⟨0,0,.north⟩]

-- The list order is from top to bottom.
theorem particleScore : score turn.reverse = -2 := by decide
theorem holeScore : score hole.reverse = -2 := by decide

def opp : Dir → Dir
  | .east => .west
  | .north => .south
  | .west => .east
  | .south => .north

def rev (p : Hop) : Hop := ⟨p.x + dx p.d,p.y + dy p.d,opp p.d⟩
theorem revX (d : Dir) : dx (opp d) = -dx d := by cases d <;> rfl
theorem revY (d : Dir) : dy (opp d) = -dy d := by cases d <;> rfl
theorem sameSupport (p q : Hop) : common (rev p) q ↔ common p q := by
  simp only [common, rev, revX, revY, Int.add_neg_cancel_right]; exact or_comm

theorem symmetric (p q : Hop) : common p q ↔ common q p := by
  unfold common touches
  constructor <;> rintro ((⟨x,y⟩ | ⟨x,y⟩) | (⟨x,y⟩ | ⟨x,y⟩))
  · exact .inl (.inl ⟨x.symm,y.symm⟩)
  · exact .inr (.inl ⟨x.symm,y.symm⟩)
  · exact .inl (.inr ⟨x.symm,y.symm⟩)
  · exact .inr (.inr ⟨x.symm,y.symm⟩)
  · exact .inl (.inl ⟨x.symm,y.symm⟩)
  · exact .inr (.inl ⟨x.symm,y.symm⟩)
  · exact .inl (.inr ⟨x.symm,y.symm⟩)
  · exact .inr (.inr ⟨x.symm,y.symm⟩)

theorem revDet (p q : Hop) : det (rev p) q = -det p q := by
  unfold det
  simp only [sameSupport, show (rev p).d = opp p.d from rfl, revX, revY, Int.neg_mul]
  split <;> omega

theorem skew (p q : Hop) : det p q = -det q p := by
  unfold det
  simp only [symmetric p q, Int.mul_comm (dx p.d), Int.mul_comm (dy p.d)]
  split <;> omega

def cross : List Hop → List Hop → Int
  | [],_ => 0
  | p :: ps,qs => against p qs + cross ps qs
def net : List Hop → Int
  | [] => 0
  | p :: ps => gain p + net ps
def retrace (ps : List Hop) := ps.reverse.map rev

theorem agApp (p : Hop) (l r : List Hop) :
    against p (l ++ r) = against p l + against p r := by
  induction l with
  | nil => simp [against]
  | cons q l ih => simp only [List.cons_append,against,ih]; omega

theorem crossL (l m r : List Hop) :
    cross (l ++ m) r = cross l r + cross m r := by
  induction l with
  | nil => simp [cross]
  | cons p l ih => simp only [List.cons_append,cross,ih]; omega

theorem crossR (l m r : List Hop) :
    cross l (m ++ r) = cross l m + cross l r := by
  induction l with
  | nil => simp [cross]
  | cons p l ih => simp only [cross,agApp,ih]; omega

theorem scoreApp (l r : List Hop) :
    score (l ++ r) = score l + score r + cross l r := by
  induction l with
  | nil => simp [score,cross]
  | cons p l ih =>
    simp only [List.cons_append,score,agApp,cross,ih]; omega

theorem revAg (p : Hop) (l : List Hop) : against (rev p) l = -against p l := by
  induction l with
  | nil => rfl
  | cons q l ih => simp only [against,revDet,ih]; omega

theorem againstOne (l : List Hop) (p : Hop) : cross l [p] = -against p l := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    simp only [cross,against,ih]
    rw [skew q p]
    omega

theorem crossRev (l r : List Hop) : cross (retrace l) r = cross r l := by
  induction l with
  | nil =>
    have z := crossR r [] []
    simp only [List.append_nil] at z
    change 0 = cross r []
    omega
  | cons p l ih =>
    rw [show retrace (p::l) = retrace l ++ [rev p] by simp [retrace],crossL,ih,
      show p::l = [p] ++ l from rfl,crossR,againstOne]
    simp only [cross,revAg]; omega

theorem backAndForth (l : List Hop) : score (retrace l ++ l) = 0 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have eq : score [rev p,p] = 0 := by
      have h := skew p p
      simp only [score,against,revDet]; omega
    have h : cross [rev p,p] l = 0 := by simp only [cross,revAg]; omega
    have e : cross (retrace l) [rev p,p] = 0 := (crossRev _ _).trans h
    rw [show retrace (p::l) ++ p::l = retrace l ++ ([rev p,p] ++ l) by simp [retrace],
      scoreApp,crossR,e,scoreApp,eq,h]
    rw [scoreApp] at ih
    omega

theorem conjugate (l r : List Hop) :
    score (retrace l ++ (r ++ l)) = score r + 2 * cross r l := by
  have h := backAndForth l
  rw [scoreApp] at h
  rw [scoreApp,scoreApp,crossR,crossRev l r]
  omega

theorem turnCross (l : List Hop) : cross turn.reverse l = net l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [show p :: l = [p] ++ l from rfl, crossR, ih]
    change cross [westEdge,northEdge,eastEdge,southEdge] [p] + net l = gain p + net l
    have e := netEntry p
    unfold pairing at e
    simp only [cross,against]
    omega

theorem holeCross (l : List Hop) : cross hole.reverse l = -net l := by
  change cross [rev westEdge,rev northEdge,rev eastEdge,rev southEdge] l = -net l
  have e := turnCross l
  change cross [westEdge,northEdge,eastEdge,southEdge] l = net l at e
  simp only [cross,revAg] at *
  omega

theorem turnTwist (l : List Hop) (one : 2 + net l = 1) :
    score (retrace l ++ (turn.reverse ++ l)) = -4 := by
  rw [conjugate,particleScore,turnCross]
  omega

theorem holeTwist (l : List Hop) (three : 2 + net l = 3) :
    score (retrace l ++ (hole.reverse ++ l)) = -4 := by
  rw [conjugate,holeScore,holeCross]
  omega

#print axioms turnTwist
#print axioms holeTwist

theorem skewCross (ps qs : List Hop) : cross ps qs = -cross qs ps := by
  induction ps with
  | nil =>
    have z := crossR qs [] []
    simp only [List.append_nil] at z
    change 0 = -cross qs []
    omega
  | cons p ps ih =>
    rw [show p :: ps = [p] ++ ps from rfl, crossL, crossR, againstOne, ih]
    simp only [cross]; omega

theorem substituteWord (a b l r : List Hop) (h : score a = score b)
    (hl : cross a l = cross b l) (hr : cross a r = cross b r) :
    score (l ++ (a ++ r)) = score (l ++ (b ++ r)) := by
  have e := skewCross l a
  have e' := skewCross l b
  simp only [scoreApp,crossR]
  omega

def horiz : List Hop := [southEdge,northEdge]
def vert : List Hop := [rev westEdge,rev eastEdge]

theorem delta (ps : List Hop) : cross horiz ps - cross vert ps = net ps := by
  have e := turnCross ps
  change cross [westEdge,northEdge,eastEdge,southEdge] ps = net ps at e
  simp only [horiz,vert,cross,revAg] at *
  omega

theorem horizontalFlip (l r : List Hop) (a : net l = 0) (b : net r = 0) :
    score (l ++ (horiz ++ r)) = score (l ++ (vert ++ r)) := by
  apply substituteWord
  · decide
  · have := delta l; omega
  · have := delta r; omega

theorem verticalFlip (l r : List Hop) (p : Hop) :
    score (l ++ ([rev p,p] ++ r)) = score (l ++ r) := by
  change _ = score (l ++ ([] ++ r))
  apply substituteWord
  · have := skew p p
    simp only [score,against,revDet]; omega
  · simp only [cross,revAg]; omega
  · simp only [cross,revAg]; omega

theorem disjoint (l r : List Hop) (p q : Hop) (h : ¬ common p q) :
    score (l ++ ([p,q] ++ r)) = score (l ++ ([q,p] ++ r)) := by
  apply substituteWord
  · have := skew p q
    have z : det p q = 0 := ite_eq_right h
    simp only [score,against]; omega
  · simp only [cross]; omega
  · simp only [cross]; omega

#print axioms horizontalFlip
#print axioms verticalFlip
#print axioms disjoint
end Torque
