import Exchange
namespace Torque
variable {B : Board} {o : Site} {p q r f : Hop} {D : List Site}

def cr (a b : Dir) := dx a * dy b - dy a * dx b
theorem crossTest : ∀ a b c : Dir, a ≠ b → b ≠ c → c ≠ a →
    cr a b + cr b c + cr c a = 2 ∨ cr a b + cr b c + cr c a = -2 := by
  intro a b c;cases a <;> cases b <;> cases c <;> simp [cr,dx,dy]

theorem roots (a : Arm B o p) (b : Arm B o q) (e : dst p ≠ dst q) : p.d ≠ q.d := by
  intro h
  have k := a.root.trans b.root.symm
  simp only [src,Prod.mk.injEq] at k
  exact e (by simp [dst,k.1,k.2,h])

theorem joint (a : Arm B o p) (b : Arm B o q) : det p q = cr p.d q.d := by
  have k := a.root.trans b.root.symm
  simp only [src,Prod.mk.injEq] at k
  have c : common p q := Or.inl (Or.inl ⟨k.1.symm,k.2.symm⟩)
  simp [det,cr,c]
theorem detRev (p q : Hop) : det p (rev q) = -det p q := by
  rw [skew,revDet,skew q p];omega
theorem detSelf (p : Hop) : det p p = 0 := by have := skew p p;omega

theorem turnSix (h : Fork B o p q r) :
    score (exchange p q r).reverse = -4 ∨ score (exchange p q r).reverse = 4 := by
  have j := crossTest _ _ _ (roots h.a h.b h.ab) (roots h.b h.c h.bc) (roots h.c h.a h.ca)
  rw [← joint h.a h.b,← joint h.b h.c,← joint h.c h.a] at j
  have u := skew q p
  have v := skew r q
  have w := skew p r
  simp only [exchange,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,
    score,against,revDet,detRev,detSelf]
  omega

def eight (p q r f : Hop) := rev f :: exchange p q r ++ [f]
theorem eightScore (p q r f : Hop) :
    score (eight p q r f).reverse = score (exchange p q r).reverse := by
  have a := conjugate [rev f] (exchange p q r).reverse
  have c : cross (exchange p q r).reverse [rev f] = 0 := by
    simp only [exchange,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,
      cross,revAg];omega
  rw [c] at a
  simpa [eight,retrace,revInvol] using a

theorem dualScore (l : List Hop) : score (l.map rev) = score l := by
  have h (p : Hop) (r : List Hop) : against (rev p) (r.map rev) = against p r := by
    induction r with
    | nil => rfl
    | cons q r ih => simp only [List.map_cons,against,revDet,detRev,ih,neg_neg]
  induction l with
  | nil => rfl
  | cons p l ih => simp only [List.map_cons,score,h,ih]

theorem localUnit (a : OpenFork B o p q r f) :
    ∃ l, Route B color color l ∧ (score l.reverse = -4 ∨ score l.reverse = 4) ∧ l.length=8 := by
  have e := turnSix a.toFork
  rw [← eightScore p q r f] at e
  have k := a.beyond.col
  rw [a.a.col,Bool.not_not] at k
  cases c : color o
  · have x := arrive (s:=opposite color) a (by simp [opposite,c]) (by simp [opposite,k,c])
      (by simp [opposite,a.a.col,c]) (by simp [opposite,a.b.col,c]) (by simp [opposite,a.c.col,c])
    have v := dualRoute x
    have u : opposite (opposite color) = color := by funext w;simp [opposite]
    rw [u] at v
    refine ⟨(eight p q r f).map rev,v,?_,by simp [eight,exchange]⟩
    rw [← List.map_reverse,dualScore];exact e
  · exact ⟨eight p q r f,arrive a c (k.trans c) (by simp [a.a.col,c])
      (by simp [a.b.col,c]) (by simp [a.c.col,c]),e,rfl⟩

theorem unitLoop (nd : D.Nodup) (e : Balanced D) (h : Connected (disk D))
    (a : NontrivialBase (disk D)) :
    ∃ L, Cylinder (disk D) L ∧ L.length=16 ∧ (twist L = -1 ∨ twist L = 1) := by
  obtain ⟨_,_,_,_,_,u⟩ := access nd e h a
  obtain ⟨l,v,w,y⟩ := localUnit u
  have len (l : List Hop) : (schedule l).length = 2*l.length := by
    induction l with
    | nil => rfl
    | cons p t ih =>
      cases c : color (src p) <;> simp [schedule,c,ih] <;> omega
  refine ⟨schedule l,(Run.sched v).cylinder,by rw [len,y],?_⟩
  unfold twist quarters;rw [(timetable l).1];omega

theorem ontoTwist (nd : D.Nodup) (e : Balanced D) (h : Connected (disk D))
    (a : NontrivialBase (disk D)) : Function.Surjective (twistHom nd) := by
  obtain ⟨L,k,_,u⟩ := unitLoop nd e h a
  have g : twistHom nd (element k) = twist L := valueOnCylinder nd k
  intro z
  rcases u with u|u
  · refine ⟨(-z) • element k,?_⟩
    rw [map_zsmul,g,u,Int.zsmul_eq_mul];omega
  · refine ⟨z • element k,?_⟩
    rw [map_zsmul,g,u,Int.zsmul_eq_mul];omega
#print axioms unitLoop
#print axioms ontoTwist
end Torque
