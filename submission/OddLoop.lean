import OddCancel
namespace Torque.Odd
variable {D : List Site} {s t : Bits} {l r : List Hop}

theorem ground (a : ready (disk D) s l) : Ground D l := by
  induction l generalizing s with
  | nil => simp [Ground]
  | cons p l ih =>
    intro q k
    rcases List.mem_cons.mp k with rfl|i
    · exact ⟨a.1.1,a.1.2.1⟩
    exact ih a.2 q i

theorem routeWalk (nd : D.Nodup) (a : Route (disk D) s t l) :
    Walk (D.filter s) l.reverse (D.filter t) := by
  have h := readWord nd a.valid (Walk.stop _)
  rwa [List.append_nil,a.ends] at h

def Ending (D : List Site) (t : Bits) :=
  D.filter t = D.filter color ∨ D.filter t = D.filter (fun v => !color v)

theorem orthogonal (nd : D.Nodup) (sol : Solid D) (a : Route (disk D) color color l)
    (b : Route (disk D) color t r) (h : Ending D t) : cross r.reverse l.reverse = 0 := by
  have g : Ground D l.reverse := fun p i => ground a.valid p (List.mem_reverse.mp i)
  have k := routeWalk nd a
  have c : Circulation l.reverse := fun f => by rw [telescope k,Int.sub_self]
  rw [crossFlux k,telescope (routeWalk nd b)]
  rcases h with e|e
  · rw [e,Int.sub_self]
  rw [e,evenMass nd sol g c,Int.sub_self]

theorem difference (nd : D.Nodup) (sol : Solid D)
    (a : Route (disk D) color t l) (b : Route (disk D) color t r) (h : Ending D t) :
    score (l ++ retrace r).reverse = score l.reverse - score r.reverse := by
  have j := orthogonal nd sol (a.app b.back) b h
  have i := backAndForth r.reverse
  have m : (retrace r).reverse = retrace r.reverse := by simp [retrace,List.map_reverse]
  rw [List.reverse_append,m,crossR] at j
  rw [List.reverse_append,m,scoreApp,crossRev]
  rw [scoreApp,crossRev] at i
  have v := skewCross r.reverse r.reverse
  have u := skewCross r.reverse (retrace r.reverse)
  rw [crossRev] at u
  have s := skewCross l.reverse r.reverse
  omega

theorem labels (nd : D.Nodup) (sol : Solid D)
    (a : Route (disk D) color t l) (b : Route (disk D) color t r) (h : Ending D t) :
    score l.reverse - score r.reverse =
      2 * (path (weight D) color l - path (weight D) color r) := by
  have step {u} (i : Route (disk D) color color u) : Loop (disk D) u :=
    ⟨i.valid,by rw [i.ends];exact fun _ _ => rfl⟩
  have j := (Change.cancel b).sound (fieldLaws nd)
  rw [pathApp,b.ends,path] at j
  rw [← difference nd sol a b h,fieldLoop nd (step (a.app b.back)),pathApp,a.ends]
  omega
#print axioms labels
end Torque.Odd
