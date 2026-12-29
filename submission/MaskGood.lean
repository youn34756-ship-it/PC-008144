import MaskCorner
namespace Torque.Mask
open PairMoves
variable {D : List Site} {a : Site} {s : Bits} {p q r t : Hop} {i : Bool}

theorem obtainCorner (z : Clear D) (bal : Balanced D) (w : WindowAt D a)
    (u : Reach (disk D) s) (low : (i=true → num (nine a) s ≤ 2) ∧
      (i=false → 7 ≤ num (nine a) s)) :
    ∃ e, Available D a s i (src e) ∧ dst e ∈ nine a ∧ Corner a (dst e) := by
  obtain ⟨x,m,h⟩ := PairMoves.exterior z bal u w low
  let e : Hop := ⟨a.1,a.2,.east⟩
  have j : src e ∈ nine a := by simp [e,src,nine]
  have k : dst e ∈ nine a := by simp [e,dst,nine,dx,dy]
  obtain ⟨_,b,n,_⟩ := supplyAway z w j k m h
  exact cornerSupply z w b n

theorem good (z : Clear D) (bal : Balanced D) (w : WindowAt D a)
    (u : Reach (disk D) s) (d : occupied 2 7 a s) :
    Ready (detector (disk D)) s a := by
  by_cases m : occupied 3 6 a s
  · exact centralWindow w m
  unfold occupied at d m
  have k : size (num (nine a) s) = 2 := by unfold size;split <;> omega
  let b := inverted (num (nine a) s)
  have l : ((!b)=true → num (nine a) s ≤ 2) ∧ ((!b)=false → 7 ≤ num (nine a) s) := by
    simp [b,inverted];omega
  obtain ⟨_,h,j,v⟩ := obtainCorner z bal w u l
  unfold Ready
  simp only [k]
  exact prepared (detectorLaws _) (fun _ i => nineSub w i) h j v

theorem goodCarry (z : Clear D) (bal : Balanced D) (w : WindowAt D a)
    (u : Reach (disk D) s) (d : occupied 2 7 a s) (m : live (disk (nine a)) s p) :
    Core.Carries (detector (disk D) s p) (value (detector (disk D)) s a)
      (value (detector (disk D)) (step s p) a) := by
  simpa [path] using carry (good z bal w u d) (Route.single m)
    (show 0 < num (nine a) s from lt_of_lt_of_le (by decide) d.1)

theorem goodTurn (z : Clear D) (bal : Balanced D) (w : WindowAt D a)
    (u : Reach (disk D) s) (d : occupied 2 7 a s) (h : Box q r t p)
    (e : Route (disk (nine a)) s s (around i q r t p)) :
    path (detector (disk D)) s (around i q r t p) =
      signed q t i (value (detector (disk D)) s a) :=
  turn (detectorLaws _) (fun _ m => nineSub w m) (good z bal w u d) h e
#print axioms goodCarry
#print axioms goodTurn
end Torque.Mask
