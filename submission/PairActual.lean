import PairLift
namespace Torque.PairMoves
variable {low high : ℕ}
variable {D : List Site} {a b : Site} {s : Bits} {t p q x y : ℕ}

theorem flipRegion (a b : Site) : (region a b).Perm (region b a) := by
  apply (List.perm_ext_iff_of_nodup (noCopies _ _) (noCopies _ _)).mpr
  intro z
  rw [exactRegion,exactRegion,and_comm]

theorem windowLayout (a1 : WindowAt D a) (b1 : WindowAt D b)
    (h : a ≠ b) (p : 0 < (region a b).length) :
    Layout (disk D) (privateSites a b) (region a b) (privateSites b a) := by
  have k := flipRegion a b
  obtain ⟨e,i,j⟩ := entrance h.symm (by rwa [← k.length_eq])
  refine ⟨⟨(nineND _).filter _,privateConnected _ _,fun _ m => a1.includes (privateExact.mp m).1⟩,
    ⟨noCopies _ _,bothConnected _ _,fun _ m => a1.includes (exactRegion.mp m).1⟩,
    ⟨(nineND _).filter _,privateConnected _ _,fun _ m => b1.includes (privateExact.mp m).1⟩,
    entrance h p,⟨e,i,k.mem_iff.mpr j⟩,?_,?_,?_,splitSize _ _,by rw [k.length_eq,splitSize]⟩
  · exact fun _ m n => (privateExact.mp m).2 (exactRegion.mp n).2
  · exact fun _ m n => (privateExact.mp m).2 (privateExact.mp n).1
  exact fun _ m n => (privateExact.mp n).2 (exactRegion.mp m).1

def occupied (low high : ℕ) (a : Site) (s : Bits) := low ≤ num (nine a) s ∧ num (nine a) s ≤ high
def total (a b : Site) (s : Bits) :=
  num (privateSites a b) s + num (region a b) s + num (privateSites b a) s

theorem parts (a b : Site) (s : Bits) :
    num (nine a) s = num (privateSites a b) s + num (region a b) s := by
  unfold num
  rw [((division a b).filter s).length_eq,List.filter_append,List.length_append]

theorem countRules (u : Valid low high (region a b).length t p q)
    (c : AtCounts (privateSites a b) (region a b) (privateSites b a) t p q s) :
    occupied low high a s ∧ occupied low high b s := by
  have k : num (region b a) s = num (region a b) s :=
    ((flipRegion b a).filter s).length_eq
  unfold occupied
  rw [parts a b,parts b a,k]
  unfold AtCounts at c
  unfold Valid at u
  omega

theorem countStart (u : occupied low high a s) (v : occupied low high b s) :
    Valid low high (region a b).length (total a b s) (num (privateSites a b) s) (num (privateSites b a) s) := by
  have k : num (region b a) s = num (region a b) s :=
    ((flipRegion b a).filter s).length_eq
  unfold occupied at u v
  rw [parts a b] at u
  rw [parts b a,k] at v
  have d (E : List Site) : num E s ≤ E.length := List.length_filter_le _ _
  unfold total
  rw [counts (i:=num (region a b) s) rfl]
  exact ⟨by have := d (privateSites a b);have := splitSize a b;omega,
    by have := d (privateSites b a);have z := splitSize b a;rw [← (flipRegion a b).length_eq] at z;omega,
    d _,u.1,u.2,by omega⟩

def travel (low high : ℕ) (D : List Site) (a b : Site) (s w : Bits) :=
  Safe (disk D) (fun r => occupied low high a r ∧ occupied low high b r) s w

theorem movePair (a1 : WindowAt D a) (b1 : WindowAt D b)
    (h : a ≠ b) (pos : 0 < (region a b).length)
    (u : occupied low high a s) (v : occupied low high b s)
    (target : Valid low high (region a b).length (total a b s) x y) :
    ∃ w, travel low high D a b s w ∧ AtCounts (privateSites a b) (region a b) (privateSites b a)
      (total a b s) x y w := by
  apply liftWalk (windowLayout a1 b1 h pos) (fun _ _ i _ j => countRules i j)
    (connected pos (countStart u v) target)
  unfold AtCounts total
  omega
#print axioms movePair
end Torque.PairMoves
