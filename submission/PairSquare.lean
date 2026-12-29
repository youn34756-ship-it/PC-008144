import PairOdd
import MarkedTurns
namespace Torque.PairMoves
variable {D : List Site} {a b : Site} {s : Bits}

structure Common (a b : Site) (q r t p : Hop) : Prop extends Box q r t p where
  distinct : [src q,dst q,src t,dst t].Nodup
  inside : [src q,dst q,src t,dst t] ⊆ region a b

theorem commonFace (h : Overlap D a b) : ∃ q r t p, Common a b q r t p := by
  obtain ⟨⟨x,y⟩,_,i,j⟩ := h
  refine ⟨⟨x,y,.east⟩,⟨x,y,.north⟩,⟨x,y+1,.east⟩,⟨x+1,y+1,.south⟩,?_,?_,?_⟩
  · constructor <;> simp [src,dst,dx,dy,apart,hit] <;> grind
  · simp [src,dst,dx,dy]
  intro w u
  have k : vertexOf (x,y) w := by simpa [src,dst,dx,dy,vertexOf] using u
  exact exactRegion.mpr ⟨together i k,together j k⟩

theorem bounds (u : active a b s) :
    5 ≤ (joint a b).length ∧ 1 ≤ num (joint a b) s ∧ num (joint a b) s < (joint a b).length := by
  have i := mixedIff.mp u.2
  unfold occupied at i
  have y : (nine b).length = 9 := rfl
  have k : num (privateSites a b) s ≤ (privateSites a b).length := List.length_filter_le ..
  have z : num (joint a b) s = num (privateSites a b) s + num (nine b) s := by
    simp [num,joint,List.filter_append]
  rw [z,joint,List.length_append]
  omega

def SharedTurn (a b : Site) (w : Bits) (l : List Hop) :=
  Route (disk (nine a)) w w l ∧ Route (disk (nine b)) w w l ∧ l.length = 4 ∧
  ∃ q r t p i, Box q r t p ∧ l = around i q r t p

theorem meeting (a1 : WindowAt D a) (b1 : WindowAt D b) (h : a ≠ b)
    (f : Overlap D a b) (u : active a b s) :
    ∃ w l, Safe (unionBoard a b) (active a b) s w ∧ active a b w ∧ SharedTurn a b w l := by
  obtain ⟨q,r,t,p,c⟩ := commonFace f
  have sub : region a b ⊆ joint a b := fun _ e => memJoint.mpr (.inl (exactRegion.mp e).1)
  obtain ⟨R,pr⟩ := pullList c.distinct (List.Subset.trans c.inside sub)
  obtain ⟨n,j,k⟩ := bounds u
  obtain ⟨w,bw,e,g,d,o⟩ := oddFace s (jointND a b) pr n j k
  have play (z : Site) (sub : ∀ x ∈ region a b, InWindow z x) :
      Mixed (disk (nine z)) w ∧ Route (disk (nine z)) w w (around (w (src t)) q r t p) := by
    have k (x : Site) (l : x ∈ [src q,dst q,src t,dst t]) : disk (nine z) x :=
      nineExact.mpr (sub x (c.inside l))
    have v : live (disk (nine z)) w q := ⟨k _ (by simp),k _ (by simp),e,g⟩
    exact ⟨(mixedEdge v v.1 v.2.1).1,c.toBox.turn v (k _ (by simp)) (k _ (by simp)) _ rfl d.symm⟩
  obtain ⟨i,t1⟩ := play a (fun _ l => (exactRegion.mp l).1)
  obtain ⟨j,t2⟩ := play b (fun _ l => (exactRegion.mp l).2)
  rw [jointNum,jointNum] at bw
  have pos := (adjacent (b:=b) a1).mpr f
  have path := (pairConnected a1 b1 h (by omega) (mixedIff.mp u.1) (mixedIff.mp u.2)
    (mixedIff.mp i) (mixedIff.mp j) bw (fun x l => o x (mt memJoint.mp l))).1
  refine ⟨w,_,?_,⟨i,j⟩,t1,t2,?_,q,r,t,p,_,c.toBox,rfl⟩
  · unfold active
    simp only [mixedIff]
    exact path
  cases w (src t) <;> rfl
#print axioms meeting
end Torque.PairMoves
