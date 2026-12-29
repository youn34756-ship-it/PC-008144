import MaskGather
namespace Torque.Mask
open PairMoves
variable {D : List Site} {a : Site} {s : Bits} {b : Bool} {i j k : ℕ} {e : Hop}

set_option maxHeartbeats 1200000 in
theorem approach (f : fork i j k) (m : dst e ∈ nine a) (o : src e ∉ nine a)
    (h : idx a (dst e)=i ∨ idx a (dst e)=j ∨ idx a (dst e)=k) :
    src e ∈ privateSites (pos a i) a ∧ dst e ∈ nine (pos a i) := by
  rw [privateExact]
  refine ⟨⟨?_,nineExact.not.mp o⟩,?_⟩
  all_goals
    have p : dst e = pos a i ∨ dst e = pos a j ∨ dst e = pos a k := by
      rcases h with l|l|l
      · left;rw [← l,onto m]
      · right;left;rw [← l,onto m]
      right;right;rw [← l,onto m]
    obtain ⟨x,y,d⟩ := e
    simp [fork] at f
    rcases f with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
      cases d <;> simp [nineExact,InWindow,src,dst,dx,dy,pos,Prod.ext_iff] at o p ⊢ <;> omega

theorem five (a : Site) (f : fork i j k) : (privateSites (pos a i) a).length = 5 := by
  have p := splitSize (pos a i) a
  have l : (region (pos a i) a).length = 4 := by
    rw [PairMoves.size,lineWidth,lineWidth]
    simp [fork] at f
    rcases f with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
      simp [pos] <;> split_ifs <;> omega
  omega

theorem fiveStock (z : Clear D) (bal : Balanced D) (w : WindowAt D a)
    (u : Reach (disk D) s) (d : sparse a s b) (f : fork i j k)
    (v : WindowAt D (pos a i))
    (c : ∀ l, entry D a s b l → l=i ∨ l=j ∨ l=k) :
    ∃ t l, Route (PairMoves.beyond D a) s t l ∧ Uniform (privateSites (pos a i) a) (!b) t := by
  have y : Zone (PairMoves.beyond D a) (privateSites (pos a i) a) := by
    refine ⟨(nineND _).filter _,privateConnected _ _,?_⟩
    intro x m
    obtain ⟨p,q⟩ := privateExact.mp m
    exact ⟨v.includes p,nineExact.not.mpr q⟩
  apply gather z bal w u d y (five a f).le
  exact fun p o m => (approach f m o.1.2 (c _ ⟨p,o,m,rfl⟩)).1
#print axioms fiveStock
end Torque.Mask
