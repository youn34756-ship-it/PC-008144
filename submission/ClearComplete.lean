import MaskEqual
namespace Torque.Mask
open PairMoves
variable {D : List Site}

theorem finalTurn (z : Clear D) (bal : Balanced D) : LastTurn D := by
  intro a s b w u d e h m
  obtain ⟨i,j,k,f,y,v,c⟩ := trapped z bal w u d h m
  have a1 := (isolated z w f c y (.inl rfl)).2
  obtain ⟨t,l,r,n⟩ := fiveStock z bal w u d f a1 c
  obtain ⟨p,x⟩ := portChoice f y (.inl rfl)
  obtain ⟨q,g⟩ := portChoice f v (.inr rfl)
  have o := ordered h f (fun k => m ⟨_,y,k⟩) (fun k => m ⟨_,v,k⟩)
  have law := detectorLaws (disk D)
  have inc : Covers (disk D) a := fun _ j => nineSub w j
  rcases o with ⟨o,rfl⟩|⟨o,rfl⟩
  · obtain ⟨e',j1,k1,t1⟩ := filledEqual law w a1 o x g n
    exact ⟨e',j1,⟨_,y,k1⟩,restoreEq law inc r h j1 t1⟩
  obtain ⟨e',j1,k1,t1⟩ := filledEqual law w a1 o g x n
  exact ⟨e',j1,⟨_,v,k1⟩,restoreEq law inc r h j1 t1⟩

theorem clearComplete (z : Clear D) (bal : Balanced D) : Complete z.nd :=
  complete z bal (finalTurn z bal)

theorem cylinderResult (nd : D.Nodup) (conn : Connected (disk D))
    (nt : NontrivialBase (disk D)) (solid : Solid D) (nn : NoNeck D) (bal : Balanced D) :
    (∀ L R, Cylinder (disk D) L → Cylinder (disk D) R →
      twist L = twist R → Linked (disk D) L R) ∧
    (∀ z : Int, ∃ L, Cylinder (disk D) L ∧ twist L = z) :=
  (physicalTest nd).mp (clearComplete ⟨nd,conn,nt,solid,nn⟩ bal)
#print axioms finalTurn
#print axioms clearComplete
#print axioms cylinderResult
end Torque.Mask
