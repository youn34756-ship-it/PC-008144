import ClearComplete
namespace Torque
variable {D : List Site}

/-- Complete classification within the no-neck family, including the thin cases. -/
theorem noNeckIff (nd : D.Nodup) (inh : ∃ x, x ∈ D) (bal : Balanced D)
    (conn : Connected (disk D)) (solid : Solid D) (nn : NoNeck D) :
    Complete nd ↔ NontrivialBase (disk D) := by
  obtain ⟨x,m⟩ := inh
  exact ⟨fun h => (solid.required m nd bal conn h).1,
    fun nt => Mask.clearComplete ⟨nd,conn,nt,solid,nn⟩ bal⟩

theorem noNeckPhysical (nd : D.Nodup) (inh : ∃ x, x ∈ D) (bal : Balanced D)
    (conn : Connected (disk D)) (solid : Solid D) (nn : NoNeck D) :
    ((∀ L R, Cylinder (disk D) L → Cylinder (disk D) R → twist L = twist R →
         Linked (disk D) L R) ∧ (∀ z : Int, ∃ L, Cylinder (disk D) L ∧ twist L = z))
      ↔ NontrivialBase (disk D) :=
  (physicalTest nd).symm.trans (noNeckIff nd inh bal conn solid nn)

/-- If the positive test fails for a nontrivial solid board, it has an adjacent cut
as well as a same-height witness that survives arbitrary padding. -/
theorem failureScope (nd : D.Nodup) (bal : Balanced D) (conn : Connected (disk D))
    (nt : NontrivialBase (disk D)) (solid : Solid D) :
    ¬Complete nd ↔
      (∃ p, src p ∈ D ∧ dst p ∈ D ∧ ¬Connected (disk (remainder D p))) ∧
      (∃ L R, Cylinder (disk D) L ∧ Cylinder (disk D) R ∧
       L.length = heightTest D ∧ R.length = heightTest D ∧ twist L = twist R ∧
       ¬Linked (disk D) L R) := by
  constructor
  · intro h
    have m : ¬NoNeck D := fun nn => h (Mask.clearComplete ⟨nd,conn,nt,solid,nn⟩ bal)
    unfold NoNeck at m
    push Not at m
    exact ⟨m,witness nd bal conn nt h⟩
  rintro ⟨_,L,R,x,y,_,_,k,v⟩ h
  exact v (((physicalTest nd).mp h).1 L R x y k)
#print axioms noNeckPhysical
#print axioms failureScope
end Torque
