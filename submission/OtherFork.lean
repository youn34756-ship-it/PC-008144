import ForkValue
namespace Torque
variable {D : List Site} {s : Bits} {o w : Site} {p q r u v j : Hop} {a b : Site → ℤ}

theorem silentExchange (nd : D.Nodup) (h : Route (disk D) s s (exchange u v j))
    (z : (slope a u = 0 ∧ slope a v = 0 ∧ slope a j = 0) ∨
      (slope b u = 0 ∧ slope b v = 0 ∧ slope b j = 0)) :
    path (flowLabel D a b id) s (exchange u v j) = 0 := by
  have k := h.valid
  simp only [exchange,ready] at k
  obtain ⟨t,i,l,n,m,_⟩ := k
  simp only [exchange,path,flowLabel,id_eq,levelStep nd m,levelStep nd n,levelStep nd l,
    levelStep nd i,levelStep nd t,slopeRev]
  rcases z with ⟨e,f,g⟩|⟨e,f,g⟩
  · simp [e,f,g]
  simp only [e,f,g,neg_zero,add_zero,Int.neg_mul];omega

theorem Branch.quiet (m : Branch D o p q r a b) (h : Fork (disk D) w u v j) (e : w ≠ o) :
    (slope a u = 0 ∧ slope a v = 0 ∧ slope a j = 0) ∨
    (slope b u = 0 ∧ slope b v = 0 ∧ slope b j = 0) := by
  have cond {l} (z : Arm (disk D) w l) :
      (slope a l = 0 ∧ slope b l = 0) ∨
      (dst l = o ∧ (slope a l = 0 ∨ slope b l = 0)) := by
    have i : src l ∈ D := by rw [z.root];exact z.start
    by_cases k : dst l = o
    · exact Or.inr ⟨k,m.exc _ i z.tip⟩
    have y : ¬hit l o := by simp [hit,z.root,e,k]
    exact Or.inl ⟨m.first _ i z.tip y,m.second _ i z.tip y⟩
  have r1 := cond h.a
  have r2 := cond h.b
  have r3 := cond h.c
  have ab := h.ab
  have bc := h.bc
  have ca := h.ca
  grind

theorem otherFork (nd : D.Nodup) (bal : Balanced D) (conn : Connected (disk D))
    (m : Branch D o p q r a b) (h : Fork (disk D) w u v j) (e : w ≠ o) :
    ¬Complete nd := by
  obtain ⟨x,i,k⟩ := m.star.accessible nd bal conn
  obtain ⟨y,l,f⟩ := h.accessible nd bal conn
  apply obstruction nd (flowLaws nd m.first m.second m.exc id) (fieldLaws nd) i l k f
  · rw [branchSum nd m k];simp
  · exact silentExchange nd f (m.quiet h e)
  exact h.nonzero nd l f
#print axioms otherFork
end Torque
