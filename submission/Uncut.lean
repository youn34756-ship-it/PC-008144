import EulerDisk
namespace Torque
variable {D : List Site} {o x y : Site} {p q : Hop}

def NoNeck (D : List Site) :=
  ∀ p, src p ∈ D → dst p ∈ D → Connected (disk (remainder D p))

theorem NontrivialBase.outside (nt : NontrivialBase (disk D)) (x y z : Site) :
    ∃ v ∈ D, v ≠ x ∧ v ≠ y ∧ v ≠ z := by
  obtain ⟨o,p,q,r,b⟩ := nt
  by_contra k
  have cov (v) (i : v ∈ D) : v=x ∨ v=y ∨ v=z := by
    by_contra a
    exact k ⟨v,i,fun e => a (.inl e),fun e => a (.inr (.inl e)),fun e => a (.inr (.inr e))⟩
  have u := cov _ b.a.start
  have v := cov _ b.a.tip
  have w := cov _ b.b.tip
  have t := cov _ b.c.tip
  have a := b.a.ne
  have d := b.b.ne
  have e := b.c.ne
  have f := b.ab
  have g := b.bc
  have h := b.ca
  grind

theorem NoNeck.skip (nn : NoNeck D) (nd : D.Nodup) (a : Arm (disk D) o p)
    (i : x ∈ D) (j : y ∈ D) (l : x ≠ o) (k : y ≠ o) (u : x ≠ dst p) (v : y ≠ dst p) :
    Joined D o x y := by
  have m : src p ∈ D := a.root.symm ▸ a.start
  have n := remainIff (q:=p) nd m a.tip (x:=x)
  have d := remainIff (q:=p) nd m a.tip (x:=y)
  apply nn p m a.tip (Joined D o x) _ x (n.mpr ⟨i,by simp [hit,a.root,l.symm,u.symm]⟩)
    .here _ (d.mpr ⟨j,by simp [hit,a.root,k.symm,v.symm]⟩)
  intro f r t z
  obtain ⟨r1,r2⟩ := (remainIff nd m a.tip).mp r
  obtain ⟨t1,t2⟩ := (remainIff nd m a.tip).mp t
  exact .next z r1 t1 (fun h => h.elim (fun e => r2 (.inl (a.root.trans e.symm)))
    (fun e => t2 (.inl (a.root.trans e.symm))))

theorem NoNeck.allJoined (nn : NoNeck D) (nd : D.Nodup) (conn : Connected (disk D))
    (nt : NontrivialBase (disk D)) (m : o ∈ D) (i : x ∈ D) (j : y ∈ D)
    (l : x ≠ o) (k : y ≠ o) : Joined D o x y := by
  obtain ⟨p,a,f⟩ := firstArm conn m i l
  obtain ⟨q,b,g⟩ := firstArm conn m j k
  by_cases e : dst p = dst q
  · rw [e] at f
    exact f.symm.trans g
  obtain ⟨z,u,v,w,t⟩ := nt.outside o (dst p) (dst q)
  have r := nn.skip nd b a.tip u a.ne.symm v e t
  have s := nn.skip nd a u b.tip v b.ne.symm w (Ne.symm e)
  exact f.symm.trans (r.trans (s.trans g))

theorem NoNeck.deleteOne (nn : NoNeck D) (nd : D.Nodup) (conn : Connected (disk D))
    (nt : NontrivialBase (disk D)) (m : o ∈ D) : Connected (disk (D.erase o)) := by
  have h := List.perm_cons_erase m
  have n := (List.nodup_cons.mp (nd.perm h)).1
  have ne {v} (a : v ∈ D.erase o) : v ≠ o := fun z => n (z ▸ a)
  have lift {v} (a : v ∈ D) (b : o ≠ v) : v ∈ D.erase o :=
    (List.mem_cons.mp (h.mem_iff.mp a)).resolve_left b.symm
  intro U step x i a y j
  have link := nn.allJoined nd conn nt m (List.mem_of_mem_erase i) (List.mem_of_mem_erase j)
    (ne i) (ne j)
  clear j
  induction link with
  | here => exact a
  | @next f _ l r k ih =>
    exact step f (lift l (fun e => k (.inl e.symm))) (lift r (fun e => k (.inr e.symm))) ih
#print axioms NoNeck.deleteOne
end Torque
