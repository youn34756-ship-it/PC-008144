import Thin
namespace Torque
variable {D E : List Site} {x y : Site} {p q : Hop}

theorem byEnds (a : src p = src q) (b : dst p = dst q) : p=q := by
  obtain ⟨i,j,d⟩ := p
  obtain ⟨k,l,e⟩ := q
  simp [src] at a
  obtain ⟨rfl,rfl⟩ := a
  cases d <;> cases e <;> simp [dst,dx,dy] at b ⊢

def EndSite (D : List Site) (x : Site) :=
  ∀ {p q}, Arm (disk D) x p → Arm (disk D) x q → dst p = dst q

theorem connPerm (h : D.Perm E) (c : Connected (disk D)) : Connected (disk E) := by
  have k : disk D = disk E := funext (fun _ => propext h.mem_iff)
  rwa [← k]

theorem EndSite.remove (endpt : EndSite (x::D) x) (conn : Connected (disk (x::D)))
    (n : x ∉ D) : Connected (disk D) := by
  intro U close y i a z j
  let V := fun w => if w=x then ∃ p, Arm (disk (x::D)) x p ∧ U (dst p) else U w
  have off {w} (h : w ∈ D) : V w ↔ U w := by
    have m : w ≠ x := fun e => n (e ▸ h)
    simp [V,m]
  have atx : V x ↔ ∃ p, Arm (disk (x::D)) x p ∧ U (dst p) := by simp [V]
  have step (p : Hop) (l : src p ∈ x::D) (r : dst p ∈ x::D) (s : V (src p)) : V (dst p) := by
    rcases List.mem_cons.mp l with e|e
    · rw [e] at s
      obtain ⟨q,b,k⟩ := atx.mp s
      have h : Arm (disk (x::D)) x p := ⟨e,List.mem_cons_self ..,r⟩
      exact (off ((List.mem_cons.mp r).resolve_left h.ne.symm)).mpr (endpt b h ▸ k)
    rcases List.mem_cons.mp r with f|f
    · rw [f]
      exact atx.mpr ⟨rev p,⟨f,List.mem_cons_self ..,by rw [revDst];exact List.mem_cons_of_mem _ e⟩,
        by rw [revDst];exact (off e).mp s⟩
    exact (off f).mpr (close p e f ((off e).mp s))
  exact (off j).mp (conn V step _ (List.mem_cons_of_mem _ i) ((off i).mpr a)
    _ (List.mem_cons_of_mem _ j))

theorem inducedThin (h : ¬NontrivialBase (disk D)) (s : E ⊆ D) : ¬NontrivialBase (disk E) := by
  rintro ⟨o,p,q,r,f⟩
  have up {j} (k : Arm (disk E) o j) : Arm (disk D) o j := ⟨k.root,s k.start,s k.tip⟩
  exact h ⟨o,p,q,r,up f.a,up f.b,up f.c,f.ab,f.bc,f.ca⟩

theorem pathNext (thin : ¬NontrivialBase (disk (x::D))) (n : x ∉ D)
    (a : Arm (disk (x::D)) x p) : EndSite D (dst p) := by
  intro q r b c
  have up {j} (k : Arm (disk D) (dst p) j) : Arm (disk (x::D)) (dst p) j :=
    ⟨k.root,a.tip,List.mem_cons_of_mem _ k.tip⟩
  have v : Arm (disk (x::D)) (dst p) (rev p) := ⟨rfl,a.tip,by rw [revDst,a.root];exact a.start⟩
  have ex {j} (k : Arm (disk D) (dst p) j) : dst j ≠ dst (rev p) := by
    rw [revDst,a.root]
    exact fun e => n (e ▸ (show dst j ∈ D from k.tip))
  exact (twoOnly thin (up c) v (ex c) (up b)).resolve_right (ex b)

#print axioms EndSite.remove

theorem pathOrder {D : List Site} {x : Site} (nd : (x::D).Nodup) (conn : Connected (disk (x::D)))
    (thin : ¬ NontrivialBase (disk (x::D))) (e : EndSite (x::D) x) :
    Assembly (x::D) := by
  by_cases k : D = []
  · rw [k]; exact .point x
  obtain ⟨n,l⟩ := List.nodup_cons.mp nd
  obtain ⟨w,i⟩ := List.exists_mem_of_ne_nil D k
  obtain ⟨q,a,_⟩ := firstArm conn (List.mem_cons_self ..) (List.mem_cons_of_mem _ i)
    (fun z => n (z ▸ i))
  have j := (List.mem_cons.mp a.tip).resolve_left a.ne.symm
  let R := D.erase (dst q)
  have m : D.Perm (dst q::R) := List.perm_cons_erase j
  have z := l.perm m
  have c := connPerm m (e.remove conn n)
  have t : EndSite (dst q::R) (dst q) := by
    have g : disk D = disk (dst q::R) := funext (fun _ => propext m.mem_iff)
    unfold EndSite
    rw [← g]
    intro u v j1 j2; exact pathNext thin n a j1 j2
  have sub : dst q::R ⊆ x::D := fun _ v => List.mem_cons_of_mem _ (m.mem_iff.mpr v)
  have recs := pathOrder z c (inducedThin thin sub) t
  have close : Closes (dst q::R) (rev q) := by
    intro p g h
    have f : Arm (disk (x::D)) x (rev p) :=
      ⟨h.trans ((revDst q).trans a.root),a.start,by rw [revDst];exact sub g⟩
    have y := e f a
    rw [revDst] at y
    exact Or.inl (byEnds y h)
  have o := Assembly.join (p:=rev q) recs z
    (by rw [revDst,a.root];exact fun u => n (m.mem_iff.mpr u))
    (t.remove c (List.nodup_cons.mp z).1) close
  rw [revDst,a.root] at o
  exact .reorder (m.symm.cons x) o
termination_by D.length
decreasing_by have hn := m.length_eq; rw [List.length_cons] at hn;exact hn.symm ▸ Nat.lt_succ_self _

theorem pathFails (nd : D.Nodup) (bal : Balanced D) (conn : Connected (disk D))
    (thin : ¬NontrivialBase (disk D)) (m : x ∈ D) (e : EndSite D x) : ¬Complete nd := by
  have r := List.perm_cons_erase m
  have u : disk D = disk (x :: D.erase x) := funext (fun _ => propext r.mem_iff)
  have z : EndSite (x::D.erase x) x := by unfold EndSite;rw [← u];intro i j a b;exact e a b
  have t : ¬NontrivialBase (disk (x::D.erase x)) := by rwa [← u]
  exact thinObstruction (.reorder r.symm (pathOrder (nd.perm r) (connPerm r conn) t z))
    nd bal conn thin
#print axioms pathFails
end Torque
