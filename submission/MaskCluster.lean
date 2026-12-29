import MaskChain
namespace Torque.Mask
open PairMoves
variable {D : List Site} {a b c x y : Site} {s t : Bits} {p : Hop} {K : Board}

theorem Chain.first (h : Chain D b a) : MainWindow D b := by
  induction h with
  | start u => exact u
  | more _ _ _ u => exact u

theorem Chain.concat (h : Chain D a b) (g : Chain D b c) : Chain D a c := by
  induction g with
  | start _ => exact h
  | more _ f k prev => exact .more prev f k

theorem Chain.rev (h : Chain D a b) : Chain D b a := by
  induction h with
  | start u => exact .start u
  | more k f j prev =>
    obtain ⟨_,o,i,l⟩ := j
    exact Chain.concat (.more (.start f) k.last ⟨_,o,l,i⟩) prev

def cluster (D : List Site) (a : Site) : Board :=
  fun x => ∃ b, Chain D a b ∧ x ∈ nine b

theorem clusterSub (h : cluster D a x) : x ∈ D := by
  obtain ⟨_,c,i⟩ := h
  exact nineSub c.last.1 i

theorem diffMixed (u : K x) (v : K y) (d : s x ≠ s y) : Mixed K s := by
  cases e : s x
  · exact ⟨⟨y,v,by rw [e] at d;simpa using Ne.symm d⟩,x,u,e⟩
  exact ⟨⟨x,u,e⟩,y,v,by rw [e] at d;simpa using Ne.symm d⟩

theorem touching (g : Overlap D a b) (x : Site) :
    ∃ v, v ∈ nine a ∧ v ∈ nine b ∧ v≠x := by
  obtain ⟨q,r,t,p,k⟩ := commonFace g
  have mem (y) (i : y ∈ [src q,dst q,src t,dst t]) : y ∈ nine a ∧ y ∈ nine b := by
    obtain ⟨l,j⟩ := exactRegion.mp (k.inside i)
    exact ⟨nineExact.mpr l,nineExact.mpr j⟩
  by_cases h : src q=x
  · obtain ⟨l,n⟩ := mem (dst q) (by simp)
    exact ⟨_,l,n,by rw [← h];exact (ends q).symm⟩
  obtain ⟨l,n⟩ := mem (src q) (by simp)
  exact ⟨_,l,n,h⟩

theorem flatOff (o : Site)
    (h : ∀ v, Chain D a v → ∀ x ∈ nine v, x ≠ o → ∀ y ∈ nine v, y ≠ o → s x = s y)
    (i : cluster D a x) (nx : x ≠ o) (j : cluster D a y) (ny : y ≠ o) : s x = s y := by
  obtain ⟨b,k,m⟩ := i
  obtain ⟨c,l,n⟩ := j
  have push {u v : Site} (t : Chain D a u) (z : v ∈ nine u) (e : v≠o) :
      ∃ w ∈ nine a, w≠o ∧ s v = s w := by
    induction t generalizing v with
    | start _ => exact ⟨v,z,e,rfl⟩
    | @more u b g t f ih =>
      obtain ⟨q,r,p,d⟩ := touching f o
      obtain ⟨w,w1,w2,w3⟩ := ih r d
      exact ⟨w,w1,w2,(h _ (.more g t f) v z e q p d).trans w3⟩
  obtain ⟨u,i,j,r⟩ := push k m nx
  obtain ⟨v,p,q,t⟩ := push l n ny
  exact r.trans ((h a (.start k.first) u i j v p q).trans t.symm)

theorem holdsOff (o : Site) (m : Mixed (cluster D a) s) (n : Mixed (cluster D a) t)
    (k : ∀ x, cluster D a x → x ≠ o → s x = t x) :
    ∃ v, Chain D a v ∧ Mixed (disk (nine v)) s ∧ Mixed (disk (nine v)) t := by
  by_contra no
  have same (v) (c : Chain D a v) (x) (p : x ∈ nine v) (r : x≠o)
      (y) (q : y ∈ nine v) (l : y≠o) : s x = s y := by
    by_contra d
    have z := diffMixed (K:=disk (nine v)) p q d
    apply no
    refine ⟨v,c,z,diffMixed (x:=x) (y:=y) p q ?_⟩
    rw [← k x ⟨v,c,p⟩ r,← k y ⟨v,c,q⟩ l]
    exact d
  have hit (w : Bits) (e : Mixed (cluster D a) w)
      (f : ∀ x, cluster D a x → x ≠ o → s x = w x) : cluster D a o := by
    obtain ⟨⟨x,p,r⟩,y,q,l⟩ := e
    by_contra h
    have i : x≠o := fun e => h (e ▸ p)
    have j : y≠o := fun e => h (e ▸ q)
    have v := flatOff o same p i q j
    rw [f x p i,f y q j,r,l] at v
    contradiction
  obtain ⟨v,c,p⟩ := hit s m (fun _ _ _ => rfl)
  obtain ⟨y,j,d,_⟩ := spare v o o o
  have a1 : cluster D a y := ⟨v,c,j⟩
  have different (w : Bits) (e : Mixed (cluster D a) w)
      (f : ∀ x, cluster D a x → x ≠ o → s x = w x) : w o ≠ w y := by
    intro eq
    have fixed (x) (i : cluster D a x) : w x = w y := by
      by_cases r : x=o
      · exact r.symm ▸ eq
      rw [← f _ i r,← f _ a1 d,flatOff o same i r a1 d]
    obtain ⟨⟨x,i,r⟩,z,l,g⟩ := e
    rw [fixed x i,← fixed z l,g] at r
    contradiction
  have u := diffMixed (K:=disk (nine v)) p j (different s m (fun _ _ _ => rfl))
  exact no ⟨v,c,u,diffMixed p j (different t n k)⟩
#print axioms holdsOff
end Torque.Mask
