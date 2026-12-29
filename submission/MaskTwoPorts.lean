import MaskSimul
namespace Torque.Mask
open PairMoves
variable {D : List Site} {a : Site} {s : Bits} {b : Bool} {i j k : ℕ} {p q r : Hop}

def midSlot (i : ℕ) := i=1 ∨ i=3 ∨ i=5 ∨ i=7
def rimSite (a : Site) (i : ℕ) : Site := (2*(pos a i).1-a.1,2*(pos a i).2-a.2)

theorem fromMiddle (h : midSlot i) (v : src p ∉ nine a) (m : dst p ∈ nine a)
    (e : idx a (dst p) = i) : src p = rimSite a i := by
  have t := onto m
  rw [e] at t
  clear e m
  obtain ⟨x,y,d⟩ := p
  rcases h with rfl|rfl|rfl|rfl <;> cases d <;>
    simp [rimSite,pos,src,dst,dx,dy,nineExact,InWindow,Prod.ext_iff] at v t ⊢ <;> omega

theorem nearMiddle (f : fork i j k) (v : src p ∉ nine a) (m : dst p ∈ nine a)
    (e : idx a (dst p) = i) :
    ∃ q, src q = src p ∧ (dst q = rimSite a j ∨ dst q = rimSite a k) := by
  have t := onto m
  rw [e] at t
  clear e m
  have h : ∀ d : Dir, src (⟨p.x,p.y,d⟩ : Hop) = src p := fun _ => rfl
  suffices ∃ d, dst ⟨p.x,p.y,d⟩ = rimSite a j ∨ dst ⟨p.x,p.y,d⟩ = rimSite a k by
    obtain ⟨d,r⟩ := this
    exact ⟨_,h d,r⟩
  obtain ⟨x,y,d⟩ := p
  simp [fork] at f
  rcases f with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> cases d <;>
    simp [src,dst,dx,dy,nineExact,InWindow,Prod.ext_iff,pos] at v t <;>
    first | omega | (refine ⟨Dir.north,?_⟩; simp [dst,dx,dy,rimSite,pos];omega) | (refine ⟨Dir.south,?_⟩; simp [dst,dx,dy,rimSite,pos];omega) | (refine ⟨Dir.east,?_⟩; simp [dst,dx,dy,rimSite,pos];omega) | (refine ⟨Dir.west,?_⟩; simp [dst,dx,dy,rimSite,pos];omega)

structure twoPorts (D : List Site) (a : Site) (s : Bits) (b : Bool) (j k : ℕ) (p q : Hop) : Prop where
  xp : ext D a (src p)
  xq : ext D a (src q)
  yp : dst p ∈ nine a
  yq : dst q ∈ nine a
  jp : idx a (dst p) = j
  kq : idx a (dst q) = k
  mp : s (src p) = !b
  mq : s (src q) = !b
  dis : apart p q

theorem disjointEntry (x : src p ∉ nine a) (y : src q ∉ nine a)
    (m : dst p ∈ nine a) (n : dst q ∈ nine a) (d : idx a (dst p) ≠ idx a (dst q)) :
    apart p q := by
  have g : dst p ≠ dst q := fun h => d (by rw [h])
  have h : src p ≠ src q := by
    obtain ⟨u,v,t⟩ := p
    obtain ⟨u',v',t'⟩ := q
    cases t <;> cases t' <;>
      simp only [nineExact,InWindow,src,dst,dx,dy,ne_eq,Prod.ext_iff] at m n x g ⊢ <;> omega
  rintro z (rfl|rfl) (l|l)
  · exact h l.symm
  · exact x (l ▸ n)
  · exact y (l.symm ▸ m)
  exact g l.symm

theorem locateTwo (nd : D.Nodup) (cn : Connected (disk D)) (bal : Balanced D)
    (w : WindowAt D a) (u : Reach (disk D) s) (d : sparse a s b)
    (h : midSlot j) (l : midSlot k) (ne : j ≠ k)
    (m : entry D a s b j) (n : entry D a s b k)
    (cov : ∀ c, entry D a s b c → c=j ∨ c=k ∨ fork c j k ∨ fork c k j) :
    ∃ t r p q, Route (ext D a) s t r ∧ twoPorts D a t b j k p q := by
  obtain ⟨p,g,v,a1⟩ := m
  obtain ⟨q,g',v',a2⟩ := n
  have z := disjointEntry g.1.2 g'.1.2 v v' (by rw [a1,a2];exact ne)
  have c1 := fromMiddle h g.1.2 v a1
  have c2 := fromMiddle l g'.1.2 v' a2
  have f : CoversSupply D a s b (src p) (src q) := by
    intro e i t
    have adj (r : Hop) (o : src r = src e)
        (a3 : dst r = rimSite a j ∨ dst r = rimSite a k) :
        access (ext D a) (src e) (src p) ∨ access (ext D a) (src e) (src q) := by
      rw [← c1,← c2] at a3
      have y : ext D a (src r) := o.symm ▸ i.1
      rcases a3 with m'|m'
      · left;rw [← o,← m']; exact .edge y (m'.symm ▸ g.1)
      right;rw [← o,← m'];exact .edge y (m'.symm ▸ g'.1)
    rcases cov _ ⟨e,i,t,rfl⟩ with m'|m'|m'|m'
    · left;rw [fromMiddle h i.1.2 t m',c1];exact .id _ _
    · right;rw [fromMiddle l i.1.2 t m',c2];exact .id _ _
    · obtain ⟨r,y,x⟩ := nearMiddle m' i.1.2 t rfl
      exact adj r y x
    obtain ⟨r,y,x⟩ := nearMiddle m' i.1.2 t rfl
    exact adj r y x.symm
  obtain ⟨_,_,r,x,y⟩ := simultaneous nd cn bal w u d g g' (fun e => z _ (.inl e.symm) (.inl rfl)) f
  exact ⟨_,_,_,_,r,g.1,g'.1,v,v',a1,a2,x,y,z⟩
#print axioms locateTwo
end Torque.Mask
