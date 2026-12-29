import PairBoard
namespace Torque.PairMoves
variable {L M R D : List Site} {s t u : Bits} {l : List Hop} {e : Hop}
    {P : Bits → Prop} {B : Board}

inductive Safe (B : Board) (P : Bits → Prop) : Bits → Bits → Prop where
  | stay {s : Bits} : P s → Safe B P s s
  | hop {s : Bits} {e : Hop} : live B s e → P s → P (step s e) → Safe B P s (step s e)
  | app {s t u : Bits} : Safe B P s t → Safe B P t u → Safe B P s u

theorem Safe.run (a : Safe B P s t) : ∃ l, Route B s t l := by
  induction a with
  | stay => exact ⟨_,.nil _ _⟩
  | hop v => exact ⟨_,.single v⟩
  | app _ _ i j =>
    obtain ⟨_,k⟩ := i
    obtain ⟨_,w⟩ := j
    exact ⟨_,k.app w⟩

theorem safeInside (sub : ∀ x ∈ D, B x)
    (keep : ∀ t, Within D s t → P t) (r : Route (disk D) s t l) : Safe B P s t := by
  induction l generalizing s with
  | nil =>
    rw [← r.ends]
    exact .stay (keep _ (.self _ _))
  | cons e l ih =>
    obtain ⟨x,y⟩ := cutRoute r
    have k : Within D s (step s e) := ⟨_,.single x⟩
    have a : live B s e := ⟨sub _ x.1,sub _ x.2.1,x.2.2⟩
    exact .app (.hop a (keep _ (.self _ _)) (keep _ k))
      (ih (fun _ h => keep _ (k.trans h)) y)

def Sep (L M : List Site) := ∀ x ∈ L, x ∉ M
theorem Sep.sym (h : Sep L M) : Sep M L := fun x i j => h x j i

theorem Sep.fixed (h : Sep L M) (r : Within L s t) : num M s = num M t := by
  obtain ⟨_,g⟩ := r
  exact congrArg List.length (List.filter_congr fun x i => g.outside x (h.sym x i))

theorem lose (nd : D.Nodup) (x : src e ∈ D) (y : dst e ∉ D) (h : s (src e) = true) :
    num D (step s e)+1 = num D s := by
  have q := List.perm_cons_erase x
  have k := (List.nodup_cons.mp (nd.perm q)).1
  have g : (D.erase (src e)).filter (step s e) = (D.erase (src e)).filter s := by
    apply List.filter_congr
    intro v i
    have a : src e ≠ v := fun u => k (u.symm ▸ i)
    have b : dst e ≠ v := fun u => y (u.symm ▸ List.mem_of_mem_erase i)
    simp [step,hit,a,b]
  unfold num
  rw [(q.filter _).length_eq,(q.filter s).length_eq]
  simp [step,hit,h,show (D.erase (src e)).filter (step s e) = _ from g]

theorem takeOne (nd : D.Nodup) (x : src e ∉ D) (y : dst e ∈ D) (h : s (dst e) = false) :
    num D (step s e) = num D s+1 := by
  have q := List.perm_cons_erase y
  have k := (List.nodup_cons.mp (nd.perm q)).1
  have g : (D.erase (dst e)).filter (step s e) = (D.erase (dst e)).filter s := by
    apply List.filter_congr
    intro v i
    have a : dst e ≠ v := fun u => k (u.symm ▸ i)
    have b : src e ≠ v := fun u => x (u.symm ▸ List.mem_of_mem_erase i)
    simp [step,hit,a,b]
  unfold num
  rw [(q.filter _).length_eq,(q.filter s).length_eq]
  simp [step,hit,h,show (D.erase (dst e)).filter (step s e) = _ from g]
#print axioms takeOne
end Torque.PairMoves
