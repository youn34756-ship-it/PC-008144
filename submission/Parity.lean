import Field
namespace Torque

def row (u v : Site) := atRow v.2 u.2
def pairs : List Site → Int
  | [] => 0
  | u::a => mass (row u) a + pairs a

theorem pairsPerm {s t : List Site} (h : s.Perm t) : pairs s = pairs t := by
  induction h with
  | nil => rfl
  | cons x p ih => rw [pairs,pairs,mass_perm _ p,ih]
  | swap x y a =>
    have h : row x y = row y x := by simp [row,atRow,eq_comm]
    simp only [pairs,mass,h];omega
  | trans _ _ a b => exact a.trans b

theorem modRow (p : Hop) (a : List Site) (ha : src p ∉ a) (hb : dst p ∉ a) :
    (mass (pot p) a - (mass (row (dst p)) a - mass (row (src p)) a)) % 2 = 0 := by
  have aux (v : Site) (l : v ≠ src p) (m : v ≠ dst p) :
      (pot p v - (row (dst p) v - row (src p) v)) % 2 = 0 := by
    obtain ⟨x,y,d⟩ := p
    obtain ⟨u,w⟩ := v
    cases d <;> simp [pot,src,dst,row,side,atRow,dy,dx] at * <;> split_ifs <;> omega
  induction a with
  | nil => rfl
  | cons v t ih =>
    simp only [List.mem_cons,not_or] at ha hb
    have a := aux v (Ne.symm ha.1) (Ne.symm hb.1)
    have b := ih ha.2 hb.2
    simp only [mass];omega

def startCharge (s : List Site) (v : Site) := mass (row v) s + v.2

variable {D : List Site}
theorem modStart (nd : D.Nodup) {s p} (h : live (disk D) s p) :
    (mass (pot p) (D.filter color) -
      (startCharge (D.filter color) (dst p) - startCharge (D.filter color) (src p))) % 2 = 0 := by
  let a := (D.erase (src p)).erase (dst p)
  have e : D.Perm (src p::dst p::a) :=
    (List.perm_cons_erase h.1).trans ((List.perm_cons_erase
      ((List.mem_erase_of_ne (ends p).symm).mpr h.2.1)).cons _)
  have g := nd.perm e
  simp only [List.nodup_cons,List.mem_cons,not_or] at g
  have m := modRow p (a.filter color) (fun v => g.1.2 (List.mem_filter.mp v).1)
    (fun v => g.2.1 (List.mem_filter.mp v).1)
  have r (v : Site) (k : v=src p ∨ v=dst p) :
      (row (dst p) v - row (src p) v + (dst p).2 - (src p).2) % 2 = 0 := by
    obtain ⟨x,y,d⟩ := p
    rcases k with rfl|rfl <;> cases d <;> simp [row,atRow,dst,src,dx,dy] <;> omega
  have i := r _ (Or.inl rfl)
  have j := r _ (Or.inr rfl)
  unfold startCharge
  rw [mass_perm _ (e.filter color),mass_perm (row (dst p)) (e.filter color),
      mass_perm (row (src p)) (e.filter color)]
  cases c : color (src p) <;>
    simp only [List.filter_cons,colors,c,Bool.not_false,Bool.not_true,ite_true,
      Bool.false_eq_true,ite_false,mass,(rowEndpoints p).1,(rowEndpoints p).2] <;> omega

def correction (D : List Site) (s : Bits) :=
  mass (startCharge (D.filter color)) (D.filter s) - pairs (D.filter s)

theorem modStep (nd : D.Nodup) {s p} (h : live (disk D) s p) :
    (weight D s p - (correction D (step s p) - correction D s)) % 2 = 0 := by
  obtain ⟨a,t,u,v⟩ := oneStep nd h
  have g := (nd.filter s).perm t Ne.symm
  have e := modRow p a (List.nodup_cons.mp g).1 v
  have j := modStart nd h
  have k := one_mass nd h (startCharge (D.filter color))
  unfold correction weight
  rw [pairsPerm u,pairsPerm t,pairs,pairs,mass_perm (pot p) t,mass,(rowEndpoints p).1]
  omega

theorem modPath (nd : D.Nodup) {s l} (h : ready (disk D) s l) :
    (path (weight D) s l - (correction D (go s l) - correction D s)) % 2 = 0 := by
  induction l generalizing s with
  | nil => simp [path,go]
  | cons p t ih =>
    rw [ready] at h
    have b := modStep nd h.1
    have c := ih h.2
    rw [path,show go s (p::t) = go (step s p) t by rfl]
    omega

def twist (L : List (List Hop)) := quarters L / 4

theorem integralTwist (nd : D.Nodup) {L} (h : Cylinder (disk D) L) :
    quarters L = 4 * twist L := by
  have k := flattenLoop h
  have e := modPath nd k.1
  have a : D.filter (go color L.flatten) = D.filter color := List.filter_congr k.2
  unfold correction at e
  rw [a] at e
  unfold twist quarters
  rw [fieldLoop nd k]
  omega

theorem twistStack (nd : D.Nodup) {L R} (h : Cylinder (disk D) L) (k : Cylinder (disk D) R) :
    twist (L ++ R) = twist L + twist R := by
  have e := stackCylinder nd h k
  have a := integralTwist nd h
  have b := integralTwist nd k
  unfold twist at *
  omega
#print axioms integralTwist
#print axioms twistStack
end Torque
