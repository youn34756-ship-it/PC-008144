import Bags
namespace Torque
variable {D A C : List Site} {e f p q u v : Hop} {i : Bool} {s : Bits}

noncomputable def twin (D A C : List Site) (e f : Hop) (i : Bool) (s : Bits) (p : Hop) :=
  toll e (Loaded D A i) s p + toll f (Loaded D C (!i)) s p

theorem twinSquare (h : Paired D A C e f)
    (x : A.length + 2 = (D.filter color).length)
    (y : C.length + 2 = (D.filter color).length)
    (a : live (disk D) s p) (b : live (disk D) s q)
    (d : apart p q) (m : rewired p q u v) :
    twin D A C e f i s p + twin D A C e f i s q =
      twin D A C e f i s u + twin D A C e f i s v := by
  rcases h p q u v a.1 a.2.1 b.1 b.2.1 d m with ⟨l,r⟩|⟨k,z⟩
  · have j := fun t : Loaded D A i s => l.zero a b t
    have n := fun t : Loaded D C (!i) s => r.zero a b t
    unfold curl at j n
    unfold twin toll
    split_ifs <;> (try specialize j (by assumption)) <;> (try specialize n (by assumption)) <;> omega
  · have z' := complementary k a b i x y
    unfold curl at z
    unfold twin toll
    split_ifs <;> first | omega | tauto

theorem twinLaws (nd : D.Nodup) (l : Side (disk D) e A) (r : Side (disk D) f C)
    (m : Paired D A C e f)
    (x : A.length + 2 = (D.filter color).length)
    (y : C.length + 2 = (D.filter color).length) (i : Bool) :
    TokenLaws (disk D) (twin D A C e f i) := by
  have g := l.loaded nd i
  have h := r.loaded nd (!i)
  have k {s p q} (a : live (disk D) s p) (d : apart p q) :
      twin D A C e f i (step s p) q = twin D A C e f i s q := by
    unfold twin
    rw [tollStill g a d.symm,tollStill h a d.symm]
  constructor
  · intro s p a
    unfold twin
    rw [tollRev g a,tollRev h a];omega
  · intro s p q a b d
    rw [k a d,k b d.symm,add_comm]
  · intro s b p q u v j z a c d
    have l1 := List.pairwise_pair.mp j.1
    have l2 := List.pairwise_pair.mp z.1
    have l3 := (prepare j.1).mp a
    rw [k a.1 l1,k c.1 l2]
    exact twinSquare m x y a.1 (l3 q (by simp)) l1 d
#print axioms twinLaws
end Torque
