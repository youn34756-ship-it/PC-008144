import Length
namespace Torque
variable {D : List Site}

/-- The height of the unpadded instances. Extra padding may depend on the pair. -/
def heightTest (D : List Site) := 2 * ((limit D * D.length) * 8)
def AtHeight (B : Board) (n : Nat) :=
  ∀ L R, Cylinder B L → Cylinder B R → L.length = n → R.length = n →
    twist L = twist R → Linked B L R

theorem oneHeight (nd : D.Nodup) (bal : Balanced D) (c : Connected (disk D))
    (nontriv : NontrivialBase (disk D)) :
    Complete nd ↔ AtHeight (disk D) (heightTest D) := by
  constructor
  · intro h L R x y _ _
    exact ((physicalTest nd).mp h).1 L R x y
  intro check
  obtain ⟨o,p,q,r,f,k⟩ := access nd bal c nontriv
  obtain ⟨w,u,e,j⟩ := localUnit k
  have one : twistHom nd (cl u) = 1 ∨ twistHom nd (cl u) = -1 := by
    have a : Loop (disk D) w := ⟨u.valid,by rw [u.ends];exact fun _ _ => rfl⟩
    rw [fieldLoop nd a] at e
    change path (weight D) color w / 2 = 1 ∨ path (weight D) color w / 2 = -1
    omega
  apply (criterion nd c (cl u) one).mpr
  intro l a h
  let n := limit D * D.length * 8
  have d : 1 ≤ D.length := List.length_pos_of_mem (show o ∈ D from k.a.start)
  have h₁ : l.length ≤ n := by
    have z := Nat.mul_le_mul h d
    rw [Nat.mul_one] at z
    unfold n;omega
  obtain ⟨L,b,b₁,b₂⟩ := fixedRepresentative a h₁
  have small : ∃ z : Int, twistHom nd (cl a) = z • twistHom nd (cl u) ∧
      z.natAbs ≤ limit D * D.length := by
    have v := Nat.le_trans (homBound nd a) (Nat.mul_le_mul_right _ h)
    rcases one with s|s
    · exact ⟨twistHom nd (cl a),by rw [s,Int.zsmul_eq_mul];omega,v⟩
    · exact ⟨-twistHom nd (cl a),by rw [s,Int.zsmul_eq_mul];omega,by simpa⟩
  obtain ⟨z,g,v⟩ := small
  obtain ⟨m,t,t₁,t₂⟩ := multiples u z
  have h₂ : m.length ≤ n := by rw [t₂,j];exact Nat.mul_le_mul_right _ v
  obtain ⟨R,y,y₁,y₂⟩ := fixedRepresentative t h₂
  have same : twist L = twist R := by
    have d₁ : twistHom nd (element b) = twist L := valueOnCylinder nd b
    have d₂ : twistHom nd (element y) = twist R := valueOnCylinder nd y
    rw [← d₁,← d₂,b₁,y₁,t₁,map_zsmul,g]
  have eq := (isoLoops b y).mp (check L R b y b₂ y₂ same)
  rw [b₁,y₁,t₁] at eq
  exact ⟨z,eq⟩

theorem witness (nd : D.Nodup) (bal : Balanced D) (c : Connected (disk D))
    (nontriv : NontrivialBase (disk D)) (h : ¬Complete nd) :
    ∃ L R, Cylinder (disk D) L ∧ Cylinder (disk D) R ∧
      L.length = heightTest D ∧ R.length = heightTest D ∧ twist L = twist R ∧
      ¬Linked (disk D) L R := by
  by_contra k
  apply h
  apply (oneHeight nd bal c nontriv).mpr
  intro L R a b i j s
  by_contra n
  exact k ⟨L,R,a,b,i,j,s,n⟩
#print axioms oneHeight
#print axioms witness
end Torque
