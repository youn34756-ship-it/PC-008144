import MaskShared
namespace Window
variable {G : Type} [AddGroup G] {f F : Label G} {c : ℕ} {a : ℕ → G}

theorem thru (u v w z : ℕ) (x y r t : G) (p q l m : ℕ)
    (i : f u v + y = x + F p q) (j : f v w + r = y + F q l)
    (k : f w z + t = r + F l m) (n : f z u + x = t + F m p) :
    Core.Carries x (circuit f u v w z) (circuit F p q l m) := by
  unfold Core.Carries circuit
  rw [add_assoc,add_assoc,add_assoc,n,← add_assoc (f w z),k,
    ← add_assoc (f v w),← add_assoc (f v w),j,
    ← add_assoc (f u v),← add_assoc (f u v),← add_assoc (f u v),i]
  simp only [add_assoc]

theorem along (s : SheetAt f F a c) (h : sideSlot c) (e : Turn)
    (n : e ∈ turns 16) (v : avoids e c) :
    Core.Carries (a 16) (central f e) (circuit F (16 ^^^ 2^c)
      (e.1 ^^^ 2^c) (e.2.1 ^^^ 2^c) (e.2.2 ^^^ 2^c)) := by
  obtain ⟨x,y,z,w,_⟩ := shortLift n h v
  have b (i j) (p : arc c i j) := s i j p.1 p.2.1 p.2.2
  exact thru _ _ _ _ _ _ _ _ _ _ _ _ (b _ _ x) (b _ _ y) (b _ _ z) (b _ _ w)
end Window

namespace Torque.Mask
open Window
variable {G : Type} [AddGroup G] {f F H : Label G} {a b : ℕ → G} {i j k : ℕ}

set_option maxRecDepth 5000 in
theorem opposite (o : order i j k) :
    ∃ e ∈ turns 16, avoids e j ∧ liftable k (16 ^^^ 2^j)
      (e.1 ^^^ 2^j) (e.2.1 ^^^ 2^j) (e.2.2 ^^^ 2^j) := by
  simp [order] at o
  rcases o with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact ⟨(32,256,128),by decide⟩
  · exact ⟨(128,64,8),by decide⟩
  · exact ⟨(2,4,32),by decide⟩
  exact ⟨(8,1,2),by decide⟩

theorem oppositePath (o : order i j k) (s : SheetAt f F a j) (t : SheetAt F H b k)
    (h : Raw H) :
    ∃ e ∈ turns 16, avoids e j ∧ Core.Carries (a 16 + b (16 ^^^ 2^j))
      (central f e) (gen H 3 (last j k)) := by
  obtain ⟨e,n,v,m⟩ := opposite o
  obtain ⟨_,_,u,_,_,w,_⟩ := orderInfo o
  exact ⟨e,n,v,Core.compose (along s ⟨u,w⟩ _ n v)
    (liftAt t (genSpec (three h)) _ _ _ _ m)⟩
#print axioms oppositePath
end Torque.Mask
