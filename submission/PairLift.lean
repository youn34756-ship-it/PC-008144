import PairHop
namespace Torque.PairMoves
variable {low high : ℕ}

variable {B : Board} {L M R : List Site} {s : Bits} {t p q x y : ℕ} {P : Bits → Prop}

structure Layout (B : Board) (L M R : List Site) : Prop where
  l : Zone B L
  m : Zone B M
  r : Zone B R
  intoL : Gate L M
  intoR : Gate R M
  lm : Sep L M
  lr : Sep L R
  mr : Sep M R
  left : L.length + M.length = 9
  right : R.length + M.length = 9

def AtCounts (L M R : List Site) (t p q : ℕ) (s : Bits) :=
  num L s = p ∧ num M s = t-p-q ∧ num R s = q

theorem crossOne (cfg : Layout B L M R) (u : Valid low high M.length t p q)
    (v : Valid low high M.length t x y) (e : distance p q x y = 1)
    (cur : AtCounts L M R t p q s)
    (ok : ∀ w, AtCounts L M R t p q w → P w)
    (next : ∀ w, AtCounts L M R t x y w → P w) :
    ∃ w, Safe B P s w ∧ AtCounts L M R t x y w := by
  obtain ⟨a,b,c,ab,cb,lm,lr,mr,la,lc⟩ := cfg
  have d : (x+1=p ∧ y=q) ∨ (x=p+1 ∧ y=q) ∨ (x=p ∧ y+1=q) ∨ (x=p ∧ y=q+1) := by
    unfold distance gap at e
    omega
  unfold Valid at u v
  unfold AtCounts at *
  rcases d with d|d|d|d
  · have token : 0 < num L s := by omega
    have hole : num M s < M.length := by omega
    obtain ⟨w,r,i,j,h⟩ := pass (P:=P) a b ab lm lr mr token hole
      (by intro u e1 e2 e3; apply ok; all_goals omega)
      (by intro u e1 e2 e3; apply next; all_goals omega)
    exact ⟨w,r,by omega⟩
  · have token : 0 < num M s := by omega
    have hole : num L s < L.length := by omega
    obtain ⟨w,r,i,j,h⟩ := pass (P:=P) b a ab.revGate lm.sym mr lr token hole
      (by intro u e1 e2 e3; apply ok; all_goals omega)
      (by intro u e1 e2 e3; apply next; all_goals omega)
    exact ⟨w,r,by omega⟩
  · have token : 0 < num R s := by omega
    have hole : num M s < M.length := by omega
    obtain ⟨w,r,i,j,h⟩ := pass (P:=P) c b cb mr.sym lr.sym lm.sym token hole
      (by intro u e1 e2 e3; apply ok; all_goals omega)
      (by intro u e1 e2 e3; apply next; all_goals omega)
    exact ⟨w,r,by omega⟩
  · have token : 0 < num M s := by omega
    have hole : num R s < R.length := by omega
    obtain ⟨w,r,i,j,h⟩ := pass (P:=P) b c cb.revGate mr lm.sym lr.sym token hole
      (by intro u e1 e2 e3; apply ok; all_goals omega)
      (by intro u e1 e2 e3; apply next; all_goals omega)
    exact ⟨w,r,by omega⟩

theorem liftWalk (cfg : Layout B L M R)
    (ok : ∀ r z, Valid low high M.length t r z → ∀ w, AtCounts L M R t r z w → P w)
    (g : Walk low high M.length t p q x y) (cur : AtCounts L M R t p q s) :
    ∃ w, Safe B P s w ∧ AtCounts L M R t x y w := by
  induction g generalizing s with
  | stay v => exact ⟨_,.stay (ok _ _ v _ cur),cur⟩
  | go v d w ih =>
    obtain ⟨r,f,k⟩ := crossOne cfg v (validStart w) d cur (ok _ _ v) (ok _ _ (validStart w))
    obtain ⟨z,l,m⟩ := ih k
    exact ⟨_,f.app l,m⟩
#print axioms liftWalk
end Torque.PairMoves
