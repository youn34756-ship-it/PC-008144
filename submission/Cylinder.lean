import Plugs
namespace Torque

def same (B : Board) (p q : Bits) := ∀ v, B v → p v = q v

def matchings (B : Board) : Bool → List (List Hop) → Prop
 | _, [] => True
 | b, l::t => layer B b l ∧ matchings B (!b) t

/-- Physical feasibility is expressed by existence of the intermediate
vertical matchings, one Boolean per site per interface. -/
def fill (B : Board) : Bits → List (List Hop) → Bits → Prop
 | p, [], r => same B p r
 | p, l::t, r => ∃ q, fitted B l p q ∧ fill B q t r

def finish : Bool → List (List Hop) → Bool
 | b, [] => b
 | b, _::t => finish (!b) t

theorem sameFit {B l p p' q} (hp : same B p p') :
    fitted B l p q ↔ fitted B l p' q := by
  unfold fitted
  exact forall_congr' fun v => forall_congr' fun hv => by rw [hp v hv]

theorem sameFill {B p p' r} (hp : same B p p') (L : List (List Hop)) :
    fill B p L r ↔ fill B p' L r := by
  cases L with
  | nil =>
    simp only [fill,same]
    exact forall_congr' fun v => forall_congr' fun hv => by rw [hp v hv]
  | cons l t =>
    simp only [fill]
    exact exists_congr fun q => and_congr_left fun _ => sameFit hp

theorem determined {B l p q q'} (a : fitted B l p q) (b : fitted B l p q') :
    same B q q' := by
  intro v hv
  by_cases f : used l v
  · exact ((a _ hv).1 f).2.trans ((b _ hv).1 f).2.symm
  exact ((a _ hv).2 f).trans ((b _ hv).2 f).symm

theorem fromLayer {B b l s q} (a : layer B b l)
    (f : fitted B l (plug b s) q) : ready B s l := by
  rw [prepare a.1]
  intro p hp
  obtain ⟨u,v,w⟩ := a.2 p hp
  refine ⟨u,v,?_,?_⟩
  · have e := ((f _ u).1 ⟨p,hp,Or.inl rfl⟩).1
    simpa [plug,w] using e
  · have e := ((f _ v).1 ⟨p,hp,Or.inr rfl⟩).1
    cases b <;> simpa [plug,colors,w] using e

theorem readyAppend (B : Board) (s : Bits) (l t : List Hop) :
    ready B s (l ++ t) ↔ ready B s l ∧ ready B (go s l) t := by
  induction l generalizing s with
  | nil => simp [ready,go]
  | cons p l ih =>
    simp only [List.cons_append,ready,ih,and_assoc]
    rfl

theorem cylinder {B b L} (a : matchings B b L) (s r : Bits) :
    fill B (plug b s) L r ↔
      ready B s L.flatten ∧ same B (plug (finish b L) (go s L.flatten)) r := by
  induction L generalizing b s with
  | nil => simp [fill,ready,finish,go]
  | cons l t ih =>
    rw [matchings] at a
    rw [List.flatten_cons, readyAppend, and_assoc, finish]
    have gg : go s (l ++ t.flatten) = go (go s l) t.flatten := List.foldl_append
    rw [gg,← ih a.2 (go s l),fill]
    constructor
    · rintro ⟨q,hq,f⟩
      have w := fromLayer a.1 hq
      have eq := determined hq ((compatible a.1).mp w)
      exact ⟨w,(sameFill eq t).mp f⟩
    rintro ⟨w,f⟩
    exact ⟨_,(compatible a.1).mp w,f⟩

def noneV : Bits := fun _ => false

theorem evenCylinder {B L} (a : matchings B true L) (he : finish true L = true) :
    fill B noneV L noneV ↔
      ready B color L.flatten ∧ same B (go color L.flatten) color := by
  have start : plug true color = noneV := by
    funext v;unfold plug noneV;cases color v <;> decide
  have h := cylinder a color noneV
  rw [start,he] at h
  rw [h]
  apply and_congr_right
  intro _
  unfold same
  refine forall_congr' fun v => forall_congr' fun _ => ?_
  unfold plug noneV
  cases color v <;> cases go color L.flatten v <;> decide

#print axioms evenCylinder
end Torque
