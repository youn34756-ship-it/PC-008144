import Flow
namespace Torque
abbrev Bits := Site → Bool
abbrev Board := Site → Prop

def color (v : Site) : Bool := decide ((v.1 + v.2) % 2 = 0)

theorem colors (p : Hop) : color (dst p) = !color (src p) := by
  obtain ⟨x,y,d⟩ := p
  cases d <;> rw [Bool.eq_iff_iff] <;> simp [color,dst,src,dx,dy] <;> by_cases h : (x+y)%2 = 0 <;> simp [h] <;> omega

def hit (p : Hop) (v : Site) := src p = v ∨ dst p = v
instance (p : Hop) (v : Site) : Decidable (hit p v) := by unfold hit;infer_instance

theorem ends (p : Hop) : src p ≠ dst p := by
  obtain ⟨x,y,d⟩ := p
  cases d <;> simp [src,dst,dx,dy] <;> omega

def step (s : Bits) (p : Hop) : Bits := fun v => if hit p v then !(s v) else s v
def go (s : Bits) (l : List Hop) := l.foldl step s
def live (B : Board) (s : Bits) (p : Hop) :=
  B (src p) ∧ B (dst p) ∧ s (src p) = true ∧ s (dst p) = false
def ready (B : Board) : Bits → List Hop → Prop
  | _, [] => True
  | s, p::t => live B s p ∧ ready B (step s p) t

def used (l : List Hop) (v : Site) := ∃ p ∈ l, hit p v
def apart (p q : Hop) : Prop := ∀ v, hit p v → ¬ hit q v

def layer (B : Board) (b : Bool) (l : List Hop) :=
  l.Pairwise apart ∧ ∀ p ∈ l, B (src p) ∧ B (dst p) ∧ color (src p) = b

/-- A plug marks the sites covered vertically across a layer boundary. -/
def plug (b : Bool) (s : Bits) : Bits :=
  fun v => xor (decide (color v = b)) (s v)

/-- Every site with a horizontal dimer has no vertical dimer.
Every other site has exactly one vertical dimer. -/
def fitted (B : Board) (l : List Hop) (p q : Bits) :=
  ∀ v, B v → (used l v → p v = false ∧ q v = false) ∧
             (¬ used l v → q v = !(p v))

theorem skip {l : List Hop} {v : Site} (h : ¬ used l v) (s : Bits) : go s l v = s v := by
  induction l generalizing s with
  | nil => rfl
  | cons p t ih =>
    have a : ¬ hit p v := fun e => h ⟨p,by simp,e⟩
    have b : ¬ used t v := by
      rintro ⟨q,hq,e⟩
      exact h ⟨q,List.mem_cons_of_mem p hq,e⟩
    change go (step s p) t v = _
    rw [ih b];simp [step,a]

theorem toggle {l : List Hop} (hl : l.Pairwise apart) {v : Site}
    (hv : used l v) (s : Bits) : go s l v = !(s v) := by
  induction l generalizing s with
  | nil => simp [used] at hv
  | cons p t ih =>
    obtain ⟨a,b⟩ := List.pairwise_cons.mp hl
    change go (step s p) t v = _
    by_cases e : hit p v
    · have no : ¬ used t v := by
        rintro ⟨q,hq,f⟩
        exact a q hq v e f
      rw [skip no];simp [step,e]
    · obtain ⟨q,hq,f⟩ := hv
      have m : q ∈ t := (List.mem_cons.mp hq).resolve_left (fun eq => e (eq ▸ f))
      rw [ih b ⟨q,m,f⟩]
      simp [step,e]

theorem prepare {s : Bits} {l : List Hop} {B : Board} (h : l.Pairwise apart) :
    ready B s l ↔ ∀ p ∈ l, live B s p := by
  induction l generalizing s with
  | nil => simp [ready]
  | cons p t ih =>
    obtain ⟨a,b⟩ := List.pairwise_cons.mp h
    have e (q) (hq : q ∈ t) : live B (step s p) q ↔ live B s q := by
      have u : ¬ hit p (src q) := fun hp => a q hq _ hp (Or.inl rfl)
      have v : ¬ hit p (dst q) := fun hp => a q hq _ hp (Or.inr rfl)
      simp [live,step,u,v]
    rw [ready,ih b,List.forall_mem_cons]
    exact and_congr_right fun _ => forall_congr' fun q => forall_congr' (e q)

theorem compatible {s : Bits} {l : List Hop} {B : Board} {b : Bool}
    (h : layer B b l) :
    ready B s l ↔ fitted B l (plug b s) (plug (!b) (go s l)) := by
  rw [prepare h.1]
  constructor
  · intro r v _
    constructor
    · intro hv
      have e : s v = decide (color v = b) := by
        obtain ⟨p,hp,a⟩ := hv
        have t := (h.2 p hp).2.2
        obtain ⟨_,_,u,w⟩ := r p hp
        rcases a with a|a <;> subst v
        · simp [t,u]
        · rw [w,colors,t];cases b <;> decide
      unfold plug
      rw [toggle h.1 hv,e]
      cases color v <;> cases b <;> decide
    · intro hv
      unfold plug
      rw [skip hv]
      cases color v <;> cases b <;> cases s v <;> decide
  · intro r p hp
    obtain ⟨u,v,w⟩ := h.2 p hp
    refine ⟨u,v,?_,?_⟩
    · have e := ((r _ u).1 ⟨p,hp,Or.inl rfl⟩).1
      simpa [plug,w] using e
    · have e := ((r _ v).1 ⟨p,hp,Or.inr rfl⟩).1
      cases b <;> simpa [plug,colors,w] using e

#print axioms compatible
end Torque
