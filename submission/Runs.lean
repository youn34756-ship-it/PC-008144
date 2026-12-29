import Universal
namespace Torque
abbrev Levels := List (List Hop)
structure Run (B : Board) (s : Bits) (b : Bool) (t : Bits) (c : Bool) (L : Levels) : Prop where
  matching : matchings B b L
  phase : finish b L = c
  route : Route B s t L.flatten

def pads : Nat → Levels
  | 0 => []
  | n+1 => [] :: [] :: pads n

/-- Lists inside a level describe the same horizontal matching in any order.
Each geometric generator below is used only with legal runs on both sides. -/
inductive TileStep : Levels → Levels → Prop where
  | order {l r} : List.Perm l r → TileStep [l] [r]
  | plane {p q u v l} : rewired p q u v → TileStep [p::q::l] [u::v::l]
  | upright {l r} (p : Hop) : TileStep [l++[p],rev p::r] [l,r]

inductive Fixed (B : Board) : Bits → Bool → Bits → Bool → Levels → Levels → Prop where
  | basic {s b t c L R} : Run B s b t c L → Run B s b t c R → TileStep L R →
      Fixed B s b t c L R
  | stay {s b t c L} : Run B s b t c L → Fixed B s b t c L L
  | symm {s b t c L R} : Fixed B s b t c L R → Fixed B s b t c R L
  | trans {s b t c L R U} : Fixed B s b t c L R → Fixed B s b t c R U → Fixed B s b t c L U
  | app {s b t c u d L R M N} : Fixed B s b t c L R → Fixed B t c u d M N →
      Fixed B s b u d (L++M) (R++N)

def Padded (B : Board) (s : Bits) (b : Bool) (t : Bits) (c : Bool) (L R : Levels) :=
  ∃ m n, Fixed B s b t c (L++pads m) (R++pads n)

variable {B : Board} {s t u : Bits} {b c d : Bool} {L R M N : Levels} {l r : List Hop}

theorem finishAppend (b : Bool) (L M : Levels) : finish b (L++M) = finish (finish b L) M := by
  induction L generalizing b with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem matchesAppend (a : matchings B b L) (v : matchings B (finish b L) M) :
    matchings B b (L++M) := by
  induction L generalizing b with
  | nil => exact v
  | cons _ _ ih => exact ⟨a.1,ih a.2 v⟩

theorem Run.app (a : Run B s b t c L) (k : Run B t c u d M) : Run B s b u d (L++M) := by
  have e := a.phase
  subst c
  refine ⟨matchesAppend a.matching k.matching, (finishAppend b L M).trans k.phase,?_⟩
  rw [List.flatten_append];exact a.route.app k.route

theorem Run.idle (B s b) : Run B s b s b [] := ⟨trivial,rfl,.nil _ _⟩
theorem Run.one (a : layer B b l) (k : Route B s t l) : Run B s b t (!b) [l] :=
  ⟨⟨a,trivial⟩,rfl,by simpa using k⟩
theorem Run.blank (B s b) : Run B s b s (!b) [[]] := .one (by simp [layer]) (.nil _ _)
theorem Run.pad (B s b n) : Run B s b s b (pads n) := by
  induction n with
  | zero => exact .idle _ _ _
  | succ n ih =>
    have h := (Run.blank B s b).app (.blank B s (!b))
    rw [Bool.not_not] at h
    exact h.app ih
theorem Run.actual (h : Cylinder B L) : Run B color true color true L :=
  ⟨h.1,h.2.1,.loop (flattenLoop h)⟩
theorem Run.cylinder (h : Run B color true color true L) : Cylinder B L := by
  refine ⟨h.matching,h.phase,(evenCylinder h.matching h.phase).mpr ⟨h.route.valid,?_⟩⟩
  rw [h.route.ends];exact fun _ _ => rfl

theorem Fixed.valid (h : Fixed B s b t c L R) :
    Run B s b t c L ∧ Run B s b t c R := by
  induction h with
  | basic a k _ => exact ⟨a,k⟩
  | stay a => exact ⟨a,a⟩
  | symm _ ih => exact ih.symm
  | trans _ _ a k => exact ⟨a.1,k.2⟩
  | app _ _ a k => exact ⟨a.1.app k.1,a.2.app k.2⟩

theorem Fixed.height (h : Fixed B s b t c L R) : L.length=R.length := by
  induction h with
  | basic _ _ a => cases a <;> rfl
  | stay => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ a k => exact a.trans k
  | app _ _ a k => simp [a,k]

theorem Fixed.pad (h : Fixed B s b t c L R) : Padded B s b t c L R :=
  ⟨0,0,by simpa [pads]⟩
theorem Padded.refl (a : Run B s b t c L) : Padded B s b t c L L := (Fixed.stay a).pad
theorem Padded.symm (h : Padded B s b t c L R) : Padded B s b t c R L := by
  obtain ⟨m,n,f⟩ := h
  exact ⟨n,m,f.symm⟩
theorem padsAppend (m n) : pads m ++ pads n = pads (m+n) := by
  induction m with
  | zero => simp [pads]
  | succ m ih => simp [Nat.succ_add,pads,ih]

theorem Fixed.extra {i j} (h : Fixed B s b t c (L++pads i) (R++pads j)) (n) :
    Fixed B s b t c (L++pads (i+n)) (R++pads (j+n)) := by
  simpa only [List.append_assoc,padsAppend] using h.app (.stay (.pad B t c n))

theorem Padded.trans (h : Padded B s b t c L R) (k : Padded B s b t c R M) :
    Padded B s b t c L M := by
  obtain ⟨i,j,a⟩ := h
  obtain ⟨m,n,f⟩ := k
  have v := f.extra j
  rw [Nat.add_comm m j] at v
  exact ⟨_,_,(a.extra m).trans v⟩
end Torque
