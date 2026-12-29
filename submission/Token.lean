import Mathlib.Algebra.Group.Basic

namespace Window
-- Masks are row-major. Edges are masks of two adjacent sites.
def sides : List Nat := [3,6,24,48,192,384,9,18,36,72,144,288]
def hop (u e : Nat) : Bool :=
  (u &&& e) != 0 && (u &&& e) != e
def moves (u : Nat) : List Nat :=
  (sides.filter (hop u)).map (fun e => u ^^^ e)

def cycleOK (u v w z : Nat) : Bool :=
  let a := u ^^^ v
  let b := v ^^^ w
  let c := w ^^^ z
  let d := z ^^^ u
  sides.contains a && sides.contains b && sides.contains c && sides.contains d &&
    hop u a && hop v b && hop w c && hop z d &&
    (((a &&& b) == 0 && (c &&& d) == 0 && v != z) ||
     ((b &&& c) == 0 && (d &&& a) == 0 && u != w))

def count (u : Nat) : Nat :=
  (u%2)+((u/2)%2)+((u/4)%2)+((u/8)%2)+((u/16)%2)+((u/32)%2)+
  ((u/64)%2)+((u/128)%2)+((u/256)%2)

def states (k : Nat) := (List.range 512).filter (fun u => count u == k)

abbrev Label (A : Type*) := Nat → Nat → A
def circuit {A : Type*} [AddGroup A] (f : Label A) (u v w z : Nat) :=
  f u v + (f v w + (f w z + f z u))

def parent (T u : Nat) := (T >>> (9*u)) % 512

structure Normal {A : Type*} [AddGroup A] (f : Label A) (T : Nat) : Prop where
  tree : ∀ u v, parent T u = v → f u v = 0
  reverse : ∀ u v, f v u = -(f u v)
  tile : ∀ u v w z, cycleOK u v w z = true → circuit f u v w z = 0

variable {A : Type*} [AddGroup A] {f : Label A} {T : Nat} {g : A}

def Has (g : A) (f : Label A) (u v : Nat) (n : Int) := f u v = n • g

theorem back (h : Normal f T) {u v : Nat} {n : Int}
    (e : Has g f u v n) : Has g f v u (-n) := by
  unfold Has at *
  rw [h.reverse u v, e, neg_zsmul]

theorem freeStep (h : Normal f T) (g : A) (u v : Nat)
    (e : parent T u = v) : Has g f u v 0 := by
  unfold Has
  rw [h.tree _ _ e, zero_zsmul]

theorem first (f : Label A) (u v : Nat) : Has (f u v) f u v 1 := by
  unfold Has
  rw [one_zsmul]

theorem deduce (h : Normal f T) {u v w z : Nat} {i j k : Int}
    (a : Has g f v w i) (b : Has g f w z j) (c : Has g f z u k)
    (check : cycleOK u v w z = true) : Has g f u v (-(i+(j+k))) := by
  have e := h.tile u v w z check
  unfold Has at *
  unfold circuit at e
  rw [neg_zsmul, add_zsmul, add_zsmul, ← a, ← b, ← c]
  exact eq_neg_of_add_eq_zero_left e

def Borrow (f : Label A) :=
  circuit f 10 12 40 24 = circuit f 10 18 130 66

theorem borrowed (h : Normal f T) (p : Borrow f)
    {i j k l m n r : Int}
    (a : Has g f 130 18 i) (b : Has g f 18 10 j)
    (c : Has g f 10 12 k) (d : Has g f 12 40 l)
    (e : Has g f 40 24 m) (s : Has g f 24 10 n)
    (t : Has g f 10 66 r) :
    Has g f 66 130 (-(i+(j+(k+(l+(m+(n+r))))))) := by
  unfold Has at *
  unfold Borrow circuit at p
  rw [h.reverse 18 10, h.reverse 130 18, h.reverse 66 130, h.reverse 10 66] at p
  rw [neg_zsmul, add_zsmul, add_zsmul, add_zsmul, add_zsmul, add_zsmul, add_zsmul,
    ← a, ← b, ← c, ← d, ← e, ← s, ← t]
  rw [← add_assoc (f 40 24), ← add_assoc (f 12 40), ← add_assoc (f 10 12), p]
  simp only [add_assoc, neg_neg, add_neg_cancel_left,
    neg_add_cancel, add_zero]
end Window

namespace Window
variable {A : Type*} [AddGroup A] {f : Label A} {g : A}

def faces : List (Nat × Nat × Nat × Nat) :=
  [(1,2,16,8),(2,4,32,16),(8,16,128,64),(16,32,256,128)]
def turn (u : Nat) (e : Nat × Nat × Nat × Nat) : List (Nat × Nat × Nat) :=
  let (a,b,c,d) := e
  let m := a+b+c+d
  let i := u &&& m
  let j := if count i == 1 then i else m-i
  if count i == 1 || count i == 3 then
    let v := u ^^^ j
    if j == a then [(v ^^^ b,v ^^^ c,v ^^^ d)]
    else if j == b then [(v ^^^ c,v ^^^ d,v ^^^ a)]
    else if j == c then [(v ^^^ d,v ^^^ a,v ^^^ b)]
    else [(v ^^^ a,v ^^^ b,v ^^^ c)]
  else []
def turns (u : Nat) := faces.flatMap (turn u)
def GoodAt (f : Label A) (g : A) (u : Nat) :=
  (∀ v ∈ moves u, ∃ n : Int, Has g f u v n) ∧
  ∀ e ∈ turns u, circuit f u e.1 e.2.1 e.2.2 = g

theorem makeTurn {u v w z : Nat} {i j k l : Int}
    (a : Has g f u v i) (b : Has g f v w j)
    (c : Has g f w z k) (d : Has g f z u l)
    (hc : i+(j+(k+l)) = 1) : circuit f u v w z = g := by
  unfold Has at *
  unfold circuit
  rw [a,b,c,d,← add_zsmul,← add_zsmul,← add_zsmul,hc,one_zsmul]

theorem consAll {α : Type*} {p : α → Prop} {x : α} {xs : List α}
    (a : p x) (t : ∀ y ∈ xs, p y) : ∀ y ∈ x :: xs, p y := by
  intro y hy
  rcases List.mem_cons.mp hy with h|h
  · exact h ▸ a
  · exact t y h

theorem nilAll {α : Type*} {p : α → Prop} : ∀ y ∈ ([] : List α), p y :=
  fun _ h => False.elim (List.not_mem_nil h)
end Window
