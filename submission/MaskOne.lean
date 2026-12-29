import MaskGood
namespace Window
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 5000
def tree1 : Nat := 119745716828548269835775992753226318695229722352882427819112270198872840143332485294973582404605728460054442497401500546696021780628852616605436524992977856304465915148876549974315169045033230967255299757711547703574161459573413738365361934972942696640114087974424603362239010222813126026750366075303532340979219649625588076892933438579765781982055932556623333338903978529681673225796089586138289357119615560860049077806428867538600712725533845514934181289884784710502976322163490305988649649085189013333865672053984104571638690795442148259948388059550060082454488089965659202030864100710961196000151726358477522210451717246713081125740369466184816536880548912226972532788339035824254688285429760
theorem tree1OK : shallow tree1 := by decide
variable {A : Type} [AddGroup A] {f : Label A}
def Four (f : Label A) (g : A) := ∀ e ∈ turns 16, circuit f 16 e.1 e.2.1 e.2.2 = g
theorem patch1 (h : Normal f tree1) {g : A} (m : Four f g) :
    ∀ u ∈ states 1, GoodAt f g u := by
  have p8_16 : Has g f 8 16 (0) := freeStep h g 8 16 rfl
  have p16_8 : Has g f 16 8 (0) := back h p8_16
  have p1_8 : Has g f 1 8 (0) := freeStep h g 1 8 rfl
  have p8_1 : Has g f 8 1 (0) := back h p1_8
  have p2_16 : Has g f 2 16 (0) := freeStep h g 2 16 rfl
  have p16_2 : Has g f 16 2 (0) := back h p2_16
  have p4_2 : Has g f 4 2 (0) := freeStep h g 4 2 rfl
  have p2_4 : Has g f 2 4 (0) := back h p4_2
  have p128_16 : Has g f 128 16 (0) := freeStep h g 128 16 rfl
  have p16_128 : Has g f 16 128 (0) := back h p128_16
  have p64_128 : Has g f 64 128 (0) := freeStep h g 64 128 rfl
  have p128_64 : Has g f 128 64 (0) := back h p64_128
  have p32_16 : Has g f 32 16 (0) := freeStep h g 32 16 rfl
  have p16_32 : Has g f 16 32 (0) := back h p32_16
  have p256_32 : Has g f 256 32 (0) := freeStep h g 256 32 rfl
  have p32_256 : Has g f 32 256 (0) := back h p256_32
  have c8 : circuit f 16 8 1 2 = g := m (8,1,2) (by decide)
  have p1_2 : Has g f 1 2 (1) := by
    unfold Has
    have e := c8
    rw [circuit,h.reverse 8 16,h.tree 8 16 rfl,h.reverse 1 8,h.tree 1 8 rfl,h.tree 2 16 rfl] at e
    simpa using e
  have p2_1 : Has g f 2 1 (-1) := back h p1_2
  have c2 : circuit f 16 2 4 32 = g := m (2,4,32) (by decide)
  have p4_32 : Has g f 4 32 (1) := by
    unfold Has
    have e := c2
    rw [circuit,h.reverse 2 16,h.tree 2 16 rfl,h.reverse 4 2,h.tree 4 2 rfl,h.tree 32 16 rfl] at e
    simpa using e
  have p32_4 : Has g f 32 4 (-1) := back h p4_32
  have c128 : circuit f 16 128 64 8 = g := m (128,64,8) (by decide)
  have p64_8 : Has g f 64 8 (1) := by
    unfold Has
    have e := c128
    rw [circuit,h.reverse 128 16,h.tree 128 16 rfl,h.reverse 64 128,h.tree 64 128 rfl,h.tree 8 16 rfl] at e
    simpa using e
  have p8_64 : Has g f 8 64 (-1) := back h p64_8
  have c32 : circuit f 16 32 256 128 = g := m (32,256,128) (by decide)
  have p256_128 : Has g f 256 128 (1) := by
    unfold Has
    have e := c32
    rw [circuit,h.reverse 32 16,h.tree 32 16 rfl,h.reverse 256 32,h.tree 256 32 rfl,h.tree 128 16 rfl] at e
    simpa using e
  have p128_256 : Has g f 128 256 (-1) := back h p256_128
  have g1 : GoodAt f g 1 :=
    ⟨(consAll (x := 2) (p := (fun v : Nat => ∃ n : Int, Has g f 1 v n)) (Exists.intro (1) p1_2)
    (consAll (x := 8) (p := (fun v : Nat => ∃ n : Int, Has g f 1 v n)) (Exists.intro (0) p1_8)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 1 v n))))),
    (consAll (x := (2,16,8)) (p := (fun e : Nat × Nat × Nat => circuit f 1 e.1 e.2.1 e.2.2 = g)) (makeTurn p1_2 p2_16 p16_8 p8_1 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 1 e.1 e.2.1 e.2.2 = g))))⟩
  have g2 : GoodAt f g 2 :=
    ⟨(consAll (x := 1) (p := (fun v : Nat => ∃ n : Int, Has g f 2 v n)) (Exists.intro (-1) p2_1)
    (consAll (x := 4) (p := (fun v : Nat => ∃ n : Int, Has g f 2 v n)) (Exists.intro (0) p2_4)
    (consAll (x := 16) (p := (fun v : Nat => ∃ n : Int, Has g f 2 v n)) (Exists.intro (0) p2_16)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 2 v n)))))),
    (consAll (x := (16,8,1)) (p := (fun e : Nat × Nat × Nat => circuit f 2 e.1 e.2.1 e.2.2 = g)) (makeTurn p2_16 p16_8 p8_1 p1_2 rfl)
    (consAll (x := (4,32,16)) (p := (fun e : Nat × Nat × Nat => circuit f 2 e.1 e.2.1 e.2.2 = g)) (makeTurn p2_4 p4_32 p32_16 p16_2 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 2 e.1 e.2.1 e.2.2 = g)))))⟩
  have g4 : GoodAt f g 4 :=
    ⟨(consAll (x := 2) (p := (fun v : Nat => ∃ n : Int, Has g f 4 v n)) (Exists.intro (0) p4_2)
    (consAll (x := 32) (p := (fun v : Nat => ∃ n : Int, Has g f 4 v n)) (Exists.intro (1) p4_32)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 4 v n))))),
    (consAll (x := (32,16,2)) (p := (fun e : Nat × Nat × Nat => circuit f 4 e.1 e.2.1 e.2.2 = g)) (makeTurn p4_32 p32_16 p16_2 p2_4 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 4 e.1 e.2.1 e.2.2 = g))))⟩
  have g8 : GoodAt f g 8 :=
    ⟨(consAll (x := 16) (p := (fun v : Nat => ∃ n : Int, Has g f 8 v n)) (Exists.intro (0) p8_16)
    (consAll (x := 1) (p := (fun v : Nat => ∃ n : Int, Has g f 8 v n)) (Exists.intro (0) p8_1)
    (consAll (x := 64) (p := (fun v : Nat => ∃ n : Int, Has g f 8 v n)) (Exists.intro (-1) p8_64)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 8 v n)))))),
    (consAll (x := (1,2,16)) (p := (fun e : Nat × Nat × Nat => circuit f 8 e.1 e.2.1 e.2.2 = g)) (makeTurn p8_1 p1_2 p2_16 p16_8 rfl)
    (consAll (x := (16,128,64)) (p := (fun e : Nat × Nat × Nat => circuit f 8 e.1 e.2.1 e.2.2 = g)) (makeTurn p8_16 p16_128 p128_64 p64_8 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 8 e.1 e.2.1 e.2.2 = g)))))⟩
  have g16 : GoodAt f g 16 :=
    ⟨(consAll (x := 8) (p := (fun v : Nat => ∃ n : Int, Has g f 16 v n)) (Exists.intro (0) p16_8)
    (consAll (x := 32) (p := (fun v : Nat => ∃ n : Int, Has g f 16 v n)) (Exists.intro (0) p16_32)
    (consAll (x := 2) (p := (fun v : Nat => ∃ n : Int, Has g f 16 v n)) (Exists.intro (0) p16_2)
    (consAll (x := 128) (p := (fun v : Nat => ∃ n : Int, Has g f 16 v n)) (Exists.intro (0) p16_128)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 16 v n))))))),
    (consAll (x := (8,1,2)) (p := (fun e : Nat × Nat × Nat => circuit f 16 e.1 e.2.1 e.2.2 = g)) (makeTurn p16_8 p8_1 p1_2 p2_16 rfl)
    (consAll (x := (2,4,32)) (p := (fun e : Nat × Nat × Nat => circuit f 16 e.1 e.2.1 e.2.2 = g)) (makeTurn p16_2 p2_4 p4_32 p32_16 rfl)
    (consAll (x := (128,64,8)) (p := (fun e : Nat × Nat × Nat => circuit f 16 e.1 e.2.1 e.2.2 = g)) (makeTurn p16_128 p128_64 p64_8 p8_16 rfl)
    (consAll (x := (32,256,128)) (p := (fun e : Nat × Nat × Nat => circuit f 16 e.1 e.2.1 e.2.2 = g)) (makeTurn p16_32 p32_256 p256_128 p128_16 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 16 e.1 e.2.1 e.2.2 = g)))))))⟩
  have g32 : GoodAt f g 32 :=
    ⟨(consAll (x := 16) (p := (fun v : Nat => ∃ n : Int, Has g f 32 v n)) (Exists.intro (0) p32_16)
    (consAll (x := 4) (p := (fun v : Nat => ∃ n : Int, Has g f 32 v n)) (Exists.intro (-1) p32_4)
    (consAll (x := 256) (p := (fun v : Nat => ∃ n : Int, Has g f 32 v n)) (Exists.intro (0) p32_256)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 32 v n)))))),
    (consAll (x := (16,2,4)) (p := (fun e : Nat × Nat × Nat => circuit f 32 e.1 e.2.1 e.2.2 = g)) (makeTurn p32_16 p16_2 p2_4 p4_32 rfl)
    (consAll (x := (256,128,16)) (p := (fun e : Nat × Nat × Nat => circuit f 32 e.1 e.2.1 e.2.2 = g)) (makeTurn p32_256 p256_128 p128_16 p16_32 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 32 e.1 e.2.1 e.2.2 = g)))))⟩
  have g64 : GoodAt f g 64 :=
    ⟨(consAll (x := 128) (p := (fun v : Nat => ∃ n : Int, Has g f 64 v n)) (Exists.intro (0) p64_128)
    (consAll (x := 8) (p := (fun v : Nat => ∃ n : Int, Has g f 64 v n)) (Exists.intro (1) p64_8)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 64 v n))))),
    (consAll (x := (8,16,128)) (p := (fun e : Nat × Nat × Nat => circuit f 64 e.1 e.2.1 e.2.2 = g)) (makeTurn p64_8 p8_16 p16_128 p128_64 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 64 e.1 e.2.1 e.2.2 = g))))⟩
  have g128 : GoodAt f g 128 :=
    ⟨(consAll (x := 64) (p := (fun v : Nat => ∃ n : Int, Has g f 128 v n)) (Exists.intro (0) p128_64)
    (consAll (x := 256) (p := (fun v : Nat => ∃ n : Int, Has g f 128 v n)) (Exists.intro (-1) p128_256)
    (consAll (x := 16) (p := (fun v : Nat => ∃ n : Int, Has g f 128 v n)) (Exists.intro (0) p128_16)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 128 v n)))))),
    (consAll (x := (64,8,16)) (p := (fun e : Nat × Nat × Nat => circuit f 128 e.1 e.2.1 e.2.2 = g)) (makeTurn p128_64 p64_8 p8_16 p16_128 rfl)
    (consAll (x := (16,32,256)) (p := (fun e : Nat × Nat × Nat => circuit f 128 e.1 e.2.1 e.2.2 = g)) (makeTurn p128_16 p16_32 p32_256 p256_128 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 128 e.1 e.2.1 e.2.2 = g)))))⟩
  have g256 : GoodAt f g 256 :=
    ⟨(consAll (x := 128) (p := (fun v : Nat => ∃ n : Int, Has g f 256 v n)) (Exists.intro (1) p256_128)
    (consAll (x := 32) (p := (fun v : Nat => ∃ n : Int, Has g f 256 v n)) (Exists.intro (0) p256_32)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 256 v n))))),
    (consAll (x := (128,16,32)) (p := (fun e : Nat × Nat × Nat => circuit f 256 e.1 e.2.1 e.2.2 = g)) (makeTurn p256_128 p128_16 p16_32 p32_256 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 256 e.1 e.2.1 e.2.2 = g))))⟩
  exact (consAll (x := 1) (p := (GoodAt f g)) g1
    (consAll (x := 2) (p := (GoodAt f g)) g2
    (consAll (x := 4) (p := (GoodAt f g)) g4
    (consAll (x := 8) (p := (GoodAt f g)) g8
    (consAll (x := 16) (p := (GoodAt f g)) g16
    (consAll (x := 32) (p := (GoodAt f g)) g32
    (consAll (x := 64) (p := (GoodAt f g)) g64
    (consAll (x := 128) (p := (GoodAt f g)) g128
    (consAll (x := 256) (p := (GoodAt f g)) g256
    (nilAll (p := (GoodAt f g))))))))))))

theorem one (h : Raw f) {g : A} (m : Four f g) : ∃ G, Certified f 1 G := by
  let a := frame f tree1 20
  have k : Four (change f a) (a 16 + (g + -a 16)) := by
    intro e j
    rw [transform,m e j]
  exact ⟨_,extract (patch1 (normalize tree1OK h) k)⟩
#print axioms one
end Window
