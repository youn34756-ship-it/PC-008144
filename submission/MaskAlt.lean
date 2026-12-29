import MaskTurn
namespace Window
variable {A : Type} [AddGroup A] {f : Label A} {T : Nat} {g : A}
def Alt2 (f : Label A) := circuit f 40 33 34 48 = circuit f 40 48 160 96
theorem borrow2 (h : Normal f T) (p : Alt2 f) {i j k l m n r : Int}
    (hi : Has g f 160 48 i) (hj : Has g f 48 40 j) (hk : Has g f 40 33 k) (hl : Has g f 33 34 l) (hm : Has g f 34 48 m) (hn : Has g f 48 40 n) (hr : Has g f 40 96 r)
    : Has g f 96 160 (-(i+(j+(k+(l+(m+(n+r))))))) := by
  unfold Has at *
  unfold Alt2 circuit at p
  rw [h.reverse 48 40, h.reverse 160 48, h.reverse 96 160, h.reverse 40 96] at p
  rw [neg_zsmul, add_zsmul, add_zsmul, add_zsmul, add_zsmul, add_zsmul, add_zsmul,
    ← hi, ← hj, ← hk, ← hl, ← hm, ← hn, ← hr]
  rw [← add_assoc (f 34 48), ← add_assoc (f 33 34), ← add_assoc (f 40 33), p]
  simp only [add_assoc, neg_neg, add_neg_cancel_left, neg_add_cancel, add_zero]
theorem restore2 (f : Label A) (h : Normal f tree2) (q : Alt2 f) : Borrow f := by
  let g := f 6 34
  have p160_48 : Has g f 160 48 (0) := freeStep h g 160 48 rfl
  have p48_160 : Has g f 48 160 (0) := back h p160_48
  have p132_20 : Has g f 132 20 (0) := freeStep h g 132 20 rfl
  have p20_132 : Has g f 20 132 (0) := back h p132_20
  have p96_40 : Has g f 96 40 (0) := freeStep h g 96 40 rfl
  have p40_96 : Has g f 40 96 (0) := back h p96_40
  have p48_40 : Has g f 48 40 (0) := freeStep h g 48 40 rfl
  have p40_48 : Has g f 40 48 (0) := back h p48_40
  have p130_18 : Has g f 130 18 (0) := freeStep h g 130 18 rfl
  have p18_130 : Has g f 18 130 (0) := back h p130_18
  have p34_18 : Has g f 34 18 (0) := freeStep h g 34 18 rfl
  have p18_34 : Has g f 18 34 (0) := back h p34_18
  have p68_12 : Has g f 68 12 (0) := freeStep h g 68 12 rfl
  have p12_68 : Has g f 12 68 (0) := back h p68_12
  have p20_12 : Has g f 20 12 (0) := freeStep h g 20 12 rfl
  have p12_20 : Has g f 12 20 (0) := back h p20_12
  have p40_12 : Has g f 40 12 (0) := freeStep h g 40 12 rfl
  have p12_40 : Has g f 12 40 (0) := back h p40_12
  have p33_5 : Has g f 33 5 (0) := freeStep h g 33 5 rfl
  have p6_5 : Has g f 6 5 (0) := freeStep h g 6 5 rfl
  have p5_6 : Has g f 5 6 (0) := back h p6_5
  have p66_10 : Has g f 66 10 (0) := freeStep h g 66 10 rfl
  have p18_10 : Has g f 18 10 (0) := freeStep h g 18 10 rfl
  have p10_18 : Has g f 10 18 (0) := back h p18_10
  have p24_10 : Has g f 24 10 (0) := freeStep h g 24 10 rfl
  have p10_24 : Has g f 10 24 (0) := back h p24_10
  have p12_10 : Has g f 12 10 (0) := freeStep h g 12 10 rfl
  have p10_12 : Has g f 10 12 (0) := back h p12_10
  have p9_10 : Has g f 9 10 (0) := freeStep h g 9 10 rfl
  have p10_9 : Has g f 10 9 (0) := back h p9_10
  have p17_3 : Has g f 17 3 (0) := freeStep h g 17 3 rfl
  have p5_3 : Has g f 5 3 (0) := freeStep h g 5 3 rfl
  have p10_3 : Has g f 10 3 (0) := freeStep h g 10 3 rfl
  have p3_10 : Has g f 3 10 (0) := back h p10_3
  have p6_34 : Has g f 6 34 (1) := first f 6 34
  have p12_5 : Has g f 12 5 (0) := deduce h p5_3 p3_10 p10_12 rfl
  have p5_12 : Has g f 5 12 (0) := back h p12_5
  have p24_17 : Has g f 24 17 (0) := deduce h p17_3 p3_10 p10_24 rfl
  have p17_24 : Has g f 17 24 (0) := back h p24_17
  have p34_33 : Has g f 34 33 (-1) := deduce h p33_5 p5_6 p6_34 rfl
  have p33_34 : Has g f 33 34 (1) := back h p34_33
  have p40_33 : Has g f 40 33 (0) := deduce h p33_5 p5_12 p12_40 rfl
  have p9_17 : Has g f 9 17 (0) := deduce h p17_24 p24_10 p10_9 rfl
  have p17_9 : Has g f 17 9 (0) := back h p9_17
  have p20_18 : Has g f 20 18 (0) := deduce h p18_10 p10_12 p12_20 rfl
  have p18_20 : Has g f 18 20 (0) := back h p20_18
  have p68_66 : Has g f 68 66 (0) := deduce h p66_10 p10_12 p12_68 rfl
  have p66_68 : Has g f 66 68 (0) := back h p68_66
  have p48_20 : Has g f 48 20 (0) := deduce h p20_12 p12_40 p40_48 rfl
  have p20_48 : Has g f 20 48 (0) := back h p48_20
  have p96_68 : Has g f 96 68 (0) := deduce h p68_12 p12_40 p40_96 rfl
  have p68_96 : Has g f 68 96 (0) := back h p96_68
  have p132_130 : Has g f 132 130 (0) := deduce h p130_18 p18_20 p20_132 rfl
  have p34_48 : Has g f 34 48 (0) := deduce h p48_20 p20_18 p18_34 rfl
  have p160_132 : Has g f 160 132 (0) := deduce h p132_20 p20_48 p48_160 rfl
  have p96_160 : Has g f 96 160 (-1) := borrow2 h q p160_48 p48_40 p40_33 p33_34 p34_48 p48_40 p40_96
  have p18_17 : Has g f 18 17 (0) := deduce h p17_9 p9_10 p10_18 rfl
  have p17_18 : Has g f 17 18 (0) := back h p18_17
  have p33_17 : Has g f 33 17 (1) := deduce h p17_18 p18_34 p34_33 rfl
  have p24_40 : Has g f 24 40 (-1) := deduce h p40_33 p33_17 p17_24 rfl
  have p40_24 : Has g f 40 24 (1) := back h p24_40
  have p132_68 : Has g f 132 68 (1) := deduce h p68_96 p96_160 p160_132 rfl
  have p68_132 : Has g f 68 132 (-1) := back h p132_68
  have p130_66 : Has g f 130 66 (1) := deduce h p66_68 p68_132 p132_130 rfl
  have u : circuit f 10 12 40 24 = g := makeTurn p10_12 p12_40 p40_24 p24_10 rfl
  have v : circuit f 10 18 130 66 = g := makeTurn p10_18 p18_130 p130_66 p66_10 rfl
  exact u.trans v.symm
#print axioms restore2
def Alt6 (f : Label A) := circuit f 130 144 136 129 = circuit f 130 132 160 144
theorem borrow6 (h : Normal f T) (p : Alt6 f) {i j k l m n r : Int}
    (hi : Has g f 160 132 i) (hj : Has g f 132 130 j) (hk : Has g f 130 144 k) (hl : Has g f 144 136 l) (hm : Has g f 136 129 m) (hn : Has g f 129 130 n) (hr : Has g f 130 144 r)
    : Has g f 144 160 (-(i+(j+(k+(l+(m+(n+r))))))) := by
  unfold Has at *
  unfold Alt6 circuit at p
  rw [h.reverse 132 130, h.reverse 160 132, h.reverse 144 160, h.reverse 130 144] at p
  rw [neg_zsmul, add_zsmul, add_zsmul, add_zsmul, add_zsmul, add_zsmul, add_zsmul,
    ← hi, ← hj, ← hk, ← hl, ← hm, ← hn, ← hr]
  rw [← add_assoc (f 136 129), ← add_assoc (f 144 136), ← add_assoc (f 130 144), p]
  simp only [add_assoc, neg_neg, add_neg_cancel_left, neg_add_cancel, add_zero]
theorem restore6 (f : Label A) (h : Normal f tree2) (q : Alt6 f) : Borrow f := by
  let g := f 130 66
  have p160_48 : Has g f 160 48 (0) := freeStep h g 160 48 rfl
  have p48_160 : Has g f 48 160 (0) := back h p160_48
  have p144_80 : Has g f 144 80 (0) := freeStep h g 144 80 rfl
  have p80_144 : Has g f 80 144 (0) := back h p144_80
  have p192_80 : Has g f 192 80 (0) := freeStep h g 192 80 rfl
  have p80_192 : Has g f 80 192 (0) := back h p192_80
  have p132_20 : Has g f 132 20 (0) := freeStep h g 132 20 rfl
  have p20_132 : Has g f 20 132 (0) := back h p132_20
  have p96_40 : Has g f 96 40 (0) := freeStep h g 96 40 rfl
  have p40_96 : Has g f 40 96 (0) := back h p96_40
  have p48_40 : Has g f 48 40 (0) := freeStep h g 48 40 rfl
  have p40_48 : Has g f 40 48 (0) := back h p48_40
  have p72_65 : Has g f 72 65 (0) := freeStep h g 72 65 rfl
  have p65_72 : Has g f 65 72 (0) := back h p72_65
  have p130_18 : Has g f 130 18 (0) := freeStep h g 130 18 rfl
  have p18_130 : Has g f 18 130 (0) := back h p130_18
  have p136_24 : Has g f 136 24 (0) := freeStep h g 136 24 rfl
  have p24_136 : Has g f 24 136 (0) := back h p136_24
  have p80_24 : Has g f 80 24 (0) := freeStep h g 80 24 rfl
  have p24_80 : Has g f 24 80 (0) := back h p80_24
  have p68_12 : Has g f 68 12 (0) := freeStep h g 68 12 rfl
  have p12_68 : Has g f 12 68 (0) := back h p68_12
  have p20_12 : Has g f 20 12 (0) := freeStep h g 20 12 rfl
  have p12_20 : Has g f 12 20 (0) := back h p20_12
  have p40_12 : Has g f 40 12 (0) := freeStep h g 40 12 rfl
  have p12_40 : Has g f 12 40 (0) := back h p40_12
  have p65_9 : Has g f 65 9 (0) := freeStep h g 65 9 rfl
  have p129_17 : Has g f 129 17 (0) := freeStep h g 129 17 rfl
  have p66_10 : Has g f 66 10 (0) := freeStep h g 66 10 rfl
  have p10_66 : Has g f 10 66 (0) := back h p66_10
  have p18_10 : Has g f 18 10 (0) := freeStep h g 18 10 rfl
  have p10_18 : Has g f 10 18 (0) := back h p18_10
  have p24_10 : Has g f 24 10 (0) := freeStep h g 24 10 rfl
  have p10_24 : Has g f 10 24 (0) := back h p24_10
  have p12_10 : Has g f 12 10 (0) := freeStep h g 12 10 rfl
  have p10_12 : Has g f 10 12 (0) := back h p12_10
  have p9_10 : Has g f 9 10 (0) := freeStep h g 9 10 rfl
  have p10_9 : Has g f 10 9 (0) := back h p9_10
  have p17_3 : Has g f 17 3 (0) := freeStep h g 17 3 rfl
  have p10_3 : Has g f 10 3 (0) := freeStep h g 10 3 rfl
  have p3_10 : Has g f 3 10 (0) := back h p10_3
  have p130_66 : Has g f 130 66 (1) := first f 130 66
  have p66_130 : Has g f 66 130 (-1) := back h p130_66
  have p24_17 : Has g f 24 17 (0) := deduce h p17_3 p3_10 p10_24 rfl
  have p17_24 : Has g f 17 24 (0) := back h p24_17
  have p66_65 : Has g f 66 65 (0) := deduce h p65_9 p9_10 p10_66 rfl
  have p65_66 : Has g f 65 66 (0) := back h p66_65
  have p9_17 : Has g f 9 17 (0) := deduce h p17_24 p24_10 p10_9 rfl
  have p17_9 : Has g f 17 9 (0) := back h p9_17
  have p20_18 : Has g f 20 18 (0) := deduce h p18_10 p10_12 p12_20 rfl
  have p18_20 : Has g f 18 20 (0) := back h p20_18
  have p68_66 : Has g f 68 66 (0) := deduce h p66_10 p10_12 p12_68 rfl
  have p66_68 : Has g f 66 68 (0) := back h p68_66
  have p80_66 : Has g f 80 66 (0) := deduce h p66_10 p10_24 p24_80 rfl
  have p66_80 : Has g f 66 80 (0) := back h p80_66
  have p48_20 : Has g f 48 20 (0) := deduce h p20_12 p12_40 p40_48 rfl
  have p20_48 : Has g f 20 48 (0) := back h p48_20
  have p96_68 : Has g f 96 68 (0) := deduce h p68_12 p12_40 p40_96 rfl
  have p68_96 : Has g f 68 96 (0) := back h p96_68
  have p136_129 : Has g f 136 129 (0) := deduce h p129_17 p17_24 p24_136 rfl
  have p132_130 : Has g f 132 130 (0) := deduce h p130_18 p18_20 p20_132 rfl
  have p160_132 : Has g f 160 132 (0) := deduce h p132_20 p20_48 p48_160 rfl
  have p192_136 : Has g f 192 136 (0) := deduce h p136_24 p24_80 p80_192 rfl
  have p136_192 : Has g f 136 192 (0) := back h p192_136
  have p68_132 : Has g f 68 132 (-1) := deduce h p132_130 p130_66 p66_68 rfl
  have p132_68 : Has g f 132 68 (1) := back h p68_132
  have p144_130 : Has g f 144 130 (-1) := deduce h p130_66 p66_80 p80_144 rfl
  have p130_144 : Has g f 130 144 (1) := back h p144_130
  have p96_160 : Has g f 96 160 (-1) := deduce h p160_132 p132_68 p68_96 rfl
  have p18_17 : Has g f 18 17 (0) := deduce h p17_9 p9_10 p10_18 rfl
  have p17_18 : Has g f 17 18 (0) := back h p18_17
  have p130_129 : Has g f 130 129 (0) := deduce h p129_17 p17_18 p18_130 rfl
  have p129_130 : Has g f 129 130 (0) := back h p130_129
  have p129_65 : Has g f 129 65 (1) := deduce h p65_66 p66_130 p130_129 rfl
  have p72_136 : Has g f 72 136 (-1) := deduce h p136_129 p129_65 p65_72 rfl
  have p136_72 : Has g f 136 72 (1) := back h p72_136
  have p80_72 : Has g f 80 72 (1) := deduce h p72_136 p136_192 p192_80 rfl
  have p72_80 : Has g f 72 80 (-1) := back h p80_72
  have p144_136 : Has g f 144 136 (0) := deduce h p136_72 p72_80 p80_144 rfl
  have p144_160 : Has g f 144 160 (-2) := borrow6 h q p160_132 p132_130 p130_144 p144_136 p136_129 p129_130 p130_144
  have p160_144 : Has g f 160 144 (2) := back h p144_160
  have p80_96 : Has g f 80 96 (-1) := deduce h p96_160 p160_144 p144_80 rfl
  have p40_24 : Has g f 40 24 (1) := deduce h p24_80 p80_96 p96_40 rfl
  have u : circuit f 10 12 40 24 = g := makeTurn p10_12 p12_40 p40_24 p24_10 rfl
  have v : circuit f 10 18 130 66 = g := makeTurn p10_18 p18_130 p130_66 p66_10 rfl
  exact u.trans v.symm
#print axioms restore6
end Window
