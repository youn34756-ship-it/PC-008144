import Token
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
namespace Window
def tree2 : Nat := 36625621028508416592280864966175579358858601056959474306598288918513177004727128546747437349250315685210476512566755911907607108442736543989567082808657998744411302999645378551776565914721520478716313373592814707772837584361562543902509709430306021829300922387694980669072423467385123426177790227445491994442610453164058591674588311013619029770491029525735924594534593924619703756974041552161336952068530591317597945970397133504890926552291217348955253397709452596599614303753662001606425976607625254125307741651662843240455050795105872521711563334078896333372310735740325454678256312970517742656840738843650308110473383912861461083064924611923270658202590977279841088444023231646444976793013249470632101870477100542274803822610474195116715521134248388684345795480746424661333646306592482404289571958658909010700429846182345264900600425515295207105861089060545310463088878222112028882643701538563849613949139983829197998129378872071620364322843498959547831654850616221158284709266963503236793161412096813836106015629816915031148921492921647104
theorem patch2 {A : Type*} [AddGroup A] (f : Label A) (h : Normal f tree2) (q : Borrow f) :
    ∃ g : A, ∀ u ∈ states 2, GoodAt f g u := by
  let g := f 6 34
  have p10_3 : Has g f 10 3 (0) := freeStep h g 10 3 rfl
  have p3_10 : Has g f 3 10 (0) := back h p10_3
  have p5_3 : Has g f 5 3 (0) := freeStep h g 5 3 rfl
  have p3_5 : Has g f 3 5 (0) := back h p5_3
  have p17_3 : Has g f 17 3 (0) := freeStep h g 17 3 rfl
  have p3_17 : Has g f 3 17 (0) := back h p17_3
  have p9_10 : Has g f 9 10 (0) := freeStep h g 9 10 rfl
  have p10_9 : Has g f 10 9 (0) := back h p9_10
  have p12_10 : Has g f 12 10 (0) := freeStep h g 12 10 rfl
  have p10_12 : Has g f 10 12 (0) := back h p12_10
  have p24_10 : Has g f 24 10 (0) := freeStep h g 24 10 rfl
  have p10_24 : Has g f 10 24 (0) := back h p24_10
  have p18_10 : Has g f 18 10 (0) := freeStep h g 18 10 rfl
  have p10_18 : Has g f 10 18 (0) := back h p18_10
  have p66_10 : Has g f 66 10 (0) := freeStep h g 66 10 rfl
  have p10_66 : Has g f 10 66 (0) := back h p66_10
  have p6_5 : Has g f 6 5 (0) := freeStep h g 6 5 rfl
  have p5_6 : Has g f 5 6 (0) := back h p6_5
  have p33_5 : Has g f 33 5 (0) := freeStep h g 33 5 rfl
  have p5_33 : Has g f 5 33 (0) := back h p33_5
  have p129_17 : Has g f 129 17 (0) := freeStep h g 129 17 rfl
  have p17_129 : Has g f 17 129 (0) := back h p129_17
  have p65_9 : Has g f 65 9 (0) := freeStep h g 65 9 rfl
  have p9_65 : Has g f 9 65 (0) := back h p65_9
  have p40_12 : Has g f 40 12 (0) := freeStep h g 40 12 rfl
  have p12_40 : Has g f 12 40 (0) := back h p40_12
  have p20_12 : Has g f 20 12 (0) := freeStep h g 20 12 rfl
  have p12_20 : Has g f 12 20 (0) := back h p20_12
  have p68_12 : Has g f 68 12 (0) := freeStep h g 68 12 rfl
  have p12_68 : Has g f 12 68 (0) := back h p68_12
  have p80_24 : Has g f 80 24 (0) := freeStep h g 80 24 rfl
  have p24_80 : Has g f 24 80 (0) := back h p80_24
  have p136_24 : Has g f 136 24 (0) := freeStep h g 136 24 rfl
  have p24_136 : Has g f 24 136 (0) := back h p136_24
  have p34_18 : Has g f 34 18 (0) := freeStep h g 34 18 rfl
  have p18_34 : Has g f 18 34 (0) := back h p34_18
  have p130_18 : Has g f 130 18 (0) := freeStep h g 130 18 rfl
  have p18_130 : Has g f 18 130 (0) := back h p130_18
  have p257_33 : Has g f 257 33 (0) := freeStep h g 257 33 rfl
  have p33_257 : Has g f 33 257 (0) := back h p257_33
  have p72_65 : Has g f 72 65 (0) := freeStep h g 72 65 rfl
  have p65_72 : Has g f 65 72 (0) := back h p72_65
  have p48_40 : Has g f 48 40 (0) := freeStep h g 48 40 rfl
  have p40_48 : Has g f 40 48 (0) := back h p48_40
  have p96_40 : Has g f 96 40 (0) := freeStep h g 96 40 rfl
  have p40_96 : Has g f 40 96 (0) := back h p96_40
  have p264_40 : Has g f 264 40 (0) := freeStep h g 264 40 rfl
  have p40_264 : Has g f 40 264 (0) := back h p264_40
  have p36_20 : Has g f 36 20 (0) := freeStep h g 36 20 rfl
  have p20_36 : Has g f 20 36 (0) := back h p36_20
  have p132_20 : Has g f 132 20 (0) := freeStep h g 132 20 rfl
  have p20_132 : Has g f 20 132 (0) := back h p132_20
  have p192_80 : Has g f 192 80 (0) := freeStep h g 192 80 rfl
  have p80_192 : Has g f 80 192 (0) := back h p192_80
  have p144_80 : Has g f 144 80 (0) := freeStep h g 144 80 rfl
  have p80_144 : Has g f 80 144 (0) := back h p144_80
  have p258_34 : Has g f 258 34 (0) := freeStep h g 258 34 rfl
  have p34_258 : Has g f 34 258 (0) := back h p258_34
  have p160_48 : Has g f 160 48 (0) := freeStep h g 160 48 rfl
  have p48_160 : Has g f 48 160 (0) := back h p160_48
  have p272_48 : Has g f 272 48 (0) := freeStep h g 272 48 rfl
  have p48_272 : Has g f 48 272 (0) := back h p272_48
  have p320_96 : Has g f 320 96 (0) := freeStep h g 320 96 rfl
  have p96_320 : Has g f 96 320 (0) := back h p320_96
  have p260_36 : Has g f 260 36 (0) := freeStep h g 260 36 rfl
  have p36_260 : Has g f 36 260 (0) := back h p260_36
  have p384_160 : Has g f 384 160 (0) := freeStep h g 384 160 rfl
  have p160_384 : Has g f 160 384 (0) := back h p384_160
  have p288_160 : Has g f 288 160 (0) := freeStep h g 288 160 rfl
  have p160_288 : Has g f 160 288 (0) := back h p288_160
  have p6_34 : Has g f 6 34 (1) := first f 6 34
  have p34_6 : Has g f 34 6 (-1) := back h p6_34
  have p12_5 : Has g f 12 5 (0) := deduce h p5_3 p3_10 p10_12 rfl
  have p5_12 : Has g f 5 12 (0) := back h p12_5
  have p24_17 : Has g f 24 17 (0) := deduce h p17_3 p3_10 p10_24 rfl
  have p17_24 : Has g f 17 24 (0) := back h p24_17
  have p34_33 : Has g f 34 33 (-1) := deduce h p33_5 p5_6 p6_34 rfl
  have p33_34 : Has g f 33 34 (1) := back h p34_33
  have p40_33 : Has g f 40 33 (0) := deduce h p33_5 p5_12 p12_40 rfl
  have p33_40 : Has g f 33 40 (0) := back h p40_33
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
  have p129_136 : Has g f 129 136 (0) := back h p136_129
  have p36_34 : Has g f 36 34 (0) := deduce h p34_18 p18_20 p20_36 rfl
  have p34_36 : Has g f 34 36 (0) := back h p36_34
  have p132_130 : Has g f 132 130 (0) := deduce h p130_18 p18_20 p20_132 rfl
  have p130_132 : Has g f 130 132 (0) := back h p132_130
  have p34_48 : Has g f 34 48 (0) := deduce h p48_20 p20_18 p18_34 rfl
  have p48_34 : Has g f 48 34 (0) := back h p34_48
  have p160_132 : Has g f 160 132 (0) := deduce h p132_20 p20_48 p48_160 rfl
  have p132_160 : Has g f 132 160 (0) := back h p160_132
  have p192_136 : Has g f 192 136 (0) := deduce h p136_24 p24_80 p80_192 rfl
  have p136_192 : Has g f 136 192 (0) := back h p192_136
  have p258_257 : Has g f 258 257 (-1) := deduce h p257_33 p33_34 p34_258 rfl
  have p257_258 : Has g f 257 258 (1) := back h p258_257
  have p264_257 : Has g f 264 257 (0) := deduce h p257_33 p33_40 p40_264 rfl
  have p257_264 : Has g f 257 264 (0) := back h p264_257
  have p260_258 : Has g f 260 258 (0) := deduce h p258_34 p34_36 p36_260 rfl
  have p258_260 : Has g f 258 260 (0) := back h p260_258
  have p272_258 : Has g f 272 258 (0) := deduce h p258_34 p34_48 p48_272 rfl
  have p258_272 : Has g f 258 272 (0) := back h p272_258
  have p272_264 : Has g f 272 264 (0) := deduce h p264_40 p40_48 p48_272 rfl
  have p264_272 : Has g f 264 272 (0) := back h p272_264
  have p320_264 : Has g f 320 264 (0) := deduce h p264_40 p40_96 p96_320 rfl
  have p264_320 : Has g f 264 320 (0) := back h p320_264
  have p384_272 : Has g f 384 272 (0) := deduce h p272_48 p48_160 p160_384 rfl
  have p272_384 : Has g f 272 384 (0) := back h p384_272
  have p6_20 : Has g f 6 20 (1) := deduce h p20_48 p48_34 p34_6 rfl
  have p20_6 : Has g f 20 6 (-1) := back h p6_20
  have p18_17 : Has g f 18 17 (0) := deduce h p17_9 p9_10 p10_18 rfl
  have p17_18 : Has g f 17 18 (0) := back h p18_17
  have p33_17 : Has g f 33 17 (1) := deduce h p17_18 p18_34 p34_33 rfl
  have p17_33 : Has g f 17 33 (-1) := back h p33_17
  have p130_129 : Has g f 130 129 (0) := deduce h p129_17 p17_18 p18_130 rfl
  have p129_130 : Has g f 129 130 (0) := back h p130_129
  have p24_40 : Has g f 24 40 (-1) := deduce h p40_33 p33_17 p17_24 rfl
  have p40_24 : Has g f 40 24 (1) := back h p24_40
  have p80_96 : Has g f 80 96 (-1) := deduce h p96_40 p40_24 p24_80 rfl
  have p96_80 : Has g f 96 80 (1) := back h p80_96
  have p66_130 : Has g f 66 130 (-1) := borrowed h q p130_18 p18_10 p10_12 p12_40 p40_24 p24_10 p10_66
  have p130_66 : Has g f 130 66 (1) := back h p66_130
  have p129_65 : Has g f 129 65 (1) := deduce h p65_66 p66_130 p130_129 rfl
  have p65_129 : Has g f 65 129 (-1) := back h p129_65
  have p72_136 : Has g f 72 136 (-1) := deduce h p136_129 p129_65 p65_72 rfl
  have p136_72 : Has g f 136 72 (1) := back h p72_136
  have p68_132 : Has g f 68 132 (-1) := deduce h p132_130 p130_66 p66_68 rfl
  have p132_68 : Has g f 132 68 (1) := back h p68_132
  have p144_130 : Has g f 144 130 (-1) := deduce h p130_66 p66_80 p80_144 rfl
  have p130_144 : Has g f 130 144 (1) := back h p144_130
  have p96_160 : Has g f 96 160 (-1) := deduce h p160_132 p132_68 p68_96 rfl
  have p160_96 : Has g f 160 96 (1) := back h p96_160
  have p80_72 : Has g f 80 72 (1) := deduce h p72_136 p136_192 p192_80 rfl
  have p72_80 : Has g f 72 80 (-1) := back h p80_72
  have p160_144 : Has g f 160 144 (2) := deduce h p144_80 p80_96 p96_160 rfl
  have p144_160 : Has g f 144 160 (-2) := back h p160_144
  have p320_384 : Has g f 320 384 (-1) := deduce h p384_160 p160_96 p96_320 rfl
  have p384_320 : Has g f 384 320 (1) := back h p320_384
  have p144_272 : Has g f 144 272 (-2) := deduce h p272_384 p384_160 p160_144 rfl
  have p272_144 : Has g f 272 144 (2) := back h p144_272
  have p144_136 : Has g f 144 136 (0) := deduce h p136_72 p72_80 p80_144 rfl
  have p136_144 : Has g f 136 144 (0) := back h p144_136
  have p258_130 : Has g f 258 130 (1) := deduce h p130_144 p144_272 p272_258 rfl
  have p130_258 : Has g f 130 258 (-1) := back h p258_130
  have p264_136 : Has g f 264 136 (2) := deduce h p136_144 p144_272 p272_264 rfl
  have p136_264 : Has g f 136 264 (-2) := back h p264_136
  have p192_320 : Has g f 192 320 (-2) := deduce h p320_264 p264_136 p136_192 rfl
  have p320_192 : Has g f 320 192 (2) := back h p192_320
  have p288_272 : Has g f 288 272 (0) := deduce h p272_144 p144_160 p160_288 rfl
  have p272_288 : Has g f 272 288 (0) := back h p288_272
  have p257_129 : Has g f 257 129 (2) := deduce h p129_130 p130_258 p258_257 rfl
  have p129_257 : Has g f 129 257 (-2) := back h p257_129
  have p132_260 : Has g f 132 260 (-1) := deduce h p260_258 p258_130 p130_132 rfl
  have p260_132 : Has g f 260 132 (1) := back h p132_260
  have p288_260 : Has g f 288 260 (-1) := deduce h p260_132 p132_160 p160_288 rfl
  have p260_288 : Has g f 260 288 (1) := back h p288_260
  have g3 : GoodAt f g 3 :=
    ⟨(consAll (x := 5) (p := (fun v : Nat => ∃ n : Int, Has g f 3 v n)) (Exists.intro (0) p3_5)
    (consAll (x := 10) (p := (fun v : Nat => ∃ n : Int, Has g f 3 v n)) (Exists.intro (0) p3_10)
    (consAll (x := 17) (p := (fun v : Nat => ∃ n : Int, Has g f 3 v n)) (Exists.intro (0) p3_17)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 3 v n)))))),
    (consAll (x := (5,33,17)) (p := (fun e : Nat × Nat × Nat => circuit f 3 e.1 e.2.1 e.2.2 = g)) (makeTurn p3_5 p5_33 p33_17 p17_3 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 3 e.1 e.2.1 e.2.2 = g))))⟩
  have g5 : GoodAt f g 5 :=
    ⟨(consAll (x := 6) (p := (fun v : Nat => ∃ n : Int, Has g f 5 v n)) (Exists.intro (0) p5_6)
    (consAll (x := 3) (p := (fun v : Nat => ∃ n : Int, Has g f 5 v n)) (Exists.intro (0) p5_3)
    (consAll (x := 12) (p := (fun v : Nat => ∃ n : Int, Has g f 5 v n)) (Exists.intro (0) p5_12)
    (consAll (x := 33) (p := (fun v : Nat => ∃ n : Int, Has g f 5 v n)) (Exists.intro (0) p5_33)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 5 v n))))))),
    (consAll (x := (6,20,12)) (p := (fun e : Nat × Nat × Nat => circuit f 5 e.1 e.2.1 e.2.2 = g)) (makeTurn p5_6 p6_20 p20_12 p12_5 rfl)
    (consAll (x := (33,17,3)) (p := (fun e : Nat × Nat × Nat => circuit f 5 e.1 e.2.1 e.2.2 = g)) (makeTurn p5_33 p33_17 p17_3 p3_5 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 5 e.1 e.2.1 e.2.2 = g)))))⟩
  have g6 : GoodAt f g 6 :=
    ⟨(consAll (x := 5) (p := (fun v : Nat => ∃ n : Int, Has g f 6 v n)) (Exists.intro (0) p6_5)
    (consAll (x := 20) (p := (fun v : Nat => ∃ n : Int, Has g f 6 v n)) (Exists.intro (1) p6_20)
    (consAll (x := 34) (p := (fun v : Nat => ∃ n : Int, Has g f 6 v n)) (Exists.intro (1) p6_34)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 6 v n)))))),
    (consAll (x := (20,12,5)) (p := (fun e : Nat × Nat × Nat => circuit f 6 e.1 e.2.1 e.2.2 = g)) (makeTurn p6_20 p20_12 p12_5 p5_6 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 6 e.1 e.2.1 e.2.2 = g))))⟩
  have g9 : GoodAt f g 9 :=
    ⟨(consAll (x := 10) (p := (fun v : Nat => ∃ n : Int, Has g f 9 v n)) (Exists.intro (0) p9_10)
    (consAll (x := 17) (p := (fun v : Nat => ∃ n : Int, Has g f 9 v n)) (Exists.intro (0) p9_17)
    (consAll (x := 65) (p := (fun v : Nat => ∃ n : Int, Has g f 9 v n)) (Exists.intro (0) p9_65)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 9 v n)))))),
    (consAll (x := (17,129,65)) (p := (fun e : Nat × Nat × Nat => circuit f 9 e.1 e.2.1 e.2.2 = g)) (makeTurn p9_17 p17_129 p129_65 p65_9 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 9 e.1 e.2.1 e.2.2 = g))))⟩
  have g10 : GoodAt f g 10 :=
    ⟨(consAll (x := 9) (p := (fun v : Nat => ∃ n : Int, Has g f 10 v n)) (Exists.intro (0) p10_9)
    (consAll (x := 12) (p := (fun v : Nat => ∃ n : Int, Has g f 10 v n)) (Exists.intro (0) p10_12)
    (consAll (x := 18) (p := (fun v : Nat => ∃ n : Int, Has g f 10 v n)) (Exists.intro (0) p10_18)
    (consAll (x := 3) (p := (fun v : Nat => ∃ n : Int, Has g f 10 v n)) (Exists.intro (0) p10_3)
    (consAll (x := 24) (p := (fun v : Nat => ∃ n : Int, Has g f 10 v n)) (Exists.intro (0) p10_24)
    (consAll (x := 66) (p := (fun v : Nat => ∃ n : Int, Has g f 10 v n)) (Exists.intro (0) p10_66)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 10 v n))))))))),
    (consAll (x := (12,40,24)) (p := (fun e : Nat × Nat × Nat => circuit f 10 e.1 e.2.1 e.2.2 = g)) (makeTurn p10_12 p12_40 p40_24 p24_10 rfl)
    (consAll (x := (18,130,66)) (p := (fun e : Nat × Nat × Nat => circuit f 10 e.1 e.2.1 e.2.2 = g)) (makeTurn p10_18 p18_130 p130_66 p66_10 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 10 e.1 e.2.1 e.2.2 = g)))))⟩
  have g12 : GoodAt f g 12 :=
    ⟨(consAll (x := 10) (p := (fun v : Nat => ∃ n : Int, Has g f 12 v n)) (Exists.intro (0) p12_10)
    (consAll (x := 20) (p := (fun v : Nat => ∃ n : Int, Has g f 12 v n)) (Exists.intro (0) p12_20)
    (consAll (x := 5) (p := (fun v : Nat => ∃ n : Int, Has g f 12 v n)) (Exists.intro (0) p12_5)
    (consAll (x := 40) (p := (fun v : Nat => ∃ n : Int, Has g f 12 v n)) (Exists.intro (0) p12_40)
    (consAll (x := 68) (p := (fun v : Nat => ∃ n : Int, Has g f 12 v n)) (Exists.intro (0) p12_68)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 12 v n)))))))),
    (consAll (x := (5,6,20)) (p := (fun e : Nat × Nat × Nat => circuit f 12 e.1 e.2.1 e.2.2 = g)) (makeTurn p12_5 p5_6 p6_20 p20_12 rfl)
    (consAll (x := (40,24,10)) (p := (fun e : Nat × Nat × Nat => circuit f 12 e.1 e.2.1 e.2.2 = g)) (makeTurn p12_40 p40_24 p24_10 p10_12 rfl)
    (consAll (x := (20,132,68)) (p := (fun e : Nat × Nat × Nat => circuit f 12 e.1 e.2.1 e.2.2 = g)) (makeTurn p12_20 p20_132 p132_68 p68_12 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 12 e.1 e.2.1 e.2.2 = g))))))⟩
  have g17 : GoodAt f g 17 :=
    ⟨(consAll (x := 18) (p := (fun v : Nat => ∃ n : Int, Has g f 17 v n)) (Exists.intro (0) p17_18)
    (consAll (x := 9) (p := (fun v : Nat => ∃ n : Int, Has g f 17 v n)) (Exists.intro (0) p17_9)
    (consAll (x := 33) (p := (fun v : Nat => ∃ n : Int, Has g f 17 v n)) (Exists.intro (-1) p17_33)
    (consAll (x := 24) (p := (fun v : Nat => ∃ n : Int, Has g f 17 v n)) (Exists.intro (0) p17_24)
    (consAll (x := 3) (p := (fun v : Nat => ∃ n : Int, Has g f 17 v n)) (Exists.intro (0) p17_3)
    (consAll (x := 129) (p := (fun v : Nat => ∃ n : Int, Has g f 17 v n)) (Exists.intro (0) p17_129)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 17 v n))))))))),
    (consAll (x := (3,5,33)) (p := (fun e : Nat × Nat × Nat => circuit f 17 e.1 e.2.1 e.2.2 = g)) (makeTurn p17_3 p3_5 p5_33 p33_17 rfl)
    (consAll (x := (129,65,9)) (p := (fun e : Nat × Nat × Nat => circuit f 17 e.1 e.2.1 e.2.2 = g)) (makeTurn p17_129 p129_65 p65_9 p9_17 rfl)
    (consAll (x := (33,257,129)) (p := (fun e : Nat × Nat × Nat => circuit f 17 e.1 e.2.1 e.2.2 = g)) (makeTurn p17_33 p33_257 p257_129 p129_17 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 17 e.1 e.2.1 e.2.2 = g))))))⟩
  have g18 : GoodAt f g 18 :=
    ⟨(consAll (x := 17) (p := (fun v : Nat => ∃ n : Int, Has g f 18 v n)) (Exists.intro (0) p18_17)
    (consAll (x := 20) (p := (fun v : Nat => ∃ n : Int, Has g f 18 v n)) (Exists.intro (0) p18_20)
    (consAll (x := 10) (p := (fun v : Nat => ∃ n : Int, Has g f 18 v n)) (Exists.intro (0) p18_10)
    (consAll (x := 34) (p := (fun v : Nat => ∃ n : Int, Has g f 18 v n)) (Exists.intro (0) p18_34)
    (consAll (x := 130) (p := (fun v : Nat => ∃ n : Int, Has g f 18 v n)) (Exists.intro (0) p18_130)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 18 v n)))))))),
    (consAll (x := (130,66,10)) (p := (fun e : Nat × Nat × Nat => circuit f 18 e.1 e.2.1 e.2.2 = g)) (makeTurn p18_130 p130_66 p66_10 p10_18 rfl)
    (consAll (x := (34,258,130)) (p := (fun e : Nat × Nat × Nat => circuit f 18 e.1 e.2.1 e.2.2 = g)) (makeTurn p18_34 p34_258 p258_130 p130_18 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 18 e.1 e.2.1 e.2.2 = g)))))⟩
  have g20 : GoodAt f g 20 :=
    ⟨(consAll (x := 18) (p := (fun v : Nat => ∃ n : Int, Has g f 20 v n)) (Exists.intro (0) p20_18)
    (consAll (x := 12) (p := (fun v : Nat => ∃ n : Int, Has g f 20 v n)) (Exists.intro (0) p20_12)
    (consAll (x := 36) (p := (fun v : Nat => ∃ n : Int, Has g f 20 v n)) (Exists.intro (0) p20_36)
    (consAll (x := 6) (p := (fun v : Nat => ∃ n : Int, Has g f 20 v n)) (Exists.intro (-1) p20_6)
    (consAll (x := 48) (p := (fun v : Nat => ∃ n : Int, Has g f 20 v n)) (Exists.intro (0) p20_48)
    (consAll (x := 132) (p := (fun v : Nat => ∃ n : Int, Has g f 20 v n)) (Exists.intro (0) p20_132)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 20 v n))))))))),
    (consAll (x := (12,5,6)) (p := (fun e : Nat × Nat × Nat => circuit f 20 e.1 e.2.1 e.2.2 = g)) (makeTurn p20_12 p12_5 p5_6 p6_20 rfl)
    (consAll (x := (132,68,12)) (p := (fun e : Nat × Nat × Nat => circuit f 20 e.1 e.2.1 e.2.2 = g)) (makeTurn p20_132 p132_68 p68_12 p12_20 rfl)
    (consAll (x := (36,260,132)) (p := (fun e : Nat × Nat × Nat => circuit f 20 e.1 e.2.1 e.2.2 = g)) (makeTurn p20_36 p36_260 p260_132 p132_20 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 20 e.1 e.2.1 e.2.2 = g))))))⟩
  have g24 : GoodAt f g 24 :=
    ⟨(consAll (x := 40) (p := (fun v : Nat => ∃ n : Int, Has g f 24 v n)) (Exists.intro (-1) p24_40)
    (consAll (x := 17) (p := (fun v : Nat => ∃ n : Int, Has g f 24 v n)) (Exists.intro (0) p24_17)
    (consAll (x := 10) (p := (fun v : Nat => ∃ n : Int, Has g f 24 v n)) (Exists.intro (0) p24_10)
    (consAll (x := 80) (p := (fun v : Nat => ∃ n : Int, Has g f 24 v n)) (Exists.intro (0) p24_80)
    (consAll (x := 136) (p := (fun v : Nat => ∃ n : Int, Has g f 24 v n)) (Exists.intro (0) p24_136)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 24 v n)))))))),
    (consAll (x := (10,12,40)) (p := (fun e : Nat × Nat × Nat => circuit f 24 e.1 e.2.1 e.2.2 = g)) (makeTurn p24_10 p10_12 p12_40 p40_24 rfl)
    (consAll (x := (40,264,136)) (p := (fun e : Nat × Nat × Nat => circuit f 24 e.1 e.2.1 e.2.2 = g)) (makeTurn p24_40 p40_264 p264_136 p136_24 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 24 e.1 e.2.1 e.2.2 = g)))))⟩
  have g33 : GoodAt f g 33 :=
    ⟨(consAll (x := 34) (p := (fun v : Nat => ∃ n : Int, Has g f 33 v n)) (Exists.intro (1) p33_34)
    (consAll (x := 17) (p := (fun v : Nat => ∃ n : Int, Has g f 33 v n)) (Exists.intro (1) p33_17)
    (consAll (x := 40) (p := (fun v : Nat => ∃ n : Int, Has g f 33 v n)) (Exists.intro (0) p33_40)
    (consAll (x := 5) (p := (fun v : Nat => ∃ n : Int, Has g f 33 v n)) (Exists.intro (0) p33_5)
    (consAll (x := 257) (p := (fun v : Nat => ∃ n : Int, Has g f 33 v n)) (Exists.intro (0) p33_257)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 33 v n)))))))),
    (consAll (x := (34,48,40)) (p := (fun e : Nat × Nat × Nat => circuit f 33 e.1 e.2.1 e.2.2 = g)) (makeTurn p33_34 p34_48 p48_40 p40_33 rfl)
    (consAll (x := (17,3,5)) (p := (fun e : Nat × Nat × Nat => circuit f 33 e.1 e.2.1 e.2.2 = g)) (makeTurn p33_17 p17_3 p3_5 p5_33 rfl)
    (consAll (x := (257,129,17)) (p := (fun e : Nat × Nat × Nat => circuit f 33 e.1 e.2.1 e.2.2 = g)) (makeTurn p33_257 p257_129 p129_17 p17_33 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 33 e.1 e.2.1 e.2.2 = g))))))⟩
  have g34 : GoodAt f g 34 :=
    ⟨(consAll (x := 33) (p := (fun v : Nat => ∃ n : Int, Has g f 34 v n)) (Exists.intro (-1) p34_33)
    (consAll (x := 36) (p := (fun v : Nat => ∃ n : Int, Has g f 34 v n)) (Exists.intro (0) p34_36)
    (consAll (x := 18) (p := (fun v : Nat => ∃ n : Int, Has g f 34 v n)) (Exists.intro (0) p34_18)
    (consAll (x := 48) (p := (fun v : Nat => ∃ n : Int, Has g f 34 v n)) (Exists.intro (0) p34_48)
    (consAll (x := 6) (p := (fun v : Nat => ∃ n : Int, Has g f 34 v n)) (Exists.intro (-1) p34_6)
    (consAll (x := 258) (p := (fun v : Nat => ∃ n : Int, Has g f 34 v n)) (Exists.intro (0) p34_258)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 34 v n))))))))),
    (consAll (x := (48,40,33)) (p := (fun e : Nat × Nat × Nat => circuit f 34 e.1 e.2.1 e.2.2 = g)) (makeTurn p34_48 p48_40 p40_33 p33_34 rfl)
    (consAll (x := (258,130,18)) (p := (fun e : Nat × Nat × Nat => circuit f 34 e.1 e.2.1 e.2.2 = g)) (makeTurn p34_258 p258_130 p130_18 p18_34 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 34 e.1 e.2.1 e.2.2 = g)))))⟩
  have g36 : GoodAt f g 36 :=
    ⟨(consAll (x := 34) (p := (fun v : Nat => ∃ n : Int, Has g f 36 v n)) (Exists.intro (0) p36_34)
    (consAll (x := 20) (p := (fun v : Nat => ∃ n : Int, Has g f 36 v n)) (Exists.intro (0) p36_20)
    (consAll (x := 260) (p := (fun v : Nat => ∃ n : Int, Has g f 36 v n)) (Exists.intro (0) p36_260)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 36 v n)))))),
    (consAll (x := (260,132,20)) (p := (fun e : Nat × Nat × Nat => circuit f 36 e.1 e.2.1 e.2.2 = g)) (makeTurn p36_260 p260_132 p132_20 p20_36 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 36 e.1 e.2.1 e.2.2 = g))))⟩
  have g40 : GoodAt f g 40 :=
    ⟨(consAll (x := 48) (p := (fun v : Nat => ∃ n : Int, Has g f 40 v n)) (Exists.intro (0) p40_48)
    (consAll (x := 24) (p := (fun v : Nat => ∃ n : Int, Has g f 40 v n)) (Exists.intro (1) p40_24)
    (consAll (x := 33) (p := (fun v : Nat => ∃ n : Int, Has g f 40 v n)) (Exists.intro (0) p40_33)
    (consAll (x := 12) (p := (fun v : Nat => ∃ n : Int, Has g f 40 v n)) (Exists.intro (0) p40_12)
    (consAll (x := 96) (p := (fun v : Nat => ∃ n : Int, Has g f 40 v n)) (Exists.intro (0) p40_96)
    (consAll (x := 264) (p := (fun v : Nat => ∃ n : Int, Has g f 40 v n)) (Exists.intro (0) p40_264)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 40 v n))))))))),
    (consAll (x := (33,34,48)) (p := (fun e : Nat × Nat × Nat => circuit f 40 e.1 e.2.1 e.2.2 = g)) (makeTurn p40_33 p33_34 p34_48 p48_40 rfl)
    (consAll (x := (24,10,12)) (p := (fun e : Nat × Nat × Nat => circuit f 40 e.1 e.2.1 e.2.2 = g)) (makeTurn p40_24 p24_10 p10_12 p12_40 rfl)
    (consAll (x := (48,160,96)) (p := (fun e : Nat × Nat × Nat => circuit f 40 e.1 e.2.1 e.2.2 = g)) (makeTurn p40_48 p48_160 p160_96 p96_40 rfl)
    (consAll (x := (264,136,24)) (p := (fun e : Nat × Nat × Nat => circuit f 40 e.1 e.2.1 e.2.2 = g)) (makeTurn p40_264 p264_136 p136_24 p24_40 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 40 e.1 e.2.1 e.2.2 = g)))))))⟩
  have g48 : GoodAt f g 48 :=
    ⟨(consAll (x := 40) (p := (fun v : Nat => ∃ n : Int, Has g f 48 v n)) (Exists.intro (0) p48_40)
    (consAll (x := 34) (p := (fun v : Nat => ∃ n : Int, Has g f 48 v n)) (Exists.intro (0) p48_34)
    (consAll (x := 20) (p := (fun v : Nat => ∃ n : Int, Has g f 48 v n)) (Exists.intro (0) p48_20)
    (consAll (x := 160) (p := (fun v : Nat => ∃ n : Int, Has g f 48 v n)) (Exists.intro (0) p48_160)
    (consAll (x := 272) (p := (fun v : Nat => ∃ n : Int, Has g f 48 v n)) (Exists.intro (0) p48_272)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 48 v n)))))))),
    (consAll (x := (40,33,34)) (p := (fun e : Nat × Nat × Nat => circuit f 48 e.1 e.2.1 e.2.2 = g)) (makeTurn p48_40 p40_33 p33_34 p34_48 rfl)
    (consAll (x := (160,96,40)) (p := (fun e : Nat × Nat × Nat => circuit f 48 e.1 e.2.1 e.2.2 = g)) (makeTurn p48_160 p160_96 p96_40 p40_48 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 48 e.1 e.2.1 e.2.2 = g)))))⟩
  have g65 : GoodAt f g 65 :=
    ⟨(consAll (x := 66) (p := (fun v : Nat => ∃ n : Int, Has g f 65 v n)) (Exists.intro (0) p65_66)
    (consAll (x := 129) (p := (fun v : Nat => ∃ n : Int, Has g f 65 v n)) (Exists.intro (-1) p65_129)
    (consAll (x := 72) (p := (fun v : Nat => ∃ n : Int, Has g f 65 v n)) (Exists.intro (0) p65_72)
    (consAll (x := 9) (p := (fun v : Nat => ∃ n : Int, Has g f 65 v n)) (Exists.intro (0) p65_9)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 65 v n))))))),
    (consAll (x := (66,80,72)) (p := (fun e : Nat × Nat × Nat => circuit f 65 e.1 e.2.1 e.2.2 = g)) (makeTurn p65_66 p66_80 p80_72 p72_65 rfl)
    (consAll (x := (9,17,129)) (p := (fun e : Nat × Nat × Nat => circuit f 65 e.1 e.2.1 e.2.2 = g)) (makeTurn p65_9 p9_17 p17_129 p129_65 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 65 e.1 e.2.1 e.2.2 = g)))))⟩
  have g66 : GoodAt f g 66 :=
    ⟨(consAll (x := 65) (p := (fun v : Nat => ∃ n : Int, Has g f 66 v n)) (Exists.intro (0) p66_65)
    (consAll (x := 68) (p := (fun v : Nat => ∃ n : Int, Has g f 66 v n)) (Exists.intro (0) p66_68)
    (consAll (x := 130) (p := (fun v : Nat => ∃ n : Int, Has g f 66 v n)) (Exists.intro (-1) p66_130)
    (consAll (x := 80) (p := (fun v : Nat => ∃ n : Int, Has g f 66 v n)) (Exists.intro (0) p66_80)
    (consAll (x := 10) (p := (fun v : Nat => ∃ n : Int, Has g f 66 v n)) (Exists.intro (0) p66_10)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 66 v n)))))))),
    (consAll (x := (80,72,65)) (p := (fun e : Nat × Nat × Nat => circuit f 66 e.1 e.2.1 e.2.2 = g)) (makeTurn p66_80 p80_72 p72_65 p65_66 rfl)
    (consAll (x := (68,96,80)) (p := (fun e : Nat × Nat × Nat => circuit f 66 e.1 e.2.1 e.2.2 = g)) (makeTurn p66_68 p68_96 p96_80 p80_66 rfl)
    (consAll (x := (10,18,130)) (p := (fun e : Nat × Nat × Nat => circuit f 66 e.1 e.2.1 e.2.2 = g)) (makeTurn p66_10 p10_18 p18_130 p130_66 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 66 e.1 e.2.1 e.2.2 = g))))))⟩
  have g68 : GoodAt f g 68 :=
    ⟨(consAll (x := 66) (p := (fun v : Nat => ∃ n : Int, Has g f 68 v n)) (Exists.intro (0) p68_66)
    (consAll (x := 132) (p := (fun v : Nat => ∃ n : Int, Has g f 68 v n)) (Exists.intro (-1) p68_132)
    (consAll (x := 96) (p := (fun v : Nat => ∃ n : Int, Has g f 68 v n)) (Exists.intro (0) p68_96)
    (consAll (x := 12) (p := (fun v : Nat => ∃ n : Int, Has g f 68 v n)) (Exists.intro (0) p68_12)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 68 v n))))))),
    (consAll (x := (96,80,66)) (p := (fun e : Nat × Nat × Nat => circuit f 68 e.1 e.2.1 e.2.2 = g)) (makeTurn p68_96 p96_80 p80_66 p66_68 rfl)
    (consAll (x := (12,20,132)) (p := (fun e : Nat × Nat × Nat => circuit f 68 e.1 e.2.1 e.2.2 = g)) (makeTurn p68_12 p12_20 p20_132 p132_68 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 68 e.1 e.2.1 e.2.2 = g)))))⟩
  have g72 : GoodAt f g 72 :=
    ⟨(consAll (x := 80) (p := (fun v : Nat => ∃ n : Int, Has g f 72 v n)) (Exists.intro (-1) p72_80)
    (consAll (x := 136) (p := (fun v : Nat => ∃ n : Int, Has g f 72 v n)) (Exists.intro (-1) p72_136)
    (consAll (x := 65) (p := (fun v : Nat => ∃ n : Int, Has g f 72 v n)) (Exists.intro (0) p72_65)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 72 v n)))))),
    (consAll (x := (65,66,80)) (p := (fun e : Nat × Nat × Nat => circuit f 72 e.1 e.2.1 e.2.2 = g)) (makeTurn p72_65 p65_66 p66_80 p80_72 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 72 e.1 e.2.1 e.2.2 = g))))⟩
  have g80 : GoodAt f g 80 :=
    ⟨(consAll (x := 72) (p := (fun v : Nat => ∃ n : Int, Has g f 80 v n)) (Exists.intro (1) p80_72)
    (consAll (x := 96) (p := (fun v : Nat => ∃ n : Int, Has g f 80 v n)) (Exists.intro (-1) p80_96)
    (consAll (x := 144) (p := (fun v : Nat => ∃ n : Int, Has g f 80 v n)) (Exists.intro (0) p80_144)
    (consAll (x := 66) (p := (fun v : Nat => ∃ n : Int, Has g f 80 v n)) (Exists.intro (0) p80_66)
    (consAll (x := 24) (p := (fun v : Nat => ∃ n : Int, Has g f 80 v n)) (Exists.intro (0) p80_24)
    (consAll (x := 192) (p := (fun v : Nat => ∃ n : Int, Has g f 80 v n)) (Exists.intro (0) p80_192)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 80 v n))))))))),
    (consAll (x := (72,65,66)) (p := (fun e : Nat × Nat × Nat => circuit f 80 e.1 e.2.1 e.2.2 = g)) (makeTurn p80_72 p72_65 p65_66 p66_80 rfl)
    (consAll (x := (66,68,96)) (p := (fun e : Nat × Nat × Nat => circuit f 80 e.1 e.2.1 e.2.2 = g)) (makeTurn p80_66 p66_68 p68_96 p96_80 rfl)
    (consAll (x := (96,320,192)) (p := (fun e : Nat × Nat × Nat => circuit f 80 e.1 e.2.1 e.2.2 = g)) (makeTurn p80_96 p96_320 p320_192 p192_80 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 80 e.1 e.2.1 e.2.2 = g))))))⟩
  have g96 : GoodAt f g 96 :=
    ⟨(consAll (x := 80) (p := (fun v : Nat => ∃ n : Int, Has g f 96 v n)) (Exists.intro (1) p96_80)
    (consAll (x := 160) (p := (fun v : Nat => ∃ n : Int, Has g f 96 v n)) (Exists.intro (-1) p96_160)
    (consAll (x := 68) (p := (fun v : Nat => ∃ n : Int, Has g f 96 v n)) (Exists.intro (0) p96_68)
    (consAll (x := 40) (p := (fun v : Nat => ∃ n : Int, Has g f 96 v n)) (Exists.intro (0) p96_40)
    (consAll (x := 320) (p := (fun v : Nat => ∃ n : Int, Has g f 96 v n)) (Exists.intro (0) p96_320)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 96 v n)))))))),
    (consAll (x := (80,66,68)) (p := (fun e : Nat × Nat × Nat => circuit f 96 e.1 e.2.1 e.2.2 = g)) (makeTurn p96_80 p80_66 p66_68 p68_96 rfl)
    (consAll (x := (40,48,160)) (p := (fun e : Nat × Nat × Nat => circuit f 96 e.1 e.2.1 e.2.2 = g)) (makeTurn p96_40 p40_48 p48_160 p160_96 rfl)
    (consAll (x := (320,192,80)) (p := (fun e : Nat × Nat × Nat => circuit f 96 e.1 e.2.1 e.2.2 = g)) (makeTurn p96_320 p320_192 p192_80 p80_96 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 96 e.1 e.2.1 e.2.2 = g))))))⟩
  have g129 : GoodAt f g 129 :=
    ⟨(consAll (x := 130) (p := (fun v : Nat => ∃ n : Int, Has g f 129 v n)) (Exists.intro (0) p129_130)
    (consAll (x := 65) (p := (fun v : Nat => ∃ n : Int, Has g f 129 v n)) (Exists.intro (1) p129_65)
    (consAll (x := 257) (p := (fun v : Nat => ∃ n : Int, Has g f 129 v n)) (Exists.intro (-2) p129_257)
    (consAll (x := 136) (p := (fun v : Nat => ∃ n : Int, Has g f 129 v n)) (Exists.intro (0) p129_136)
    (consAll (x := 17) (p := (fun v : Nat => ∃ n : Int, Has g f 129 v n)) (Exists.intro (0) p129_17)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 129 v n)))))))),
    (consAll (x := (130,144,136)) (p := (fun e : Nat × Nat × Nat => circuit f 129 e.1 e.2.1 e.2.2 = g)) (makeTurn p129_130 p130_144 p144_136 p136_129 rfl)
    (consAll (x := (65,9,17)) (p := (fun e : Nat × Nat × Nat => circuit f 129 e.1 e.2.1 e.2.2 = g)) (makeTurn p129_65 p65_9 p9_17 p17_129 rfl)
    (consAll (x := (17,33,257)) (p := (fun e : Nat × Nat × Nat => circuit f 129 e.1 e.2.1 e.2.2 = g)) (makeTurn p129_17 p17_33 p33_257 p257_129 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 129 e.1 e.2.1 e.2.2 = g))))))⟩
  have g130 : GoodAt f g 130 :=
    ⟨(consAll (x := 129) (p := (fun v : Nat => ∃ n : Int, Has g f 130 v n)) (Exists.intro (0) p130_129)
    (consAll (x := 132) (p := (fun v : Nat => ∃ n : Int, Has g f 130 v n)) (Exists.intro (0) p130_132)
    (consAll (x := 66) (p := (fun v : Nat => ∃ n : Int, Has g f 130 v n)) (Exists.intro (1) p130_66)
    (consAll (x := 258) (p := (fun v : Nat => ∃ n : Int, Has g f 130 v n)) (Exists.intro (-1) p130_258)
    (consAll (x := 144) (p := (fun v : Nat => ∃ n : Int, Has g f 130 v n)) (Exists.intro (1) p130_144)
    (consAll (x := 18) (p := (fun v : Nat => ∃ n : Int, Has g f 130 v n)) (Exists.intro (0) p130_18)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 130 v n))))))))),
    (consAll (x := (144,136,129)) (p := (fun e : Nat × Nat × Nat => circuit f 130 e.1 e.2.1 e.2.2 = g)) (makeTurn p130_144 p144_136 p136_129 p129_130 rfl)
    (consAll (x := (132,160,144)) (p := (fun e : Nat × Nat × Nat => circuit f 130 e.1 e.2.1 e.2.2 = g)) (makeTurn p130_132 p132_160 p160_144 p144_130 rfl)
    (consAll (x := (66,10,18)) (p := (fun e : Nat × Nat × Nat => circuit f 130 e.1 e.2.1 e.2.2 = g)) (makeTurn p130_66 p66_10 p10_18 p18_130 rfl)
    (consAll (x := (18,34,258)) (p := (fun e : Nat × Nat × Nat => circuit f 130 e.1 e.2.1 e.2.2 = g)) (makeTurn p130_18 p18_34 p34_258 p258_130 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 130 e.1 e.2.1 e.2.2 = g)))))))⟩
  have g132 : GoodAt f g 132 :=
    ⟨(consAll (x := 130) (p := (fun v : Nat => ∃ n : Int, Has g f 132 v n)) (Exists.intro (0) p132_130)
    (consAll (x := 68) (p := (fun v : Nat => ∃ n : Int, Has g f 132 v n)) (Exists.intro (1) p132_68)
    (consAll (x := 260) (p := (fun v : Nat => ∃ n : Int, Has g f 132 v n)) (Exists.intro (-1) p132_260)
    (consAll (x := 160) (p := (fun v : Nat => ∃ n : Int, Has g f 132 v n)) (Exists.intro (0) p132_160)
    (consAll (x := 20) (p := (fun v : Nat => ∃ n : Int, Has g f 132 v n)) (Exists.intro (0) p132_20)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 132 v n)))))))),
    (consAll (x := (160,144,130)) (p := (fun e : Nat × Nat × Nat => circuit f 132 e.1 e.2.1 e.2.2 = g)) (makeTurn p132_160 p160_144 p144_130 p130_132 rfl)
    (consAll (x := (68,12,20)) (p := (fun e : Nat × Nat × Nat => circuit f 132 e.1 e.2.1 e.2.2 = g)) (makeTurn p132_68 p68_12 p12_20 p20_132 rfl)
    (consAll (x := (20,36,260)) (p := (fun e : Nat × Nat × Nat => circuit f 132 e.1 e.2.1 e.2.2 = g)) (makeTurn p132_20 p20_36 p36_260 p260_132 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 132 e.1 e.2.1 e.2.2 = g))))))⟩
  have g136 : GoodAt f g 136 :=
    ⟨(consAll (x := 144) (p := (fun v : Nat => ∃ n : Int, Has g f 136 v n)) (Exists.intro (0) p136_144)
    (consAll (x := 72) (p := (fun v : Nat => ∃ n : Int, Has g f 136 v n)) (Exists.intro (1) p136_72)
    (consAll (x := 264) (p := (fun v : Nat => ∃ n : Int, Has g f 136 v n)) (Exists.intro (-2) p136_264)
    (consAll (x := 129) (p := (fun v : Nat => ∃ n : Int, Has g f 136 v n)) (Exists.intro (0) p136_129)
    (consAll (x := 192) (p := (fun v : Nat => ∃ n : Int, Has g f 136 v n)) (Exists.intro (0) p136_192)
    (consAll (x := 24) (p := (fun v : Nat => ∃ n : Int, Has g f 136 v n)) (Exists.intro (0) p136_24)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 136 v n))))))))),
    (consAll (x := (129,130,144)) (p := (fun e : Nat × Nat × Nat => circuit f 136 e.1 e.2.1 e.2.2 = g)) (makeTurn p136_129 p129_130 p130_144 p144_136 rfl)
    (consAll (x := (24,40,264)) (p := (fun e : Nat × Nat × Nat => circuit f 136 e.1 e.2.1 e.2.2 = g)) (makeTurn p136_24 p24_40 p40_264 p264_136 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 136 e.1 e.2.1 e.2.2 = g)))))⟩
  have g144 : GoodAt f g 144 :=
    ⟨(consAll (x := 136) (p := (fun v : Nat => ∃ n : Int, Has g f 144 v n)) (Exists.intro (0) p144_136)
    (consAll (x := 160) (p := (fun v : Nat => ∃ n : Int, Has g f 144 v n)) (Exists.intro (-2) p144_160)
    (consAll (x := 80) (p := (fun v : Nat => ∃ n : Int, Has g f 144 v n)) (Exists.intro (0) p144_80)
    (consAll (x := 272) (p := (fun v : Nat => ∃ n : Int, Has g f 144 v n)) (Exists.intro (-2) p144_272)
    (consAll (x := 130) (p := (fun v : Nat => ∃ n : Int, Has g f 144 v n)) (Exists.intro (-1) p144_130)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 144 v n)))))))),
    (consAll (x := (136,129,130)) (p := (fun e : Nat × Nat × Nat => circuit f 144 e.1 e.2.1 e.2.2 = g)) (makeTurn p144_136 p136_129 p129_130 p130_144 rfl)
    (consAll (x := (130,132,160)) (p := (fun e : Nat × Nat × Nat => circuit f 144 e.1 e.2.1 e.2.2 = g)) (makeTurn p144_130 p130_132 p132_160 p160_144 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 144 e.1 e.2.1 e.2.2 = g)))))⟩
  have g160 : GoodAt f g 160 :=
    ⟨(consAll (x := 144) (p := (fun v : Nat => ∃ n : Int, Has g f 160 v n)) (Exists.intro (2) p160_144)
    (consAll (x := 96) (p := (fun v : Nat => ∃ n : Int, Has g f 160 v n)) (Exists.intro (1) p160_96)
    (consAll (x := 288) (p := (fun v : Nat => ∃ n : Int, Has g f 160 v n)) (Exists.intro (0) p160_288)
    (consAll (x := 132) (p := (fun v : Nat => ∃ n : Int, Has g f 160 v n)) (Exists.intro (0) p160_132)
    (consAll (x := 48) (p := (fun v : Nat => ∃ n : Int, Has g f 160 v n)) (Exists.intro (0) p160_48)
    (consAll (x := 384) (p := (fun v : Nat => ∃ n : Int, Has g f 160 v n)) (Exists.intro (0) p160_384)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 160 v n))))))))),
    (consAll (x := (144,130,132)) (p := (fun e : Nat × Nat × Nat => circuit f 160 e.1 e.2.1 e.2.2 = g)) (makeTurn p160_144 p144_130 p130_132 p132_160 rfl)
    (consAll (x := (96,40,48)) (p := (fun e : Nat × Nat × Nat => circuit f 160 e.1 e.2.1 e.2.2 = g)) (makeTurn p160_96 p96_40 p40_48 p48_160 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 160 e.1 e.2.1 e.2.2 = g)))))⟩
  have g192 : GoodAt f g 192 :=
    ⟨(consAll (x := 320) (p := (fun v : Nat => ∃ n : Int, Has g f 192 v n)) (Exists.intro (-2) p192_320)
    (consAll (x := 136) (p := (fun v : Nat => ∃ n : Int, Has g f 192 v n)) (Exists.intro (0) p192_136)
    (consAll (x := 80) (p := (fun v : Nat => ∃ n : Int, Has g f 192 v n)) (Exists.intro (0) p192_80)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 192 v n)))))),
    (consAll (x := (80,96,320)) (p := (fun e : Nat × Nat × Nat => circuit f 192 e.1 e.2.1 e.2.2 = g)) (makeTurn p192_80 p80_96 p96_320 p320_192 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 192 e.1 e.2.1 e.2.2 = g))))⟩
  have g257 : GoodAt f g 257 :=
    ⟨(consAll (x := 258) (p := (fun v : Nat => ∃ n : Int, Has g f 257 v n)) (Exists.intro (1) p257_258)
    (consAll (x := 129) (p := (fun v : Nat => ∃ n : Int, Has g f 257 v n)) (Exists.intro (2) p257_129)
    (consAll (x := 264) (p := (fun v : Nat => ∃ n : Int, Has g f 257 v n)) (Exists.intro (0) p257_264)
    (consAll (x := 33) (p := (fun v : Nat => ∃ n : Int, Has g f 257 v n)) (Exists.intro (0) p257_33)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 257 v n))))))),
    (consAll (x := (258,272,264)) (p := (fun e : Nat × Nat × Nat => circuit f 257 e.1 e.2.1 e.2.2 = g)) (makeTurn p257_258 p258_272 p272_264 p264_257 rfl)
    (consAll (x := (129,17,33)) (p := (fun e : Nat × Nat × Nat => circuit f 257 e.1 e.2.1 e.2.2 = g)) (makeTurn p257_129 p129_17 p17_33 p33_257 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 257 e.1 e.2.1 e.2.2 = g)))))⟩
  have g258 : GoodAt f g 258 :=
    ⟨(consAll (x := 257) (p := (fun v : Nat => ∃ n : Int, Has g f 258 v n)) (Exists.intro (-1) p258_257)
    (consAll (x := 260) (p := (fun v : Nat => ∃ n : Int, Has g f 258 v n)) (Exists.intro (0) p258_260)
    (consAll (x := 130) (p := (fun v : Nat => ∃ n : Int, Has g f 258 v n)) (Exists.intro (1) p258_130)
    (consAll (x := 272) (p := (fun v : Nat => ∃ n : Int, Has g f 258 v n)) (Exists.intro (0) p258_272)
    (consAll (x := 34) (p := (fun v : Nat => ∃ n : Int, Has g f 258 v n)) (Exists.intro (0) p258_34)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 258 v n)))))))),
    (consAll (x := (272,264,257)) (p := (fun e : Nat × Nat × Nat => circuit f 258 e.1 e.2.1 e.2.2 = g)) (makeTurn p258_272 p272_264 p264_257 p257_258 rfl)
    (consAll (x := (260,288,272)) (p := (fun e : Nat × Nat × Nat => circuit f 258 e.1 e.2.1 e.2.2 = g)) (makeTurn p258_260 p260_288 p288_272 p272_258 rfl)
    (consAll (x := (130,18,34)) (p := (fun e : Nat × Nat × Nat => circuit f 258 e.1 e.2.1 e.2.2 = g)) (makeTurn p258_130 p130_18 p18_34 p34_258 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 258 e.1 e.2.1 e.2.2 = g))))))⟩
  have g260 : GoodAt f g 260 :=
    ⟨(consAll (x := 258) (p := (fun v : Nat => ∃ n : Int, Has g f 260 v n)) (Exists.intro (0) p260_258)
    (consAll (x := 132) (p := (fun v : Nat => ∃ n : Int, Has g f 260 v n)) (Exists.intro (1) p260_132)
    (consAll (x := 288) (p := (fun v : Nat => ∃ n : Int, Has g f 260 v n)) (Exists.intro (1) p260_288)
    (consAll (x := 36) (p := (fun v : Nat => ∃ n : Int, Has g f 260 v n)) (Exists.intro (0) p260_36)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 260 v n))))))),
    (consAll (x := (288,272,258)) (p := (fun e : Nat × Nat × Nat => circuit f 260 e.1 e.2.1 e.2.2 = g)) (makeTurn p260_288 p288_272 p272_258 p258_260 rfl)
    (consAll (x := (132,20,36)) (p := (fun e : Nat × Nat × Nat => circuit f 260 e.1 e.2.1 e.2.2 = g)) (makeTurn p260_132 p132_20 p20_36 p36_260 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 260 e.1 e.2.1 e.2.2 = g)))))⟩
  have g264 : GoodAt f g 264 :=
    ⟨(consAll (x := 272) (p := (fun v : Nat => ∃ n : Int, Has g f 264 v n)) (Exists.intro (0) p264_272)
    (consAll (x := 136) (p := (fun v : Nat => ∃ n : Int, Has g f 264 v n)) (Exists.intro (2) p264_136)
    (consAll (x := 257) (p := (fun v : Nat => ∃ n : Int, Has g f 264 v n)) (Exists.intro (0) p264_257)
    (consAll (x := 320) (p := (fun v : Nat => ∃ n : Int, Has g f 264 v n)) (Exists.intro (0) p264_320)
    (consAll (x := 40) (p := (fun v : Nat => ∃ n : Int, Has g f 264 v n)) (Exists.intro (0) p264_40)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 264 v n)))))))),
    (consAll (x := (257,258,272)) (p := (fun e : Nat × Nat × Nat => circuit f 264 e.1 e.2.1 e.2.2 = g)) (makeTurn p264_257 p257_258 p258_272 p272_264 rfl)
    (consAll (x := (272,384,320)) (p := (fun e : Nat × Nat × Nat => circuit f 264 e.1 e.2.1 e.2.2 = g)) (makeTurn p264_272 p272_384 p384_320 p320_264 rfl)
    (consAll (x := (136,24,40)) (p := (fun e : Nat × Nat × Nat => circuit f 264 e.1 e.2.1 e.2.2 = g)) (makeTurn p264_136 p136_24 p24_40 p40_264 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 264 e.1 e.2.1 e.2.2 = g))))))⟩
  have g272 : GoodAt f g 272 :=
    ⟨(consAll (x := 264) (p := (fun v : Nat => ∃ n : Int, Has g f 272 v n)) (Exists.intro (0) p272_264)
    (consAll (x := 288) (p := (fun v : Nat => ∃ n : Int, Has g f 272 v n)) (Exists.intro (0) p272_288)
    (consAll (x := 144) (p := (fun v : Nat => ∃ n : Int, Has g f 272 v n)) (Exists.intro (2) p272_144)
    (consAll (x := 258) (p := (fun v : Nat => ∃ n : Int, Has g f 272 v n)) (Exists.intro (0) p272_258)
    (consAll (x := 384) (p := (fun v : Nat => ∃ n : Int, Has g f 272 v n)) (Exists.intro (0) p272_384)
    (consAll (x := 48) (p := (fun v : Nat => ∃ n : Int, Has g f 272 v n)) (Exists.intro (0) p272_48)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 272 v n))))))))),
    (consAll (x := (264,257,258)) (p := (fun e : Nat × Nat × Nat => circuit f 272 e.1 e.2.1 e.2.2 = g)) (makeTurn p272_264 p264_257 p257_258 p258_272 rfl)
    (consAll (x := (258,260,288)) (p := (fun e : Nat × Nat × Nat => circuit f 272 e.1 e.2.1 e.2.2 = g)) (makeTurn p272_258 p258_260 p260_288 p288_272 rfl)
    (consAll (x := (384,320,264)) (p := (fun e : Nat × Nat × Nat => circuit f 272 e.1 e.2.1 e.2.2 = g)) (makeTurn p272_384 p384_320 p320_264 p264_272 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 272 e.1 e.2.1 e.2.2 = g))))))⟩
  have g288 : GoodAt f g 288 :=
    ⟨(consAll (x := 272) (p := (fun v : Nat => ∃ n : Int, Has g f 288 v n)) (Exists.intro (0) p288_272)
    (consAll (x := 160) (p := (fun v : Nat => ∃ n : Int, Has g f 288 v n)) (Exists.intro (0) p288_160)
    (consAll (x := 260) (p := (fun v : Nat => ∃ n : Int, Has g f 288 v n)) (Exists.intro (-1) p288_260)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 288 v n)))))),
    (consAll (x := (272,258,260)) (p := (fun e : Nat × Nat × Nat => circuit f 288 e.1 e.2.1 e.2.2 = g)) (makeTurn p288_272 p272_258 p258_260 p260_288 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 288 e.1 e.2.1 e.2.2 = g))))⟩
  have g320 : GoodAt f g 320 :=
    ⟨(consAll (x := 384) (p := (fun v : Nat => ∃ n : Int, Has g f 320 v n)) (Exists.intro (-1) p320_384)
    (consAll (x := 192) (p := (fun v : Nat => ∃ n : Int, Has g f 320 v n)) (Exists.intro (2) p320_192)
    (consAll (x := 264) (p := (fun v : Nat => ∃ n : Int, Has g f 320 v n)) (Exists.intro (0) p320_264)
    (consAll (x := 96) (p := (fun v : Nat => ∃ n : Int, Has g f 320 v n)) (Exists.intro (0) p320_96)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 320 v n))))))),
    (consAll (x := (264,272,384)) (p := (fun e : Nat × Nat × Nat => circuit f 320 e.1 e.2.1 e.2.2 = g)) (makeTurn p320_264 p264_272 p272_384 p384_320 rfl)
    (consAll (x := (192,80,96)) (p := (fun e : Nat × Nat × Nat => circuit f 320 e.1 e.2.1 e.2.2 = g)) (makeTurn p320_192 p192_80 p80_96 p96_320 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 320 e.1 e.2.1 e.2.2 = g)))))⟩
  have g384 : GoodAt f g 384 :=
    ⟨(consAll (x := 320) (p := (fun v : Nat => ∃ n : Int, Has g f 384 v n)) (Exists.intro (1) p384_320)
    (consAll (x := 272) (p := (fun v : Nat => ∃ n : Int, Has g f 384 v n)) (Exists.intro (0) p384_272)
    (consAll (x := 160) (p := (fun v : Nat => ∃ n : Int, Has g f 384 v n)) (Exists.intro (0) p384_160)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 384 v n)))))),
    (consAll (x := (320,264,272)) (p := (fun e : Nat × Nat × Nat => circuit f 384 e.1 e.2.1 e.2.2 = g)) (makeTurn p384_320 p320_264 p264_272 p272_384 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 384 e.1 e.2.1 e.2.2 = g))))⟩
  exact ⟨g, (consAll (x := 3) (p := (GoodAt f g)) g3
    (consAll (x := 5) (p := (GoodAt f g)) g5
    (consAll (x := 6) (p := (GoodAt f g)) g6
    (consAll (x := 9) (p := (GoodAt f g)) g9
    (consAll (x := 10) (p := (GoodAt f g)) g10
    (consAll (x := 12) (p := (GoodAt f g)) g12
    (consAll (x := 17) (p := (GoodAt f g)) g17
    (consAll (x := 18) (p := (GoodAt f g)) g18
    (consAll (x := 20) (p := (GoodAt f g)) g20
    (consAll (x := 24) (p := (GoodAt f g)) g24
    (consAll (x := 33) (p := (GoodAt f g)) g33
    (consAll (x := 34) (p := (GoodAt f g)) g34
    (consAll (x := 36) (p := (GoodAt f g)) g36
    (consAll (x := 40) (p := (GoodAt f g)) g40
    (consAll (x := 48) (p := (GoodAt f g)) g48
    (consAll (x := 65) (p := (GoodAt f g)) g65
    (consAll (x := 66) (p := (GoodAt f g)) g66
    (consAll (x := 68) (p := (GoodAt f g)) g68
    (consAll (x := 72) (p := (GoodAt f g)) g72
    (consAll (x := 80) (p := (GoodAt f g)) g80
    (consAll (x := 96) (p := (GoodAt f g)) g96
    (consAll (x := 129) (p := (GoodAt f g)) g129
    (consAll (x := 130) (p := (GoodAt f g)) g130
    (consAll (x := 132) (p := (GoodAt f g)) g132
    (consAll (x := 136) (p := (GoodAt f g)) g136
    (consAll (x := 144) (p := (GoodAt f g)) g144
    (consAll (x := 160) (p := (GoodAt f g)) g160
    (consAll (x := 192) (p := (GoodAt f g)) g192
    (consAll (x := 257) (p := (GoodAt f g)) g257
    (consAll (x := 258) (p := (GoodAt f g)) g258
    (consAll (x := 260) (p := (GoodAt f g)) g260
    (consAll (x := 264) (p := (GoodAt f g)) g264
    (consAll (x := 272) (p := (GoodAt f g)) g272
    (consAll (x := 288) (p := (GoodAt f g)) g288
    (consAll (x := 320) (p := (GoodAt f g)) g320
    (consAll (x := 384) (p := (GoodAt f g)) g384
    (nilAll (p := (GoodAt f g)))))))))))))))))))))))))))))))))))))))⟩
#print axioms patch2
end Window
