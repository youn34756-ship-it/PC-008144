import DiskScope
set_option maxRecDepth 12000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 5000
namespace Window
variable {A : Type} [AddGroup A] {f : Label A} {T : Nat} {g : A}
def midTree1 : Nat := 36625621028508416592280864966175579358858601056959474306598288918513177004727128546747437349250315685210476512566755911907607108442736543989567082808657998744411302999645378551776565914721520478716313373592814707772837584361562543902509709430306021829300922387694980669072423467385123426177790227445491994442610453164058591674588311013619029770491029525735924594534593924619703756974041552161336952068530591317597945970397133504890926552291217348955253397709452596599614303753662001606425976607625254125307741651662843240455050795105872521711563334078896333372310735740325454678256312970517742656840738843650308110473383912861461083064924611923270658202590977279841088444023231646444976793013249470632101870477100542274803822610474195116715521134248388684345795480746424661333646306592482404289571958658909010700429846182345264900600425515295207105861089060545310463088878222112028882643701538563849613949139983829197998129378872071620364322843498959547831654850616221158284709266963503236793161412096813836106015629816915031148921492921647104
theorem midOK1 : shallow midTree1 := by decide
def Alt1 (f : Label A) := circuit f 20 132 68 12 = circuit f 20 36 260 132
theorem borrow1 (h : Normal f T) (p : Alt1 f) {i j k l m n r : Int}
    (hi : Has g f 260 36 i) (hj : Has g f 36 20 j) (hk : Has g f 20 132 k) (hl : Has g f 132 68 l) (hm : Has g f 68 12 m) (hn : Has g f 12 20 n) (hr : Has g f 20 132 r)
    : Has g f 132 260 (-(i+(j+(k+(l+(m+(n+r))))))) := by
  unfold Has at *
  unfold Alt1 circuit at p
  rw [h.reverse 36 20, h.reverse 260 36, h.reverse 132 260, h.reverse 20 132] at p
  rw [neg_zsmul, add_zsmul, add_zsmul, add_zsmul, add_zsmul, add_zsmul, add_zsmul,
    ← hi, ← hj, ← hk, ← hl, ← hm, ← hn, ← hr]
  rw [← add_assoc (f 68 12), ← add_assoc (f 132 68), ← add_assoc (f 20 132), p]
  simp only [add_assoc, neg_neg, add_neg_cancel_left, neg_add_cancel, add_zero]
theorem restore1 (f : Label A) (h : Normal f midTree1) (q : Alt1 f) : Borrow f := by
  let g := f 130 66
  have p384_160 : Has g f 384 160 (0) := freeStep h g 384 160 rfl
  have p160_384 : Has g f 160 384 (0) := back h p384_160
  have p260_36 : Has g f 260 36 (0) := freeStep h g 260 36 rfl
  have p36_260 : Has g f 36 260 (0) := back h p260_36
  have p272_48 : Has g f 272 48 (0) := freeStep h g 272 48 rfl
  have p48_272 : Has g f 48 272 (0) := back h p272_48
  have p160_48 : Has g f 160 48 (0) := freeStep h g 160 48 rfl
  have p48_160 : Has g f 48 160 (0) := back h p160_48
  have p258_34 : Has g f 258 34 (0) := freeStep h g 258 34 rfl
  have p144_80 : Has g f 144 80 (0) := freeStep h g 144 80 rfl
  have p80_144 : Has g f 80 144 (0) := back h p144_80
  have p132_20 : Has g f 132 20 (0) := freeStep h g 132 20 rfl
  have p20_132 : Has g f 20 132 (0) := back h p132_20
  have p36_20 : Has g f 36 20 (0) := freeStep h g 36 20 rfl
  have p20_36 : Has g f 20 36 (0) := back h p36_20
  have p96_40 : Has g f 96 40 (0) := freeStep h g 96 40 rfl
  have p40_96 : Has g f 40 96 (0) := back h p96_40
  have p48_40 : Has g f 48 40 (0) := freeStep h g 48 40 rfl
  have p40_48 : Has g f 40 48 (0) := back h p48_40
  have p130_18 : Has g f 130 18 (0) := freeStep h g 130 18 rfl
  have p18_130 : Has g f 18 130 (0) := back h p130_18
  have p34_18 : Has g f 34 18 (0) := freeStep h g 34 18 rfl
  have p18_34 : Has g f 18 34 (0) := back h p34_18
  have p80_24 : Has g f 80 24 (0) := freeStep h g 80 24 rfl
  have p24_80 : Has g f 24 80 (0) := back h p80_24
  have p68_12 : Has g f 68 12 (0) := freeStep h g 68 12 rfl
  have p12_68 : Has g f 12 68 (0) := back h p68_12
  have p20_12 : Has g f 20 12 (0) := freeStep h g 20 12 rfl
  have p12_20 : Has g f 12 20 (0) := back h p20_12
  have p40_12 : Has g f 40 12 (0) := freeStep h g 40 12 rfl
  have p12_40 : Has g f 12 40 (0) := back h p40_12
  have p66_10 : Has g f 66 10 (0) := freeStep h g 66 10 rfl
  have p18_10 : Has g f 18 10 (0) := freeStep h g 18 10 rfl
  have p10_18 : Has g f 10 18 (0) := back h p18_10
  have p24_10 : Has g f 24 10 (0) := freeStep h g 24 10 rfl
  have p10_24 : Has g f 10 24 (0) := back h p24_10
  have p12_10 : Has g f 12 10 (0) := freeStep h g 12 10 rfl
  have p10_12 : Has g f 10 12 (0) := back h p12_10
  have p130_66 : Has g f 130 66 (1) := first f 130 66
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
  have p36_34 : Has g f 36 34 (0) := deduce h p34_18 p18_20 p20_36 rfl
  have p34_36 : Has g f 34 36 (0) := back h p36_34
  have p132_130 : Has g f 132 130 (0) := deduce h p130_18 p18_20 p20_132 rfl
  have p130_132 : Has g f 130 132 (0) := back h p132_130
  have p34_48 : Has g f 34 48 (0) := deduce h p48_20 p20_18 p18_34 rfl
  have p160_132 : Has g f 160 132 (0) := deduce h p132_20 p20_48 p48_160 rfl
  have p260_258 : Has g f 260 258 (0) := deduce h p258_34 p34_36 p36_260 rfl
  have p272_258 : Has g f 272 258 (0) := deduce h p258_34 p34_48 p48_272 rfl
  have p384_272 : Has g f 384 272 (0) := deduce h p272_48 p48_160 p160_384 rfl
  have p272_384 : Has g f 272 384 (0) := back h p384_272
  have p68_132 : Has g f 68 132 (-1) := deduce h p132_130 p130_66 p66_68 rfl
  have p132_68 : Has g f 132 68 (1) := back h p68_132
  have p144_130 : Has g f 144 130 (-1) := deduce h p130_66 p66_80 p80_144 rfl
  have p130_144 : Has g f 130 144 (1) := back h p144_130
  have p96_160 : Has g f 96 160 (-1) := deduce h p160_132 p132_68 p68_96 rfl
  have p132_260 : Has g f 132 260 (-1) := borrow1 h q p260_36 p36_20 p20_132 p132_68 p68_12 p12_20 p20_132
  have p258_130 : Has g f 258 130 (1) := deduce h p130_132 p132_260 p260_258 rfl
  have p144_272 : Has g f 144 272 (-2) := deduce h p272_258 p258_130 p130_144 rfl
  have p160_144 : Has g f 160 144 (2) := deduce h p144_272 p272_384 p384_160 rfl
  have p80_96 : Has g f 80 96 (-1) := deduce h p96_160 p160_144 p144_80 rfl
  have p40_24 : Has g f 40 24 (1) := deduce h p24_80 p80_96 p96_40 rfl
  have u : circuit f 10 12 40 24 = g := makeTurn p10_12 p12_40 p40_24 p24_10 rfl
  have v : circuit f 10 18 130 66 = g := makeTurn p10_18 p18_130 p130_66 p66_10 rfl
  exact u.trans v.symm
#print axioms restore1
theorem fromMid1 (h : Raw f) (q : Alt1 f) : ∃ g, Certified f 2 g := by
  let a := frame f midTree1 20
  have k : Alt1 (change f a) := by
    unfold Alt1 at *
    rw [transform,transform,q]
  have l := restore1 _ (normalize midOK1 h) k
  unfold Borrow at l
  rw [transform,transform] at l
  exact twoAlt h (.inl (add_right_cancel (add_left_cancel l)))
def midTree3 : Nat := 36625621028508416592280864966175579358858601056959474306598288918513177004727128546747437349250315685210476512566755911907607108442736543989567082808657998744411302999645378551776565914721520478716313373592814707772837584361562543902509709430306021829300922387694980669072423467385123426177790227445491994442610453164058591674588311013619029770491029525735924594534593924619703756974041552161336952068530591317597945970397133504890926552291217348955253397709452596599614303753662001606425976607625254125307741651662843240455050795105872521711563334078896333372310735740325454678256312970517742656840738843650308110473383912861461083064924611923270658270800401710793694267328486655858247778882232134319178482616435241879889602485808244169727926471208166467640084691522437322944986076525268255200712232339696269928951575544814490188337463654677308233165940411694178980041407483780832425667510092341474377377929062183662814618392798904784783985302758102856436576792844467874511268628448261093101615771870824873699003339850997719547552997488721920
theorem midOK3 : shallow midTree3 := by decide
def Alt3 (f : Label A) := circuit f 17 3 5 33 = circuit f 17 33 257 129
theorem borrow3 (h : Normal f T) (p : Alt3 f) {i j k l m n r : Int}
    (hi : Has g f 257 33 i) (hj : Has g f 33 17 j) (hk : Has g f 17 3 k) (hl : Has g f 3 5 l) (hm : Has g f 5 33 m) (hn : Has g f 33 17 n) (hr : Has g f 17 129 r)
    : Has g f 129 257 (-(i+(j+(k+(l+(m+(n+r))))))) := by
  unfold Has at *
  unfold Alt3 circuit at p
  rw [h.reverse 33 17, h.reverse 257 33, h.reverse 129 257, h.reverse 17 129] at p
  rw [neg_zsmul, add_zsmul, add_zsmul, add_zsmul, add_zsmul, add_zsmul, add_zsmul,
    ← hi, ← hj, ← hk, ← hl, ← hm, ← hn, ← hr]
  rw [← add_assoc (f 5 33), ← add_assoc (f 3 5), ← add_assoc (f 17 3), p]
  simp only [add_assoc, neg_neg, add_neg_cancel_left, neg_add_cancel, add_zero]
theorem restore3 (f : Label A) (h : Normal f midTree3) (q : Alt3 f) : Borrow f := by
  let g := f 5 6
  have p272_48 : Has g f 272 48 (0) := freeStep h g 272 48 rfl
  have p48_272 : Has g f 48 272 (0) := back h p272_48
  have p264_40 : Has g f 264 40 (0) := freeStep h g 264 40 rfl
  have p40_264 : Has g f 40 264 (0) := back h p264_40
  have p192_80 : Has g f 192 80 (0) := freeStep h g 192 80 rfl
  have p80_192 : Has g f 80 192 (0) := back h p192_80
  have p72_80 : Has g f 72 80 (0) := freeStep h g 72 80 rfl
  have p80_72 : Has g f 80 72 (0) := back h p72_80
  have p144_130 : Has g f 144 130 (0) := freeStep h g 144 130 rfl
  have p130_144 : Has g f 130 144 (0) := back h p144_130
  have p258_34 : Has g f 258 34 (0) := freeStep h g 258 34 rfl
  have p34_258 : Has g f 34 258 (0) := back h p258_34
  have p66_10 : Has g f 66 10 (0) := freeStep h g 66 10 rfl
  have p12_20 : Has g f 12 20 (0) := freeStep h g 12 20 rfl
  have p20_12 : Has g f 20 12 (0) := back h p12_20
  have p6_20 : Has g f 6 20 (0) := freeStep h g 6 20 rfl
  have p48_20 : Has g f 48 20 (0) := freeStep h g 48 20 rfl
  have p20_48 : Has g f 20 48 (0) := back h p48_20
  have p257_33 : Has g f 257 33 (0) := freeStep h g 257 33 rfl
  have p5_3 : Has g f 5 3 (0) := freeStep h g 5 3 rfl
  have p3_5 : Has g f 3 5 (0) := back h p5_3
  have p136_24 : Has g f 136 24 (0) := freeStep h g 136 24 rfl
  have p24_136 : Has g f 24 136 (0) := back h p136_24
  have p40_24 : Has g f 40 24 (0) := freeStep h g 40 24 rfl
  have p24_40 : Has g f 24 40 (0) := back h p40_24
  have p80_24 : Has g f 80 24 (0) := freeStep h g 80 24 rfl
  have p24_80 : Has g f 24 80 (0) := back h p80_24
  have p130_18 : Has g f 130 18 (0) := freeStep h g 130 18 rfl
  have p18_130 : Has g f 18 130 (0) := back h p130_18
  have p34_18 : Has g f 34 18 (0) := freeStep h g 34 18 rfl
  have p18_34 : Has g f 18 34 (0) := back h p34_18
  have p10_18 : Has g f 10 18 (0) := freeStep h g 10 18 rfl
  have p18_10 : Has g f 18 10 (0) := back h p10_18
  have p20_18 : Has g f 20 18 (0) := freeStep h g 20 18 rfl
  have p129_17 : Has g f 129 17 (0) := freeStep h g 129 17 rfl
  have p17_129 : Has g f 17 129 (0) := back h p129_17
  have p33_17 : Has g f 33 17 (0) := freeStep h g 33 17 rfl
  have p9_17 : Has g f 9 17 (0) := freeStep h g 9 17 rfl
  have p17_9 : Has g f 17 9 (0) := back h p9_17
  have p3_17 : Has g f 3 17 (0) := freeStep h g 3 17 rfl
  have p17_3 : Has g f 17 3 (0) := back h p3_17
  have p24_17 : Has g f 24 17 (0) := freeStep h g 24 17 rfl
  have p17_24 : Has g f 17 24 (0) := back h p24_17
  have p18_17 : Has g f 18 17 (0) := freeStep h g 18 17 rfl
  have p17_18 : Has g f 17 18 (0) := back h p18_17
  have p5_6 : Has g f 5 6 (1) := first f 5 6
  have p9_10 : Has g f 9 10 (0) := deduce h p10_18 p18_17 p17_9 rfl
  have p10_9 : Has g f 10 9 (0) := back h p9_10
  have p24_10 : Has g f 24 10 (0) := deduce h p10_9 p9_17 p17_24 rfl
  have p10_24 : Has g f 10 24 (0) := back h p24_10
  have p10_12 : Has g f 10 12 (0) := deduce h p12_20 p20_18 p18_10 rfl
  have p80_66 : Has g f 80 66 (0) := deduce h p66_10 p10_24 p24_80 rfl
  have p66_80 : Has g f 66 80 (0) := back h p80_66
  have p34_33 : Has g f 34 33 (0) := deduce h p33_17 p17_18 p18_34 rfl
  have p33_34 : Has g f 33 34 (0) := back h p34_33
  have p130_129 : Has g f 130 129 (0) := deduce h p129_17 p17_18 p18_130 rfl
  have p129_130 : Has g f 129 130 (0) := back h p130_129
  have p40_33 : Has g f 40 33 (0) := deduce h p33_17 p17_24 p24_40 rfl
  have p33_40 : Has g f 33 40 (0) := back h p40_33
  have p136_129 : Has g f 136 129 (0) := deduce h p129_17 p17_24 p24_136 rfl
  have p129_136 : Has g f 129 136 (0) := back h p136_129
  have p34_48 : Has g f 34 48 (0) := deduce h p48_20 p20_18 p18_34 rfl
  have p48_34 : Has g f 48 34 (0) := back h p34_48
  have p192_136 : Has g f 192 136 (0) := deduce h p136_24 p24_80 p80_192 rfl
  have p136_192 : Has g f 136 192 (0) := back h p192_136
  have p258_257 : Has g f 258 257 (0) := deduce h p257_33 p33_34 p34_258 rfl
  have p264_257 : Has g f 264 257 (0) := deduce h p257_33 p33_40 p40_264 rfl
  have p272_258 : Has g f 272 258 (0) := deduce h p258_34 p34_48 p48_272 rfl
  have p72_136 : Has g f 72 136 (0) := deduce h p136_192 p192_80 p80_72 rfl
  have p136_72 : Has g f 136 72 (0) := back h p72_136
  have p3_10 : Has g f 3 10 (0) := deduce h p10_24 p24_17 p17_3 rfl
  have p34_6 : Has g f 34 6 (0) := deduce h p6_20 p20_48 p48_34 rfl
  have p6_34 : Has g f 6 34 (0) := back h p34_6
  have p12_5 : Has g f 12 5 (0) := deduce h p5_3 p3_10 p10_12 rfl
  have p5_12 : Has g f 5 12 (0) := back h p12_5
  have p33_5 : Has g f 33 5 (-1) := deduce h p5_6 p6_34 p34_33 rfl
  have p5_33 : Has g f 5 33 (1) := back h p33_5
  have p12_40 : Has g f 12 40 (1) := deduce h p40_33 p33_5 p5_12 rfl
  have p40_48 : Has g f 40 48 (-1) := deduce h p48_20 p20_12 p12_40 rfl
  have p272_264 : Has g f 272 264 (1) := deduce h p264_40 p40_48 p48_272 rfl
  have p129_257 : Has g f 129 257 (-1) := borrow3 h q p257_33 p33_17 p17_3 p3_5 p5_33 p33_17 p17_129
  have p257_129 : Has g f 257 129 (1) := back h p129_257
  have p130_258 : Has g f 130 258 (-1) := deduce h p258_257 p257_129 p129_130 rfl
  have p258_130 : Has g f 258 130 (1) := back h p130_258
  have p136_264 : Has g f 136 264 (-1) := deduce h p264_257 p257_129 p129_136 rfl
  have p264_136 : Has g f 264 136 (1) := back h p136_264
  have p144_272 : Has g f 144 272 (-1) := deduce h p272_258 p258_130 p130_144 rfl
  have p136_144 : Has g f 136 144 (-1) := deduce h p144_272 p272_264 p264_136 rfl
  have p144_136 : Has g f 144 136 (1) := back h p136_144
  have p80_144 : Has g f 80 144 (-1) := deduce h p144_136 p136_72 p72_80 rfl
  have p130_66 : Has g f 130 66 (1) := deduce h p66_80 p80_144 p144_130 rfl
  have u : circuit f 10 12 40 24 = g := makeTurn p10_12 p12_40 p40_24 p24_10 rfl
  have v : circuit f 10 18 130 66 = g := makeTurn p10_18 p18_130 p130_66 p66_10 rfl
  exact u.trans v.symm
#print axioms restore3
theorem fromMid3 (h : Raw f) (q : Alt3 f) : ∃ g, Certified f 2 g := by
  let a := frame f midTree3 20
  have k : Alt3 (change f a) := by
    unfold Alt3 at *
    rw [transform,transform,q]
  have l := restore3 _ (normalize midOK3 h) k
  unfold Borrow at l
  rw [transform,transform] at l
  exact twoAlt h (.inl (add_right_cancel (add_left_cancel l)))
def midTree5 : Nat := 36625621028508416592280864966175579358858601056959474306598288918513177004727128546747437349250315685210476512566755911907607108442736543989567082808657998744411302999645378551776565914721520478716313373592814707772837584361562543902509709430306021829300922387694980669072423467385123426177790227445491994442610453164058591674588311013619029770491029525735924594534593924619703756974041552161336952068530591317597945970397133504890926552291217348955253397709452596599614303753662001606425976607625254125307741651662843240455050795105872521711563334078896333372310735740325454678256312970517742656840738843650308110473383912861461083064924611923270658202590977279841088444023231646444976793013249470632101870477100542274803822610474195116715521134248388684345795480746424661333646306592482404289571958658909010700429846182345264900600425515295207105861089060545310463088878222112028882643701538563849613949139983829197998129378872071620364322843498959547831654850616221158284709266963503236793161412096813836106015629816915031148921492921647104
theorem midOK5 : shallow midTree5 := by decide
def Alt5 (f : Label A) := circuit f 12 5 6 20 = circuit f 12 20 132 68
theorem borrow5 (h : Normal f T) (p : Alt5 f) {i j k l m n r : Int}
    (hi : Has g f 132 20 i) (hj : Has g f 20 12 j) (hk : Has g f 12 5 k) (hl : Has g f 5 6 l) (hm : Has g f 6 20 m) (hn : Has g f 20 12 n) (hr : Has g f 12 68 r)
    : Has g f 68 132 (-(i+(j+(k+(l+(m+(n+r))))))) := by
  unfold Has at *
  unfold Alt5 circuit at p
  rw [h.reverse 20 12, h.reverse 132 20, h.reverse 68 132, h.reverse 12 68] at p
  rw [neg_zsmul, add_zsmul, add_zsmul, add_zsmul, add_zsmul, add_zsmul, add_zsmul,
    ← hi, ← hj, ← hk, ← hl, ← hm, ← hn, ← hr]
  rw [← add_assoc (f 6 20), ← add_assoc (f 5 6), ← add_assoc (f 12 5), p]
  simp only [add_assoc, neg_neg, add_neg_cancel_left, neg_add_cancel, add_zero]
theorem restore5 (f : Label A) (h : Normal f midTree5) (q : Alt5 f) : Borrow f := by
  let g := f 6 34
  have p132_20 : Has g f 132 20 (0) := freeStep h g 132 20 rfl
  have p20_132 : Has g f 20 132 (0) := back h p132_20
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
  have p34_6 : Has g f 34 6 (-1) := back h p6_34
  have p12_5 : Has g f 12 5 (0) := deduce h p5_3 p3_10 p10_12 rfl
  have p5_12 : Has g f 5 12 (0) := back h p12_5
  have p24_17 : Has g f 24 17 (0) := deduce h p17_3 p3_10 p10_24 rfl
  have p17_24 : Has g f 17 24 (0) := back h p24_17
  have p34_33 : Has g f 34 33 (-1) := deduce h p33_5 p5_6 p6_34 rfl
  have p40_33 : Has g f 40 33 (0) := deduce h p33_5 p5_12 p12_40 rfl
  have p9_17 : Has g f 9 17 (0) := deduce h p17_24 p24_10 p10_9 rfl
  have p17_9 : Has g f 17 9 (0) := back h p9_17
  have p20_18 : Has g f 20 18 (0) := deduce h p18_10 p10_12 p12_20 rfl
  have p18_20 : Has g f 18 20 (0) := back h p20_18
  have p68_66 : Has g f 68 66 (0) := deduce h p66_10 p10_12 p12_68 rfl
  have p66_68 : Has g f 66 68 (0) := back h p68_66
  have p48_20 : Has g f 48 20 (0) := deduce h p20_12 p12_40 p40_48 rfl
  have p20_48 : Has g f 20 48 (0) := back h p48_20
  have p132_130 : Has g f 132 130 (0) := deduce h p130_18 p18_20 p20_132 rfl
  have p34_48 : Has g f 34 48 (0) := deduce h p48_20 p20_18 p18_34 rfl
  have p48_34 : Has g f 48 34 (0) := back h p34_48
  have p6_20 : Has g f 6 20 (1) := deduce h p20_48 p48_34 p34_6 rfl
  have p18_17 : Has g f 18 17 (0) := deduce h p17_9 p9_10 p10_18 rfl
  have p17_18 : Has g f 17 18 (0) := back h p18_17
  have p33_17 : Has g f 33 17 (1) := deduce h p17_18 p18_34 p34_33 rfl
  have p24_40 : Has g f 24 40 (-1) := deduce h p40_33 p33_17 p17_24 rfl
  have p40_24 : Has g f 40 24 (1) := back h p24_40
  have p68_132 : Has g f 68 132 (-1) := borrow5 h q p132_20 p20_12 p12_5 p5_6 p6_20 p20_12 p12_68
  have p130_66 : Has g f 130 66 (1) := deduce h p66_68 p68_132 p132_130 rfl
  have u : circuit f 10 12 40 24 = g := makeTurn p10_12 p12_40 p40_24 p24_10 rfl
  have v : circuit f 10 18 130 66 = g := makeTurn p10_18 p18_130 p130_66 p66_10 rfl
  exact u.trans v.symm
#print axioms restore5
theorem fromMid5 (h : Raw f) (q : Alt5 f) : ∃ g, Certified f 2 g := by
  let a := frame f midTree5 20
  have k : Alt5 (change f a) := by
    unfold Alt5 at *
    rw [transform,transform,q]
  have l := restore5 _ (normalize midOK5 h) k
  unfold Borrow at l
  rw [transform,transform] at l
  exact twoAlt h (.inl (add_right_cancel (add_left_cancel l)))
def midTree7 : Nat := 36625621028508416592280864966175579358858601056959474306598288918513177004727128546747437349250315685210476512566755911907607108442736543989567082808657998744411302999645378551776565914721520478716313373592814707772837584361562543902509709430306021829300922387694980669072423467385123426177790227445491994442610453164058591674588311013619029770491029525735924594534593924619703756974041552161336952068530591317597945970397133504890926552291217348955253397709452596599614303753662001606425976607625254125307741651662843240455050795105872521711563334078896333372310735740325454678256312970517742656840738843650308110473383912861461083064924611923270658202590977279841088444023231646444976793013249470632101870477100542274803822610474195116715521134248388684345795480746424661333646306592482404289571958658909010700429846182345264900600425515295207105861089060545310463088878222112028882643701538563849613949139983829197998129378872071620364322843498959547831654850616221158284709266963503236793161412096813836106015629816915031148921492921647104
theorem midOK7 : shallow midTree7 := by decide
def Alt7 (f : Label A) := circuit f 66 80 72 65 = circuit f 66 68 96 80
theorem borrow7 (h : Normal f T) (p : Alt7 f) {i j k l m n r : Int}
    (hi : Has g f 96 68 i) (hj : Has g f 68 66 j) (hk : Has g f 66 80 k) (hl : Has g f 80 72 l) (hm : Has g f 72 65 m) (hn : Has g f 65 66 n) (hr : Has g f 66 80 r)
    : Has g f 80 96 (-(i+(j+(k+(l+(m+(n+r))))))) := by
  unfold Has at *
  unfold Alt7 circuit at p
  rw [h.reverse 68 66, h.reverse 96 68, h.reverse 80 96, h.reverse 66 80] at p
  rw [neg_zsmul, add_zsmul, add_zsmul, add_zsmul, add_zsmul, add_zsmul, add_zsmul,
    ← hi, ← hj, ← hk, ← hl, ← hm, ← hn, ← hr]
  rw [← add_assoc (f 72 65), ← add_assoc (f 80 72), ← add_assoc (f 66 80), p]
  simp only [add_assoc, neg_neg, add_neg_cancel_left, neg_add_cancel, add_zero]
theorem restore7 (f : Label A) (h : Normal f midTree7) (q : Alt7 f) : Borrow f := by
  let g := f 130 66
  have p192_80 : Has g f 192 80 (0) := freeStep h g 192 80 rfl
  have p80_192 : Has g f 80 192 (0) := back h p192_80
  have p96_40 : Has g f 96 40 (0) := freeStep h g 96 40 rfl
  have p40_96 : Has g f 40 96 (0) := back h p96_40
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
  have p68_66 : Has g f 68 66 (0) := deduce h p66_10 p10_12 p12_68 rfl
  have p80_66 : Has g f 80 66 (0) := deduce h p66_10 p10_24 p24_80 rfl
  have p66_80 : Has g f 66 80 (0) := back h p80_66
  have p96_68 : Has g f 96 68 (0) := deduce h p68_12 p12_40 p40_96 rfl
  have p136_129 : Has g f 136 129 (0) := deduce h p129_17 p17_24 p24_136 rfl
  have p192_136 : Has g f 192 136 (0) := deduce h p136_24 p24_80 p80_192 rfl
  have p136_192 : Has g f 136 192 (0) := back h p192_136
  have p18_17 : Has g f 18 17 (0) := deduce h p17_9 p9_10 p10_18 rfl
  have p17_18 : Has g f 17 18 (0) := back h p18_17
  have p130_129 : Has g f 130 129 (0) := deduce h p129_17 p17_18 p18_130 rfl
  have p129_65 : Has g f 129 65 (1) := deduce h p65_66 p66_130 p130_129 rfl
  have p72_136 : Has g f 72 136 (-1) := deduce h p136_129 p129_65 p65_72 rfl
  have p80_72 : Has g f 80 72 (1) := deduce h p72_136 p136_192 p192_80 rfl
  have p80_96 : Has g f 80 96 (-1) := borrow7 h q p96_68 p68_66 p66_80 p80_72 p72_65 p65_66 p66_80
  have p40_24 : Has g f 40 24 (1) := deduce h p24_80 p80_96 p96_40 rfl
  have u : circuit f 10 12 40 24 = g := makeTurn p10_12 p12_40 p40_24 p24_10 rfl
  have v : circuit f 10 18 130 66 = g := makeTurn p10_18 p18_130 p130_66 p66_10 rfl
  exact u.trans v.symm
#print axioms restore7
theorem fromMid7 (h : Raw f) (q : Alt7 f) : ∃ g, Certified f 2 g := by
  let a := frame f midTree7 20
  have k : Alt7 (change f a) := by
    unfold Alt7 at *
    rw [transform,transform,q]
  have l := restore7 _ (normalize midOK7 h) k
  unfold Borrow at l
  rw [transform,transform] at l
  exact twoAlt h (.inl (add_right_cancel (add_left_cancel l)))
theorem usingSlot (h : Raw f) (t : Raw F) (s : SheetAt f F b c)
    (i : sideSlot c) : ∃ g, Certified f 2 g := by
  obtain ⟨g,j⟩ := three t
  have e (u v w z x y r : ℕ) (a : liftable c u v w z) (d : liftable c u x y r) :
      circuit f u v w z = circuit f u x y r :=
    add_right_cancel ((liftAt s j _ _ _ _ a).trans (liftAt s j _ _ _ _ d).symm)
  have z : cornerSlot c ∨ c=1 ∨ c=3 ∨ c=5 ∨ c=7 := by
    unfold cornerSlot
    unfold sideSlot at i
    omega
  rcases z with v|rfl|rfl|rfl|rfl
  · exact usingCorner h t s v
  · apply fromMid1 h; exact e _ _ _ _ _ _ _ (by decide) (by decide)
  · apply fromMid3 h; exact e _ _ _ _ _ _ _ (by decide) (by decide)
  · apply fromMid5 h; exact e _ _ _ _ _ _ _ (by decide) (by decide)
  · apply fromMid7 h; exact e _ _ _ _ _ _ _ (by decide) (by decide)
#print axioms usingSlot
end Window
