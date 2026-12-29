import Token
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
namespace Window
def tree3 : Nat := 12682081374455873070618056345740897388716782427881835213448528913347252831610345240913683528424873367639898872452687335921575434494491251283782968050895378362241290375398339422881751625958439485352207357035422294903350207651569624989232091028897422640576686174045803594470520777481579006281401836602497709635031336682936070432114977394537015871823438511446816138674416821560256052648515533511766400973774028461642727816673081336825608295817512766720102902965670313402778028590231061692636251807205453027804534500261014681790819477970135917977785759659467732198735305701500462936674142545346280556558819882237096687684014999541350253183908359911955684203503885170010129034780300107523498439893916843604305582596395112145091522884098100782207927342617195537187963154837033917065434472515506645341523945937364489238432092450614680747771251223668140581373185527108187152328015259738900199318829123510477789944629458168776739035110003449440995336026367060705637047419811449970763158365884870075456489212391848657745747591752359770340988719100586857409505809512233045216837539613698280982435559498244777575356007824555844829732676723986238485073001618681476222096669608859957115941062663548375882368327965373992970945036288
theorem patch3 {A : Type*} [AddGroup A] (f : Label A) (h : Normal f tree3)  :
    ∃ g : A, ∀ u ∈ states 3, GoodAt f g u := by
  let g := f 26 25
  have p14_7 : Has g f 14 7 (0) := freeStep h g 14 7 rfl
  have p7_14 : Has g f 7 14 (0) := back h p14_7
  have p21_7 : Has g f 21 7 (0) := freeStep h g 21 7 rfl
  have p7_21 : Has g f 7 21 (0) := back h p21_7
  have p35_7 : Has g f 35 7 (0) := freeStep h g 35 7 rfl
  have p7_35 : Has g f 7 35 (0) := back h p35_7
  have p13_14 : Has g f 13 14 (0) := freeStep h g 13 14 rfl
  have p14_13 : Has g f 14 13 (0) := back h p13_14
  have p28_14 : Has g f 28 14 (0) := freeStep h g 28 14 rfl
  have p14_28 : Has g f 14 28 (0) := back h p28_14
  have p42_14 : Has g f 42 14 (0) := freeStep h g 42 14 rfl
  have p14_42 : Has g f 14 42 (0) := back h p42_14
  have p22_14 : Has g f 22 14 (0) := freeStep h g 22 14 rfl
  have p14_22 : Has g f 14 22 (0) := back h p22_14
  have p70_14 : Has g f 70 14 (0) := freeStep h g 70 14 rfl
  have p14_70 : Has g f 14 70 (0) := back h p70_14
  have p19_21 : Has g f 19 21 (0) := freeStep h g 19 21 rfl
  have p21_19 : Has g f 21 19 (0) := back h p19_21
  have p49_21 : Has g f 49 21 (0) := freeStep h g 49 21 rfl
  have p21_49 : Has g f 21 49 (0) := back h p49_21
  have p37_21 : Has g f 37 21 (0) := freeStep h g 37 21 rfl
  have p21_37 : Has g f 21 37 (0) := back h p37_21
  have p133_21 : Has g f 133 21 (0) := freeStep h g 133 21 rfl
  have p21_133 : Has g f 21 133 (0) := back h p133_21
  have p259_35 : Has g f 259 35 (0) := freeStep h g 259 35 rfl
  have p35_259 : Has g f 35 259 (0) := back h p259_35
  have p11_13 : Has g f 11 13 (0) := freeStep h g 11 13 rfl
  have p13_11 : Has g f 13 11 (0) := back h p11_13
  have p41_13 : Has g f 41 13 (0) := freeStep h g 41 13 rfl
  have p13_41 : Has g f 13 41 (0) := back h p41_13
  have p69_13 : Has g f 69 13 (0) := freeStep h g 69 13 rfl
  have p13_69 : Has g f 13 69 (0) := back h p69_13
  have p26_28 : Has g f 26 28 (0) := freeStep h g 26 28 rfl
  have p28_26 : Has g f 28 26 (0) := back h p26_28
  have p56_28 : Has g f 56 28 (0) := freeStep h g 56 28 rfl
  have p28_56 : Has g f 28 56 (0) := back h p56_28
  have p84_28 : Has g f 84 28 (0) := freeStep h g 84 28 rfl
  have p28_84 : Has g f 28 84 (0) := back h p84_28
  have p44_28 : Has g f 44 28 (0) := freeStep h g 44 28 rfl
  have p28_44 : Has g f 28 44 (0) := back h p44_28
  have p140_28 : Has g f 140 28 (0) := freeStep h g 140 28 rfl
  have p28_140 : Has g f 28 140 (0) := back h p140_28
  have p50_42 : Has g f 50 42 (0) := freeStep h g 50 42 rfl
  have p42_50 : Has g f 42 50 (0) := back h p50_42
  have p98_42 : Has g f 98 42 (0) := freeStep h g 98 42 rfl
  have p42_98 : Has g f 42 98 (0) := back h p98_42
  have p266_42 : Has g f 266 42 (0) := freeStep h g 266 42 rfl
  have p42_266 : Has g f 42 266 (0) := back h p266_42
  have p38_22 : Has g f 38 22 (0) := freeStep h g 38 22 rfl
  have p22_38 : Has g f 22 38 (0) := back h p38_22
  have p134_22 : Has g f 134 22 (0) := freeStep h g 134 22 rfl
  have p22_134 : Has g f 22 134 (0) := back h p134_22
  have p131_19 : Has g f 131 19 (0) := freeStep h g 131 19 rfl
  have p19_131 : Has g f 19 131 (0) := back h p131_19
  have p161_49 : Has g f 161 49 (0) := freeStep h g 161 49 rfl
  have p49_161 : Has g f 49 161 (0) := back h p161_49
  have p273_49 : Has g f 273 49 (0) := freeStep h g 273 49 rfl
  have p49_273 : Has g f 49 273 (0) := back h p273_49
  have p261_37 : Has g f 261 37 (0) := freeStep h g 261 37 rfl
  have p37_261 : Has g f 37 261 (0) := back h p261_37
  have p25_11 : Has g f 25 11 (0) := freeStep h g 25 11 rfl
  have p11_25 : Has g f 11 25 (0) := back h p25_11
  have p67_11 : Has g f 67 11 (0) := freeStep h g 67 11 rfl
  have p11_67 : Has g f 11 67 (0) := back h p67_11
  have p97_41 : Has g f 97 41 (0) := freeStep h g 97 41 rfl
  have p41_97 : Has g f 41 97 (0) := back h p97_41
  have p265_41 : Has g f 265 41 (0) := freeStep h g 265 41 rfl
  have p41_265 : Has g f 41 265 (0) := back h p265_41
  have p76_69 : Has g f 76 69 (0) := freeStep h g 76 69 rfl
  have p69_76 : Has g f 69 76 (0) := back h p76_69
  have p82_26 : Has g f 82 26 (0) := freeStep h g 82 26 rfl
  have p26_82 : Has g f 26 82 (0) := back h p82_26
  have p138_26 : Has g f 138 26 (0) := freeStep h g 138 26 rfl
  have p26_138 : Has g f 26 138 (0) := back h p138_26
  have p112_56 : Has g f 112 56 (0) := freeStep h g 112 56 rfl
  have p56_112 : Has g f 56 112 (0) := back h p112_56
  have p168_56 : Has g f 168 56 (0) := freeStep h g 168 56 rfl
  have p56_168 : Has g f 56 168 (0) := back h p168_56
  have p280_56 : Has g f 280 56 (0) := freeStep h g 280 56 rfl
  have p56_280 : Has g f 56 280 (0) := back h p280_56
  have p100_84 : Has g f 100 84 (0) := freeStep h g 100 84 rfl
  have p84_100 : Has g f 84 100 (0) := back h p100_84
  have p196_84 : Has g f 196 84 (0) := freeStep h g 196 84 rfl
  have p84_196 : Has g f 84 196 (0) := back h p196_84
  have p148_84 : Has g f 148 84 (0) := freeStep h g 148 84 rfl
  have p84_148 : Has g f 84 148 (0) := back h p148_84
  have p52_44 : Has g f 52 44 (0) := freeStep h g 52 44 rfl
  have p44_52 : Has g f 44 52 (0) := back h p52_44
  have p268_44 : Has g f 268 44 (0) := freeStep h g 268 44 rfl
  have p44_268 : Has g f 44 268 (0) := back h p268_44
  have p162_50 : Has g f 162 50 (0) := freeStep h g 162 50 rfl
  have p50_162 : Has g f 50 162 (0) := back h p162_50
  have p274_50 : Has g f 274 50 (0) := freeStep h g 274 50 rfl
  have p50_274 : Has g f 50 274 (0) := back h p274_50
  have p322_98 : Has g f 322 98 (0) := freeStep h g 322 98 rfl
  have p98_322 : Has g f 98 322 (0) := back h p322_98
  have p262_38 : Has g f 262 38 (0) := freeStep h g 262 38 rfl
  have p38_262 : Has g f 38 262 (0) := back h p262_38
  have p145_131 : Has g f 145 131 (0) := freeStep h g 145 131 rfl
  have p131_145 : Has g f 131 145 (0) := back h p145_131
  have p385_161 : Has g f 385 161 (0) := freeStep h g 385 161 rfl
  have p161_385 : Has g f 161 385 (0) := back h p385_161
  have p289_161 : Has g f 289 161 (0) := freeStep h g 289 161 rfl
  have p161_289 : Has g f 161 289 (0) := back h p289_161
  have p81_25 : Has g f 81 25 (0) := freeStep h g 81 25 rfl
  have p25_81 : Has g f 25 81 (0) := back h p81_25
  have p137_25 : Has g f 137 25 (0) := freeStep h g 137 25 rfl
  have p25_137 : Has g f 25 137 (0) := back h p137_25
  have p74_67 : Has g f 74 67 (0) := freeStep h g 74 67 rfl
  have p67_74 : Has g f 67 74 (0) := back h p74_67
  have p104_97 : Has g f 104 97 (0) := freeStep h g 104 97 rfl
  have p97_104 : Has g f 97 104 (0) := back h p104_97
  have p321_97 : Has g f 321 97 (0) := freeStep h g 321 97 rfl
  have p97_321 : Has g f 97 321 (0) := back h p321_97
  have p194_82 : Has g f 194 82 (0) := freeStep h g 194 82 rfl
  have p82_194 : Has g f 82 194 (0) := back h p194_82
  have p146_82 : Has g f 146 82 (0) := freeStep h g 146 82 rfl
  have p82_146 : Has g f 82 146 (0) := back h p146_82
  have p152_138 : Has g f 152 138 (0) := freeStep h g 152 138 rfl
  have p138_152 : Has g f 138 152 (0) := back h p152_138
  have p224_112 : Has g f 224 112 (0) := freeStep h g 224 112 rfl
  have p112_224 : Has g f 112 224 (0) := back h p224_112
  have p336_112 : Has g f 336 112 (0) := freeStep h g 336 112 rfl
  have p112_336 : Has g f 112 336 (0) := back h p336_112
  have p176_112 : Has g f 176 112 (0) := freeStep h g 176 112 rfl
  have p112_176 : Has g f 112 176 (0) := back h p176_112
  have p392_168 : Has g f 392 168 (0) := freeStep h g 392 168 rfl
  have p168_392 : Has g f 168 392 (0) := back h p392_168
  have p296_168 : Has g f 296 168 (0) := freeStep h g 296 168 rfl
  have p168_296 : Has g f 168 296 (0) := back h p296_168
  have p324_100 : Has g f 324 100 (0) := freeStep h g 324 100 rfl
  have p100_324 : Has g f 100 324 (0) := back h p324_100
  have p164_100 : Has g f 164 100 (0) := freeStep h g 164 100 rfl
  have p100_164 : Has g f 100 164 (0) := back h p164_100
  have p276_148 : Has g f 276 148 (0) := freeStep h g 276 148 rfl
  have p148_276 : Has g f 148 276 (0) := back h p276_148
  have p386_162 : Has g f 386 162 (0) := freeStep h g 386 162 rfl
  have p162_386 : Has g f 162 386 (0) := back h p386_162
  have p290_162 : Has g f 290 162 (0) := freeStep h g 290 162 rfl
  have p162_290 : Has g f 162 290 (0) := back h p290_162
  have p88_81 : Has g f 88 81 (0) := freeStep h g 88 81 rfl
  have p81_88 : Has g f 81 88 (0) := back h p88_81
  have p73_81 : Has g f 73 81 (0) := freeStep h g 73 81 rfl
  have p81_73 : Has g f 81 73 (0) := back h p73_81
  have p193_81 : Has g f 193 81 (0) := freeStep h g 193 81 rfl
  have p81_193 : Has g f 81 193 (0) := back h p193_81
  have p328_104 : Has g f 328 104 (0) := freeStep h g 328 104 rfl
  have p104_328 : Has g f 104 328 (0) := back h p328_104
  have p208_194 : Has g f 208 194 (0) := freeStep h g 208 194 rfl
  have p194_208 : Has g f 194 208 (0) := back h p208_194
  have p448_224 : Has g f 448 224 (0) := freeStep h g 448 224 rfl
  have p224_448 : Has g f 224 448 (0) := back h p448_224
  have p352_224 : Has g f 352 224 (0) := freeStep h g 352 224 rfl
  have p224_352 : Has g f 224 352 (0) := back h p352_224
  have p400_336 : Has g f 400 336 (0) := freeStep h g 400 336 rfl
  have p336_400 : Has g f 336 400 (0) := back h p400_336
  have p304_176 : Has g f 304 176 (0) := freeStep h g 304 176 rfl
  have p176_304 : Has g f 176 304 (0) := back h p304_176
  have p388_324 : Has g f 388 324 (0) := freeStep h g 388 324 rfl
  have p324_388 : Has g f 324 388 (0) := back h p388_324
  have p292_164 : Has g f 292 164 (0) := freeStep h g 292 164 rfl
  have p164_292 : Has g f 164 292 (0) := back h p292_164
  have p200_88 : Has g f 200 88 (0) := freeStep h g 200 88 rfl
  have p88_200 : Has g f 88 200 (0) := back h p200_88
  have p416_352 : Has g f 416 352 (0) := freeStep h g 416 352 rfl
  have p352_416 : Has g f 352 416 (0) := back h p416_352
  have p26_25 : Has g f 26 25 (1) := first f 26 25
  have p25_26 : Has g f 25 26 (-1) := back h p26_25
  have p28_21 : Has g f 28 21 (0) := deduce h p21_7 p7_14 p14_28 rfl
  have p21_28 : Has g f 21 28 (0) := back h p28_21
  have p42_35 : Has g f 42 35 (0) := deduce h p35_7 p7_14 p14_42 rfl
  have p35_42 : Has g f 35 42 (0) := back h p42_35
  have p49_35 : Has g f 49 35 (0) := deduce h p35_7 p7_21 p21_49 rfl
  have p35_49 : Has g f 35 49 (0) := back h p49_35
  have p69_67 : Has g f 69 67 (0) := deduce h p67_11 p11_13 p13_69 rfl
  have p67_69 : Has g f 67 69 (0) := back h p69_67
  have p81_67 : Has g f 81 67 (0) := deduce h p67_11 p11_25 p25_81 rfl
  have p67_81 : Has g f 67 81 (0) := back h p81_67
  have p42_41 : Has g f 42 41 (0) := deduce h p41_13 p13_14 p14_42 rfl
  have p41_42 : Has g f 41 42 (0) := back h p42_41
  have p70_69 : Has g f 70 69 (0) := deduce h p69_13 p13_14 p14_70 rfl
  have p69_70 : Has g f 69 70 (0) := back h p70_69
  have p97_69 : Has g f 97 69 (0) := deduce h p69_13 p13_41 p41_97 rfl
  have p69_97 : Has g f 69 97 (0) := back h p97_69
  have p13_21 : Has g f 13 21 (0) := deduce h p21_28 p28_14 p14_13 rfl
  have p21_13 : Has g f 21 13 (0) := back h p13_21
  have p56_42 : Has g f 56 42 (0) := deduce h p42_14 p14_28 p28_56 rfl
  have p42_56 : Has g f 42 56 (0) := back h p56_42
  have p84_70 : Has g f 84 70 (0) := deduce h p70_14 p14_28 p28_84 rfl
  have p70_84 : Has g f 70 84 (0) := back h p84_70
  have p50_22 : Has g f 50 22 (0) := deduce h p22_14 p14_42 p42_50 rfl
  have p22_50 : Has g f 22 50 (0) := back h p50_22
  have p98_70 : Has g f 98 70 (0) := deduce h p70_14 p14_42 p42_98 rfl
  have p70_98 : Has g f 70 98 (0) := back h p98_70
  have p19_26 : Has g f 19 26 (0) := deduce h p26_28 p28_21 p21_19 rfl
  have p26_19 : Has g f 26 19 (0) := back h p19_26
  have p138_131 : Has g f 138 131 (0) := deduce h p131_19 p19_26 p26_138 rfl
  have p131_138 : Has g f 131 138 (0) := back h p138_131
  have p133_131 : Has g f 133 131 (0) := deduce h p131_19 p19_21 p21_133 rfl
  have p131_133 : Has g f 131 133 (0) := back h p133_131
  have p56_49 : Has g f 56 49 (0) := deduce h p49_21 p21_28 p28_56 rfl
  have p49_56 : Has g f 49 56 (0) := back h p56_49
  have p44_37 : Has g f 44 37 (0) := deduce h p37_21 p21_28 p28_44 rfl
  have p37_44 : Has g f 37 44 (0) := back h p44_37
  have p140_133 : Has g f 140 133 (0) := deduce h p133_21 p21_28 p28_140 rfl
  have p133_140 : Has g f 133 140 (0) := back h p140_133
  have p19_35 : Has g f 19 35 (0) := deduce h p35_49 p49_21 p21_19 rfl
  have p35_19 : Has g f 35 19 (0) := back h p19_35
  have p161_133 : Has g f 161 133 (0) := deduce h p133_21 p21_49 p49_161 rfl
  have p133_161 : Has g f 133 161 (0) := back h p161_133
  have p162_134 : Has g f 162 134 (0) := deduce h p134_22 p22_50 p50_162 rfl
  have p134_162 : Has g f 134 162 (0) := back h p162_134
  have p82_81 : Has g f 82 81 (1) := deduce h p81_25 p25_26 p26_82 rfl
  have p81_82 : Has g f 81 82 (-1) := back h p82_81
  have p138_137 : Has g f 138 137 (1) := deduce h p137_25 p25_26 p26_138 rfl
  have p137_138 : Has g f 137 138 (-1) := back h p138_137
  have p193_137 : Has g f 193 137 (0) := deduce h p137_25 p25_81 p81_193 rfl
  have p137_193 : Has g f 137 193 (0) := back h p193_137
  have p84_82 : Has g f 84 82 (0) := deduce h p82_26 p26_28 p28_84 rfl
  have p82_84 : Has g f 82 84 (0) := back h p84_82
  have p140_138 : Has g f 140 138 (0) := deduce h p138_26 p26_28 p28_140 rfl
  have p138_140 : Has g f 138 140 (0) := back h p140_138
  have p194_138 : Has g f 194 138 (0) := deduce h p138_26 p26_82 p82_194 rfl
  have p138_194 : Has g f 138 194 (0) := back h p194_138
  have p26_42 : Has g f 26 42 (0) := deduce h p42_56 p56_28 p28_26 rfl
  have p42_26 : Has g f 42 26 (0) := back h p26_42
  have p112_84 : Has g f 112 84 (0) := deduce h p84_28 p28_56 p56_112 rfl
  have p84_112 : Has g f 84 112 (0) := back h p112_84
  have p168_140 : Has g f 168 140 (0) := deduce h p140_28 p28_56 p56_168 rfl
  have p140_168 : Has g f 140 168 (0) := back h p168_140
  have p100_44 : Has g f 100 44 (0) := deduce h p44_28 p28_84 p84_100 rfl
  have p44_100 : Has g f 44 100 (0) := back h p100_44
  have p196_140 : Has g f 196 140 (0) := deduce h p140_28 p28_84 p84_196 rfl
  have p140_196 : Has g f 140 196 (0) := back h p196_140
  have p266_259 : Has g f 266 259 (0) := deduce h p259_35 p35_42 p42_266 rfl
  have p259_266 : Has g f 259 266 (0) := back h p266_259
  have p273_259 : Has g f 273 259 (0) := deduce h p259_35 p35_49 p49_273 rfl
  have p259_273 : Has g f 259 273 (0) := back h p273_259
  have p268_261 : Has g f 268 261 (0) := deduce h p261_37 p37_44 p44_268 rfl
  have p261_268 : Has g f 261 268 (0) := back h p268_261
  have p98_97 : Has g f 98 97 (0) := deduce h p97_41 p41_42 p42_98 rfl
  have p97_98 : Has g f 97 98 (0) := back h p98_97
  have p266_265 : Has g f 266 265 (0) := deduce h p265_41 p41_42 p42_266 rfl
  have p265_266 : Has g f 265 266 (0) := back h p266_265
  have p321_265 : Has g f 321 265 (0) := deduce h p265_41 p41_97 p97_321 rfl
  have p265_321 : Has g f 265 321 (0) := back h p321_265
  have p41_49 : Has g f 41 49 (0) := deduce h p49_56 p56_42 p42_41 rfl
  have p49_41 : Has g f 49 41 (0) := back h p41_49
  have p112_98 : Has g f 112 98 (0) := deduce h p98_42 p42_56 p56_112 rfl
  have p98_112 : Has g f 98 112 (0) := back h p112_98
  have p280_266 : Has g f 280 266 (0) := deduce h p266_42 p42_56 p56_280 rfl
  have p266_280 : Has g f 266 280 (0) := back h p280_266
  have p274_266 : Has g f 274 266 (0) := deduce h p266_42 p42_50 p50_274 rfl
  have p266_274 : Has g f 266 274 (0) := back h p274_266
  have p322_266 : Has g f 322 266 (0) := deduce h p266_42 p42_98 p98_322 rfl
  have p266_322 : Has g f 266 322 (0) := back h p322_266
  have p324_268 : Has g f 324 268 (0) := deduce h p268_44 p44_100 p100_324 rfl
  have p268_324 : Has g f 268 324 (0) := back h p324_268
  have p168_161 : Has g f 168 161 (0) := deduce h p161_49 p49_56 p56_168 rfl
  have p161_168 : Has g f 161 168 (0) := back h p168_161
  have p280_273 : Has g f 280 273 (0) := deduce h p273_49 p49_56 p56_280 rfl
  have p273_280 : Has g f 273 280 (0) := back h p280_273
  have p385_273 : Has g f 385 273 (0) := deduce h p273_49 p49_161 p161_385 rfl
  have p273_385 : Has g f 273 385 (0) := back h p385_273
  have p386_274 : Has g f 386 274 (0) := deduce h p274_50 p50_162 p162_386 rfl
  have p274_386 : Has g f 274 386 (0) := back h p386_274
  have p224_168 : Has g f 224 168 (0) := deduce h p168_56 p56_112 p112_224 rfl
  have p168_224 : Has g f 168 224 (0) := back h p224_168
  have p336_280 : Has g f 336 280 (0) := deduce h p280_56 p56_112 p112_336 rfl
  have p280_336 : Has g f 280 336 (0) := back h p336_280
  have p392_280 : Has g f 392 280 (0) := deduce h p280_56 p56_168 p168_392 rfl
  have p280_392 : Has g f 280 392 (0) := back h p392_280
  have p74_76 : Has g f 74 76 (0) := deduce h p76_69 p69_67 p67_74 rfl
  have p76_74 : Has g f 76 74 (0) := back h p74_76
  have p74_88 : Has g f 74 88 (0) := deduce h p88_81 p81_67 p67_74 rfl
  have p88_74 : Has g f 88 74 (0) := back h p74_88
  have p76_104 : Has g f 76 104 (0) := deduce h p104_97 p97_69 p69_76 rfl
  have p104_76 : Has g f 104 76 (0) := back h p76_104
  have p74_73 : Has g f 74 73 (0) := deduce h p73_81 p81_88 p88_74 rfl
  have p73_74 : Has g f 73 74 (0) := back h p74_73
  have p194_193 : Has g f 194 193 (1) := deduce h p193_81 p81_82 p82_194 rfl
  have p193_194 : Has g f 193 194 (-1) := back h p194_193
  have p200_193 : Has g f 200 193 (0) := deduce h p193_81 p81_88 p88_200 rfl
  have p193_200 : Has g f 193 200 (0) := back h p200_193
  have p73_137 : Has g f 73 137 (0) := deduce h p137_193 p193_81 p81_73 rfl
  have p137_73 : Has g f 137 73 (0) := back h p73_137
  have p196_194 : Has g f 196 194 (0) := deduce h p194_82 p82_84 p84_196 rfl
  have p194_196 : Has g f 194 196 (0) := back h p196_194
  have p148_146 : Has g f 148 146 (0) := deduce h p146_82 p82_84 p84_148 rfl
  have p146_148 : Has g f 146 148 (0) := back h p148_146
  have p82_98 : Has g f 82 98 (0) := deduce h p98_112 p112_84 p84_82 rfl
  have p98_82 : Has g f 98 82 (0) := back h p82_98
  have p224_196 : Has g f 224 196 (0) := deduce h p196_84 p84_112 p112_224 rfl
  have p196_224 : Has g f 196 224 (0) := back h p224_196
  have p176_148 : Has g f 176 148 (0) := deduce h p148_84 p84_112 p112_176 rfl
  have p148_176 : Has g f 148 176 (0) := back h p176_148
  have p164_148 : Has g f 164 148 (0) := deduce h p148_84 p84_100 p100_164 rfl
  have p148_164 : Has g f 148 164 (0) := back h p164_148
  have p322_321 : Has g f 322 321 (0) := deduce h p321_97 p97_98 p98_322 rfl
  have p321_322 : Has g f 321 322 (0) := back h p322_321
  have p328_321 : Has g f 328 321 (0) := deduce h p321_97 p97_104 p104_328 rfl
  have p321_328 : Has g f 321 328 (0) := back h p328_321
  have p336_322 : Has g f 336 322 (0) := deduce h p322_98 p98_112 p112_336 rfl
  have p322_336 : Has g f 322 336 (0) := back h p336_322
  have p388_164 : Has g f 388 164 (0) := deduce h p164_100 p100_324 p324_388 rfl
  have p164_388 : Has g f 164 388 (0) := back h p388_164
  have p448_336 : Has g f 448 336 (0) := deduce h p336_112 p112_224 p224_448 rfl
  have p336_448 : Has g f 336 448 (0) := back h p448_336
  have p400_176 : Has g f 400 176 (0) := deduce h p176_112 p112_336 p336_400 rfl
  have p176_400 : Has g f 176 400 (0) := back h p400_176
  have p152_145 : Has g f 152 145 (0) := deduce h p145_131 p131_138 p138_152 rfl
  have p145_152 : Has g f 145 152 (0) := back h p152_145
  have p137_145 : Has g f 137 145 (-1) := deduce h p145_152 p152_138 p138_137 rfl
  have p145_137 : Has g f 145 137 (1) := back h p137_145
  have p152_208 : Has g f 152 208 (0) := deduce h p208_194 p194_138 p138_152 rfl
  have p208_152 : Has g f 208 152 (0) := back h p152_208
  have p304_276 : Has g f 304 276 (0) := deduce h p276_148 p148_176 p176_304 rfl
  have p276_304 : Has g f 276 304 (0) := back h p304_276
  have p292_276 : Has g f 292 276 (0) := deduce h p276_148 p148_164 p164_292 rfl
  have p276_292 : Has g f 276 292 (0) := back h p292_276
  have p392_385 : Has g f 392 385 (0) := deduce h p385_161 p161_168 p168_392 rfl
  have p385_392 : Has g f 385 392 (0) := back h p392_385
  have p296_289 : Has g f 296 289 (0) := deduce h p289_161 p161_168 p168_296 rfl
  have p289_296 : Has g f 289 296 (0) := back h p296_289
  have p276_388 : Has g f 276 388 (0) := deduce h p388_164 p164_148 p148_276 rfl
  have p388_276 : Has g f 388 276 (0) := back h p276_388
  have p448_392 : Has g f 448 392 (0) := deduce h p392_168 p168_224 p224_448 rfl
  have p392_448 : Has g f 392 448 (0) := back h p448_392
  have p352_296 : Has g f 352 296 (0) := deduce h p296_168 p168_224 p224_352 rfl
  have p296_352 : Has g f 296 352 (0) := back h p352_296
  have p265_273 : Has g f 265 273 (0) := deduce h p273_280 p280_266 p266_265 rfl
  have p273_265 : Has g f 273 265 (0) := back h p265_273
  have p19_11 : Has g f 19 11 (0) := deduce h p11_13 p13_21 p21_19 rfl
  have p11_19 : Has g f 11 19 (0) := back h p19_11
  have p22_21 : Has g f 22 21 (0) := deduce h p21_13 p13_14 p14_22 rfl
  have p21_22 : Has g f 21 22 (0) := back h p22_21
  have p37_35 : Has g f 37 35 (0) := deduce h p35_19 p19_21 p21_37 rfl
  have p35_37 : Has g f 35 37 (0) := back h p37_35
  have p50_49 : Has g f 50 49 (0) := deduce h p49_21 p21_22 p22_50 rfl
  have p49_50 : Has g f 49 50 (0) := back h p50_49
  have p38_37 : Has g f 38 37 (0) := deduce h p37_21 p21_22 p22_38 rfl
  have p37_38 : Has g f 37 38 (0) := back h p38_37
  have p134_133 : Has g f 134 133 (0) := deduce h p133_21 p21_22 p22_134 rfl
  have p133_134 : Has g f 133 134 (0) := back h p134_133
  have p41_25 : Has g f 41 25 (1) := deduce h p25_26 p26_42 p42_41 rfl
  have p25_41 : Has g f 25 41 (-1) := back h p41_25
  have p81_97 : Has g f 81 97 (-1) := deduce h p97_41 p41_25 p25_81 rfl
  have p97_81 : Has g f 97 81 (1) := back h p81_97
  have p44_42 : Has g f 44 42 (0) := deduce h p42_26 p26_28 p28_44 rfl
  have p42_44 : Has g f 42 44 (0) := back h p44_42
  have p261_259 : Has g f 261 259 (0) := deduce h p259_35 p35_37 p37_261 rfl
  have p259_261 : Has g f 259 261 (0) := back h p261_259
  have p262_261 : Has g f 262 261 (0) := deduce h p261_37 p37_38 p38_262 rfl
  have p261_262 : Has g f 261 262 (0) := back h p262_261
  have p52_50 : Has g f 52 50 (0) := deduce h p50_42 p42_44 p44_52 rfl
  have p50_52 : Has g f 50 52 (0) := back h p52_50
  have p100_98 : Has g f 100 98 (0) := deduce h p98_42 p42_44 p44_100 rfl
  have p98_100 : Has g f 98 100 (0) := back h p100_98
  have p268_266 : Has g f 268 266 (0) := deduce h p266_42 p42_44 p44_268 rfl
  have p266_268 : Has g f 266 268 (0) := back h p268_266
  have p162_161 : Has g f 162 161 (0) := deduce h p161_49 p49_50 p50_162 rfl
  have p161_162 : Has g f 161 162 (0) := back h p162_161
  have p274_273 : Has g f 274 273 (0) := deduce h p273_49 p49_50 p50_274 rfl
  have p273_274 : Has g f 273 274 (0) := back h p274_273
  have p74_82 : Has g f 74 82 (-1) := deduce h p82_81 p81_73 p73_74 rfl
  have p82_74 : Has g f 82 74 (1) := back h p74_82
  have p74_138 : Has g f 74 138 (-1) := deduce h p138_137 p137_73 p73_74 rfl
  have p138_74 : Has g f 138 74 (1) := back h p74_138
  have p81_145 : Has g f 81 145 (-1) := deduce h p145_137 p137_73 p73_81 rfl
  have p145_81 : Has g f 145 81 (1) := back h p81_145
  have p76_84 : Has g f 76 84 (-1) := deduce h p84_82 p82_74 p74_76 rfl
  have p84_76 : Has g f 84 76 (1) := back h p76_84
  have p76_140 : Has g f 76 140 (-1) := deduce h p140_138 p138_74 p74_76 rfl
  have p140_76 : Has g f 140 76 (1) := back h p76_140
  have p88_152 : Has g f 88 152 (-1) := deduce h p152_138 p138_74 p74_88 rfl
  have p152_88 : Has g f 152 88 (1) := back h p88_152
  have p146_138 : Has g f 146 138 (0) := deduce h p138_74 p74_82 p82_146 rfl
  have p138_146 : Has g f 138 146 (0) := back h p146_138
  have p104_112 : Has g f 104 112 (-1) := deduce h p112_84 p84_76 p76_104 rfl
  have p112_104 : Has g f 112 104 (1) := back h p104_112
  have p104_168 : Has g f 104 168 (-1) := deduce h p168_140 p140_76 p76_104 rfl
  have p168_104 : Has g f 168 104 (1) := back h p104_168
  have p148_140 : Has g f 148 140 (0) := deduce h p140_76 p76_84 p84_148 rfl
  have p140_148 : Has g f 140 148 (0) := back h p148_140
  have p146_145 : Has g f 146 145 (0) := deduce h p145_81 p81_82 p82_146 rfl
  have p145_146 : Has g f 145 146 (0) := back h p146_145
  have p88_104 : Has g f 88 104 (-1) := deduce h p104_97 p97_81 p81_88 rfl
  have p104_88 : Has g f 104 88 (1) := back h p88_104
  have p168_152 : Has g f 168 152 (1) := deduce h p152_88 p88_104 p104_168 rfl
  have p152_168 : Has g f 152 168 (-1) := back h p168_152
  have p161_97 : Has g f 161 97 (1) := deduce h p97_104 p104_168 p168_161 rfl
  have p97_161 : Has g f 97 161 (-1) := back h p161_97
  have p321_385 : Has g f 321 385 (-1) := deduce h p385_161 p161_97 p97_321 rfl
  have p385_321 : Has g f 385 321 (1) := back h p321_385
  have p324_322 : Has g f 324 322 (0) := deduce h p322_98 p98_100 p100_324 rfl
  have p322_324 : Has g f 322 324 (0) := back h p324_322
  have p336_328 : Has g f 336 328 (1) := deduce h p328_104 p104_112 p112_336 rfl
  have p328_336 : Has g f 328 336 (-1) := back h p336_328
  have p176_168 : Has g f 176 168 (0) := deduce h p168_104 p104_112 p112_176 rfl
  have p168_176 : Has g f 168 176 (0) := back h p176_168
  have p328_392 : Has g f 328 392 (-1) := deduce h p392_168 p168_104 p104_328 rfl
  have p392_328 : Has g f 392 328 (1) := back h p328_392
  have p161_145 : Has g f 161 145 (1) := deduce h p145_152 p152_168 p168_161 rfl
  have p145_161 : Has g f 145 161 (-1) := back h p161_145
  have p208_224 : Has g f 208 224 (-1) := deduce h p224_168 p168_152 p152_208 rfl
  have p224_208 : Has g f 224 208 (1) := back h p208_224
  have p386_385 : Has g f 386 385 (0) := deduce h p385_161 p161_162 p162_386 rfl
  have p385_386 : Has g f 385 386 (0) := back h p386_385
  have p290_289 : Has g f 290 289 (0) := deduce h p289_161 p161_162 p162_290 rfl
  have p289_290 : Has g f 289 290 (0) := back h p290_289
  have p145_273 : Has g f 145 273 (-1) := deduce h p273_385 p385_161 p161_145 rfl
  have p273_145 : Has g f 273 145 (1) := back h p145_273
  have p400_392 : Has g f 400 392 (0) := deduce h p392_168 p168_176 p176_400 rfl
  have p392_400 : Has g f 392 400 (0) := back h p400_392
  have p304_296 : Has g f 304 296 (0) := deduce h p296_168 p168_176 p176_304 rfl
  have p296_304 : Has g f 296 304 (0) := back h p304_296
  have p152_280 : Has g f 152 280 (-1) := deduce h p280_392 p392_168 p168_152 rfl
  have p280_152 : Has g f 280 152 (1) := back h p152_280
  have p208_336 : Has g f 208 336 (-1) := deduce h p336_448 p448_224 p224_208 rfl
  have p336_208 : Has g f 336 208 (1) := back h p208_336
  have p322_386 : Has g f 322 386 (-1) := deduce h p386_385 p385_321 p321_322 rfl
  have p386_322 : Has g f 386 322 (1) := back h p322_386
  have p388_386 : Has g f 388 386 (-1) := deduce h p386_322 p322_324 p324_388 rfl
  have p386_388 : Has g f 386 388 (1) := back h p388_386
  have p400_386 : Has g f 400 386 (-1) := deduce h p386_322 p322_336 p336_400 rfl
  have p386_400 : Has g f 386 400 (1) := back h p400_386
  have p131_67 : Has g f 131 67 (1) := deduce h p67_74 p74_138 p138_131 rfl
  have p67_131 : Has g f 67 131 (-1) := back h p131_67
  have p69_133 : Has g f 69 133 (-1) := deduce h p133_131 p131_67 p67_69 rfl
  have p133_69 : Has g f 133 69 (1) := back h p69_133
  have p70_134 : Has g f 70 134 (-1) := deduce h p134_133 p133_69 p69_70 rfl
  have p134_70 : Has g f 134 70 (1) := back h p70_134
  have p148_134 : Has g f 148 134 (-1) := deduce h p134_70 p70_84 p84_148 rfl
  have p134_148 : Has g f 134 148 (1) := back h p148_134
  have p98_162 : Has g f 98 162 (-1) := deduce h p162_134 p134_70 p70_98 rfl
  have p162_98 : Has g f 162 98 (1) := back h p98_162
  have p162_146 : Has g f 162 146 (1) := deduce h p146_82 p82_98 p98_162 rfl
  have p146_162 : Has g f 146 162 (-1) := back h p162_146
  have p164_162 : Has g f 164 162 (-1) := deduce h p162_98 p98_100 p100_164 rfl
  have p162_164 : Has g f 162 164 (1) := back h p164_162
  have p176_162 : Has g f 176 162 (-1) := deduce h p162_98 p98_112 p112_176 rfl
  have p162_176 : Has g f 162 176 (1) := back h p176_162
  have p259_131 : Has g f 259 131 (1) := deduce h p131_145 p145_273 p273_259 rfl
  have p131_259 : Has g f 131 259 (-1) := back h p259_131
  have p265_137 : Has g f 265 137 (2) := deduce h p137_145 p145_273 p273_265 rfl
  have p137_265 : Has g f 137 265 (-2) := back h p265_137
  have p193_321 : Has g f 193 321 (-2) := deduce h p321_265 p265_137 p137_193 rfl
  have p321_193 : Has g f 321 193 (2) := back h p193_321
  have p266_138 : Has g f 266 138 (1) := deduce h p138_152 p152_280 p280_266 rfl
  have p138_266 : Has g f 138 266 (-1) := back h p266_138
  have p146_274 : Has g f 146 274 (-1) := deduce h p274_266 p266_138 p138_146 rfl
  have p274_146 : Has g f 274 146 (1) := back h p146_274
  have p194_322 : Has g f 194 322 (-1) := deduce h p322_266 p266_138 p138_194 rfl
  have p322_194 : Has g f 322 194 (1) := back h p194_322
  have p289_273 : Has g f 289 273 (0) := deduce h p273_145 p145_161 p161_289 rfl
  have p273_289 : Has g f 273 289 (0) := back h p289_273
  have p276_274 : Has g f 276 274 (-1) := deduce h p274_146 p146_148 p148_276 rfl
  have p274_276 : Has g f 274 276 (1) := back h p276_274
  have p290_274 : Has g f 290 274 (0) := deduce h p274_146 p146_162 p162_290 rfl
  have p274_290 : Has g f 274 290 (0) := back h p290_274
  have p296_280 : Has g f 296 280 (0) := deduce h p280_152 p152_168 p168_296 rfl
  have p280_296 : Has g f 280 296 (0) := back h p296_280
  have p292_290 : Has g f 292 290 (-1) := deduce h p290_162 p162_164 p164_292 rfl
  have p290_292 : Has g f 290 292 (1) := back h p292_290
  have p304_290 : Has g f 304 290 (-1) := deduce h p290_162 p162_176 p176_304 rfl
  have p290_304 : Has g f 290 304 (1) := back h p304_290
  have p200_328 : Has g f 200 328 (-2) := deduce h p328_321 p321_193 p193_200 rfl
  have p328_200 : Has g f 328 200 (2) := back h p200_328
  have p196_324 : Has g f 196 324 (-1) := deduce h p324_322 p322_194 p194_196 rfl
  have p324_196 : Has g f 324 196 (1) := back h p196_324
  have p352_324 : Has g f 352 324 (-1) := deduce h p324_196 p196_224 p224_352 rfl
  have p324_352 : Has g f 324 352 (1) := back h p352_324
  have p200_208 : Has g f 200 208 (-2) := deduce h p208_336 p336_328 p328_200 rfl
  have p208_200 : Has g f 208 200 (2) := back h p200_208
  have p352_336 : Has g f 352 336 (0) := deduce h p336_208 p208_224 p224_352 rfl
  have p336_352 : Has g f 336 352 (0) := back h p352_336
  have p268_276 : Has g f 268 276 (1) := deduce h p276_274 p274_266 p266_268 rfl
  have p276_268 : Has g f 276 268 (-1) := back h p268_276
  have p268_296 : Has g f 268 296 (1) := deduce h p296_304 p304_276 p276_268 rfl
  have p296_268 : Has g f 296 268 (-1) := back h p268_296
  have p416_388 : Has g f 416 388 (-1) := deduce h p388_324 p324_352 p352_416 rfl
  have p388_416 : Has g f 388 416 (1) := back h p416_388
  have p416_400 : Has g f 416 400 (0) := deduce h p400_336 p336_352 p352_416 rfl
  have p400_416 : Has g f 400 416 (0) := back h p416_400
  have p52_276 : Has g f 52 276 (1) := deduce h p276_268 p268_44 p44_52 rfl
  have p276_52 : Has g f 276 52 (-1) := back h p52_276
  have p52_164 : Has g f 52 164 (1) := deduce h p164_162 p162_50 p50_52 rfl
  have p164_52 : Has g f 164 52 (-1) := back h p52_164
  have p133_261 : Has g f 133 261 (-1) := deduce h p261_259 p259_131 p131_133 rfl
  have p261_133 : Has g f 261 133 (1) := back h p133_261
  have p134_262 : Has g f 134 262 (-1) := deduce h p262_261 p261_133 p133_134 rfl
  have p262_134 : Has g f 262 134 (1) := back h p134_262
  have p140_268 : Has g f 140 268 (-1) := deduce h p268_261 p261_133 p133_140 rfl
  have p268_140 : Has g f 268 140 (1) := back h p140_268
  have p289_261 : Has g f 289 261 (-1) := deduce h p261_133 p133_161 p161_289 rfl
  have p261_289 : Has g f 261 289 (1) := back h p289_261
  have p276_262 : Has g f 276 262 (-2) := deduce h p262_134 p134_148 p148_276 rfl
  have p262_276 : Has g f 262 276 (2) := back h p276_262
  have p290_262 : Has g f 290 262 (-1) := deduce h p262_134 p134_162 p162_290 rfl
  have p262_290 : Has g f 262 290 (1) := back h p290_262
  have p304_416 : Has g f 304 416 (1) := deduce h p416_388 p388_276 p276_304 rfl
  have p416_304 : Has g f 416 304 (-1) := back h p304_416
  have p38_52 : Has g f 38 52 (1) := deduce h p52_276 p276_262 p262_38 rfl
  have p52_38 : Has g f 52 38 (-1) := back h p38_52
  have g7 : GoodAt f g 7 :=
    ⟨(consAll (x := 14) (p := (fun v : Nat => ∃ n : Int, Has g f 7 v n)) (Exists.intro (0) p7_14)
    (consAll (x := 21) (p := (fun v : Nat => ∃ n : Int, Has g f 7 v n)) (Exists.intro (0) p7_21)
    (consAll (x := 35) (p := (fun v : Nat => ∃ n : Int, Has g f 7 v n)) (Exists.intro (0) p7_35)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 7 v n)))))),
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 7 e.1 e.2.1 e.2.2 = g)))⟩
  have g11 : GoodAt f g 11 :=
    ⟨(consAll (x := 13) (p := (fun v : Nat => ∃ n : Int, Has g f 11 v n)) (Exists.intro (0) p11_13)
    (consAll (x := 19) (p := (fun v : Nat => ∃ n : Int, Has g f 11 v n)) (Exists.intro (0) p11_19)
    (consAll (x := 25) (p := (fun v : Nat => ∃ n : Int, Has g f 11 v n)) (Exists.intro (0) p11_25)
    (consAll (x := 67) (p := (fun v : Nat => ∃ n : Int, Has g f 11 v n)) (Exists.intro (0) p11_67)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 11 v n))))))),
    (consAll (x := (19,26,25)) (p := (fun e : Nat × Nat × Nat => circuit f 11 e.1 e.2.1 e.2.2 = g)) (makeTurn p11_19 p19_26 p26_25 p25_11 rfl)
    (consAll (x := (13,41,25)) (p := (fun e : Nat × Nat × Nat => circuit f 11 e.1 e.2.1 e.2.2 = g)) (makeTurn p11_13 p13_41 p41_25 p25_11 rfl)
    (consAll (x := (19,131,67)) (p := (fun e : Nat × Nat × Nat => circuit f 11 e.1 e.2.1 e.2.2 = g)) (makeTurn p11_19 p19_131 p131_67 p67_11 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 11 e.1 e.2.1 e.2.2 = g))))))⟩
  have g13 : GoodAt f g 13 :=
    ⟨(consAll (x := 14) (p := (fun v : Nat => ∃ n : Int, Has g f 13 v n)) (Exists.intro (0) p13_14)
    (consAll (x := 11) (p := (fun v : Nat => ∃ n : Int, Has g f 13 v n)) (Exists.intro (0) p13_11)
    (consAll (x := 21) (p := (fun v : Nat => ∃ n : Int, Has g f 13 v n)) (Exists.intro (0) p13_21)
    (consAll (x := 41) (p := (fun v : Nat => ∃ n : Int, Has g f 13 v n)) (Exists.intro (0) p13_41)
    (consAll (x := 69) (p := (fun v : Nat => ∃ n : Int, Has g f 13 v n)) (Exists.intro (0) p13_69)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 13 v n)))))))),
    (consAll (x := (41,25,11)) (p := (fun e : Nat × Nat × Nat => circuit f 13 e.1 e.2.1 e.2.2 = g)) (makeTurn p13_41 p41_25 p25_11 p11_13 rfl)
    (consAll (x := (21,133,69)) (p := (fun e : Nat × Nat × Nat => circuit f 13 e.1 e.2.1 e.2.2 = g)) (makeTurn p13_21 p21_133 p133_69 p69_13 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 13 e.1 e.2.1 e.2.2 = g)))))⟩
  have g14 : GoodAt f g 14 :=
    ⟨(consAll (x := 13) (p := (fun v : Nat => ∃ n : Int, Has g f 14 v n)) (Exists.intro (0) p14_13)
    (consAll (x := 22) (p := (fun v : Nat => ∃ n : Int, Has g f 14 v n)) (Exists.intro (0) p14_22)
    (consAll (x := 7) (p := (fun v : Nat => ∃ n : Int, Has g f 14 v n)) (Exists.intro (0) p14_7)
    (consAll (x := 28) (p := (fun v : Nat => ∃ n : Int, Has g f 14 v n)) (Exists.intro (0) p14_28)
    (consAll (x := 42) (p := (fun v : Nat => ∃ n : Int, Has g f 14 v n)) (Exists.intro (0) p14_42)
    (consAll (x := 70) (p := (fun v : Nat => ∃ n : Int, Has g f 14 v n)) (Exists.intro (0) p14_70)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 14 v n))))))))),
    (consAll (x := (22,134,70)) (p := (fun e : Nat × Nat × Nat => circuit f 14 e.1 e.2.1 e.2.2 = g)) (makeTurn p14_22 p22_134 p134_70 p70_14 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 14 e.1 e.2.1 e.2.2 = g))))⟩
  have g19 : GoodAt f g 19 :=
    ⟨(consAll (x := 21) (p := (fun v : Nat => ∃ n : Int, Has g f 19 v n)) (Exists.intro (0) p19_21)
    (consAll (x := 11) (p := (fun v : Nat => ∃ n : Int, Has g f 19 v n)) (Exists.intro (0) p19_11)
    (consAll (x := 35) (p := (fun v : Nat => ∃ n : Int, Has g f 19 v n)) (Exists.intro (0) p19_35)
    (consAll (x := 26) (p := (fun v : Nat => ∃ n : Int, Has g f 19 v n)) (Exists.intro (0) p19_26)
    (consAll (x := 131) (p := (fun v : Nat => ∃ n : Int, Has g f 19 v n)) (Exists.intro (0) p19_131)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 19 v n)))))))),
    (consAll (x := (26,25,11)) (p := (fun e : Nat × Nat × Nat => circuit f 19 e.1 e.2.1 e.2.2 = g)) (makeTurn p19_26 p26_25 p25_11 p11_19 rfl)
    (consAll (x := (131,67,11)) (p := (fun e : Nat × Nat × Nat => circuit f 19 e.1 e.2.1 e.2.2 = g)) (makeTurn p19_131 p131_67 p67_11 p11_19 rfl)
    (consAll (x := (35,259,131)) (p := (fun e : Nat × Nat × Nat => circuit f 19 e.1 e.2.1 e.2.2 = g)) (makeTurn p19_35 p35_259 p259_131 p131_19 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 19 e.1 e.2.1 e.2.2 = g))))))⟩
  have g21 : GoodAt f g 21 :=
    ⟨(consAll (x := 22) (p := (fun v : Nat => ∃ n : Int, Has g f 21 v n)) (Exists.intro (0) p21_22)
    (consAll (x := 19) (p := (fun v : Nat => ∃ n : Int, Has g f 21 v n)) (Exists.intro (0) p21_19)
    (consAll (x := 13) (p := (fun v : Nat => ∃ n : Int, Has g f 21 v n)) (Exists.intro (0) p21_13)
    (consAll (x := 37) (p := (fun v : Nat => ∃ n : Int, Has g f 21 v n)) (Exists.intro (0) p21_37)
    (consAll (x := 28) (p := (fun v : Nat => ∃ n : Int, Has g f 21 v n)) (Exists.intro (0) p21_28)
    (consAll (x := 7) (p := (fun v : Nat => ∃ n : Int, Has g f 21 v n)) (Exists.intro (0) p21_7)
    (consAll (x := 49) (p := (fun v : Nat => ∃ n : Int, Has g f 21 v n)) (Exists.intro (0) p21_49)
    (consAll (x := 133) (p := (fun v : Nat => ∃ n : Int, Has g f 21 v n)) (Exists.intro (0) p21_133)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 21 v n))))))))))),
    (consAll (x := (133,69,13)) (p := (fun e : Nat × Nat × Nat => circuit f 21 e.1 e.2.1 e.2.2 = g)) (makeTurn p21_133 p133_69 p69_13 p13_21 rfl)
    (consAll (x := (37,261,133)) (p := (fun e : Nat × Nat × Nat => circuit f 21 e.1 e.2.1 e.2.2 = g)) (makeTurn p21_37 p37_261 p261_133 p133_21 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 21 e.1 e.2.1 e.2.2 = g)))))⟩
  have g22 : GoodAt f g 22 :=
    ⟨(consAll (x := 21) (p := (fun v : Nat => ∃ n : Int, Has g f 22 v n)) (Exists.intro (0) p22_21)
    (consAll (x := 14) (p := (fun v : Nat => ∃ n : Int, Has g f 22 v n)) (Exists.intro (0) p22_14)
    (consAll (x := 38) (p := (fun v : Nat => ∃ n : Int, Has g f 22 v n)) (Exists.intro (0) p22_38)
    (consAll (x := 50) (p := (fun v : Nat => ∃ n : Int, Has g f 22 v n)) (Exists.intro (0) p22_50)
    (consAll (x := 134) (p := (fun v : Nat => ∃ n : Int, Has g f 22 v n)) (Exists.intro (0) p22_134)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 22 v n)))))))),
    (consAll (x := (38,52,50)) (p := (fun e : Nat × Nat × Nat => circuit f 22 e.1 e.2.1 e.2.2 = g)) (makeTurn p22_38 p38_52 p52_50 p50_22 rfl)
    (consAll (x := (134,70,14)) (p := (fun e : Nat × Nat × Nat => circuit f 22 e.1 e.2.1 e.2.2 = g)) (makeTurn p22_134 p134_70 p70_14 p14_22 rfl)
    (consAll (x := (38,262,134)) (p := (fun e : Nat × Nat × Nat => circuit f 22 e.1 e.2.1 e.2.2 = g)) (makeTurn p22_38 p38_262 p262_134 p134_22 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 22 e.1 e.2.1 e.2.2 = g))))))⟩
  have g25 : GoodAt f g 25 :=
    ⟨(consAll (x := 26) (p := (fun v : Nat => ∃ n : Int, Has g f 25 v n)) (Exists.intro (-1) p25_26)
    (consAll (x := 41) (p := (fun v : Nat => ∃ n : Int, Has g f 25 v n)) (Exists.intro (-1) p25_41)
    (consAll (x := 11) (p := (fun v : Nat => ∃ n : Int, Has g f 25 v n)) (Exists.intro (0) p25_11)
    (consAll (x := 81) (p := (fun v : Nat => ∃ n : Int, Has g f 25 v n)) (Exists.intro (0) p25_81)
    (consAll (x := 137) (p := (fun v : Nat => ∃ n : Int, Has g f 25 v n)) (Exists.intro (0) p25_137)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 25 v n)))))))),
    (consAll (x := (11,19,26)) (p := (fun e : Nat × Nat × Nat => circuit f 25 e.1 e.2.1 e.2.2 = g)) (makeTurn p25_11 p11_19 p19_26 p26_25 rfl)
    (consAll (x := (11,13,41)) (p := (fun e : Nat × Nat × Nat => circuit f 25 e.1 e.2.1 e.2.2 = g)) (makeTurn p25_11 p11_13 p13_41 p41_25 rfl)
    (consAll (x := (41,265,137)) (p := (fun e : Nat × Nat × Nat => circuit f 25 e.1 e.2.1 e.2.2 = g)) (makeTurn p25_41 p41_265 p265_137 p137_25 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 25 e.1 e.2.1 e.2.2 = g))))))⟩
  have g26 : GoodAt f g 26 :=
    ⟨(consAll (x := 25) (p := (fun v : Nat => ∃ n : Int, Has g f 26 v n)) (Exists.intro (1) p26_25)
    (consAll (x := 28) (p := (fun v : Nat => ∃ n : Int, Has g f 26 v n)) (Exists.intro (0) p26_28)
    (consAll (x := 42) (p := (fun v : Nat => ∃ n : Int, Has g f 26 v n)) (Exists.intro (0) p26_42)
    (consAll (x := 19) (p := (fun v : Nat => ∃ n : Int, Has g f 26 v n)) (Exists.intro (0) p26_19)
    (consAll (x := 82) (p := (fun v : Nat => ∃ n : Int, Has g f 26 v n)) (Exists.intro (0) p26_82)
    (consAll (x := 138) (p := (fun v : Nat => ∃ n : Int, Has g f 26 v n)) (Exists.intro (0) p26_138)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 26 v n))))))))),
    (consAll (x := (25,11,19)) (p := (fun e : Nat × Nat × Nat => circuit f 26 e.1 e.2.1 e.2.2 = g)) (makeTurn p26_25 p25_11 p11_19 p19_26 rfl)
    (consAll (x := (42,266,138)) (p := (fun e : Nat × Nat × Nat => circuit f 26 e.1 e.2.1 e.2.2 = g)) (makeTurn p26_42 p42_266 p266_138 p138_26 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 26 e.1 e.2.1 e.2.2 = g)))))⟩
  have g28 : GoodAt f g 28 :=
    ⟨(consAll (x := 26) (p := (fun v : Nat => ∃ n : Int, Has g f 28 v n)) (Exists.intro (0) p28_26)
    (consAll (x := 44) (p := (fun v : Nat => ∃ n : Int, Has g f 28 v n)) (Exists.intro (0) p28_44)
    (consAll (x := 21) (p := (fun v : Nat => ∃ n : Int, Has g f 28 v n)) (Exists.intro (0) p28_21)
    (consAll (x := 14) (p := (fun v : Nat => ∃ n : Int, Has g f 28 v n)) (Exists.intro (0) p28_14)
    (consAll (x := 56) (p := (fun v : Nat => ∃ n : Int, Has g f 28 v n)) (Exists.intro (0) p28_56)
    (consAll (x := 84) (p := (fun v : Nat => ∃ n : Int, Has g f 28 v n)) (Exists.intro (0) p28_84)
    (consAll (x := 140) (p := (fun v : Nat => ∃ n : Int, Has g f 28 v n)) (Exists.intro (0) p28_140)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 28 v n)))))))))),
    (consAll (x := (44,268,140)) (p := (fun e : Nat × Nat × Nat => circuit f 28 e.1 e.2.1 e.2.2 = g)) (makeTurn p28_44 p44_268 p268_140 p140_28 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 28 e.1 e.2.1 e.2.2 = g))))⟩
  have g35 : GoodAt f g 35 :=
    ⟨(consAll (x := 37) (p := (fun v : Nat => ∃ n : Int, Has g f 35 v n)) (Exists.intro (0) p35_37)
    (consAll (x := 19) (p := (fun v : Nat => ∃ n : Int, Has g f 35 v n)) (Exists.intro (0) p35_19)
    (consAll (x := 42) (p := (fun v : Nat => ∃ n : Int, Has g f 35 v n)) (Exists.intro (0) p35_42)
    (consAll (x := 49) (p := (fun v : Nat => ∃ n : Int, Has g f 35 v n)) (Exists.intro (0) p35_49)
    (consAll (x := 7) (p := (fun v : Nat => ∃ n : Int, Has g f 35 v n)) (Exists.intro (0) p35_7)
    (consAll (x := 259) (p := (fun v : Nat => ∃ n : Int, Has g f 35 v n)) (Exists.intro (0) p35_259)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 35 v n))))))))),
    (consAll (x := (259,131,19)) (p := (fun e : Nat × Nat × Nat => circuit f 35 e.1 e.2.1 e.2.2 = g)) (makeTurn p35_259 p259_131 p131_19 p19_35 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 35 e.1 e.2.1 e.2.2 = g))))⟩
  have g37 : GoodAt f g 37 :=
    ⟨(consAll (x := 38) (p := (fun v : Nat => ∃ n : Int, Has g f 37 v n)) (Exists.intro (0) p37_38)
    (consAll (x := 35) (p := (fun v : Nat => ∃ n : Int, Has g f 37 v n)) (Exists.intro (0) p37_35)
    (consAll (x := 21) (p := (fun v : Nat => ∃ n : Int, Has g f 37 v n)) (Exists.intro (0) p37_21)
    (consAll (x := 44) (p := (fun v : Nat => ∃ n : Int, Has g f 37 v n)) (Exists.intro (0) p37_44)
    (consAll (x := 261) (p := (fun v : Nat => ∃ n : Int, Has g f 37 v n)) (Exists.intro (0) p37_261)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 37 v n)))))))),
    (consAll (x := (38,52,44)) (p := (fun e : Nat × Nat × Nat => circuit f 37 e.1 e.2.1 e.2.2 = g)) (makeTurn p37_38 p38_52 p52_44 p44_37 rfl)
    (consAll (x := (261,133,21)) (p := (fun e : Nat × Nat × Nat => circuit f 37 e.1 e.2.1 e.2.2 = g)) (makeTurn p37_261 p261_133 p133_21 p21_37 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 37 e.1 e.2.1 e.2.2 = g)))))⟩
  have g38 : GoodAt f g 38 :=
    ⟨(consAll (x := 37) (p := (fun v : Nat => ∃ n : Int, Has g f 38 v n)) (Exists.intro (0) p38_37)
    (consAll (x := 22) (p := (fun v : Nat => ∃ n : Int, Has g f 38 v n)) (Exists.intro (0) p38_22)
    (consAll (x := 52) (p := (fun v : Nat => ∃ n : Int, Has g f 38 v n)) (Exists.intro (1) p38_52)
    (consAll (x := 262) (p := (fun v : Nat => ∃ n : Int, Has g f 38 v n)) (Exists.intro (0) p38_262)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 38 v n))))))),
    (consAll (x := (52,44,37)) (p := (fun e : Nat × Nat × Nat => circuit f 38 e.1 e.2.1 e.2.2 = g)) (makeTurn p38_52 p52_44 p44_37 p37_38 rfl)
    (consAll (x := (52,50,22)) (p := (fun e : Nat × Nat × Nat => circuit f 38 e.1 e.2.1 e.2.2 = g)) (makeTurn p38_52 p52_50 p50_22 p22_38 rfl)
    (consAll (x := (262,134,22)) (p := (fun e : Nat × Nat × Nat => circuit f 38 e.1 e.2.1 e.2.2 = g)) (makeTurn p38_262 p262_134 p134_22 p22_38 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 38 e.1 e.2.1 e.2.2 = g))))))⟩
  have g41 : GoodAt f g 41 :=
    ⟨(consAll (x := 42) (p := (fun v : Nat => ∃ n : Int, Has g f 41 v n)) (Exists.intro (0) p41_42)
    (consAll (x := 49) (p := (fun v : Nat => ∃ n : Int, Has g f 41 v n)) (Exists.intro (0) p41_49)
    (consAll (x := 25) (p := (fun v : Nat => ∃ n : Int, Has g f 41 v n)) (Exists.intro (1) p41_25)
    (consAll (x := 13) (p := (fun v : Nat => ∃ n : Int, Has g f 41 v n)) (Exists.intro (0) p41_13)
    (consAll (x := 97) (p := (fun v : Nat => ∃ n : Int, Has g f 41 v n)) (Exists.intro (0) p41_97)
    (consAll (x := 265) (p := (fun v : Nat => ∃ n : Int, Has g f 41 v n)) (Exists.intro (0) p41_265)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 41 v n))))))))),
    (consAll (x := (25,11,13)) (p := (fun e : Nat × Nat × Nat => circuit f 41 e.1 e.2.1 e.2.2 = g)) (makeTurn p41_25 p25_11 p11_13 p13_41 rfl)
    (consAll (x := (49,161,97)) (p := (fun e : Nat × Nat × Nat => circuit f 41 e.1 e.2.1 e.2.2 = g)) (makeTurn p41_49 p49_161 p161_97 p97_41 rfl)
    (consAll (x := (265,137,25)) (p := (fun e : Nat × Nat × Nat => circuit f 41 e.1 e.2.1 e.2.2 = g)) (makeTurn p41_265 p265_137 p137_25 p25_41 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 41 e.1 e.2.1 e.2.2 = g))))))⟩
  have g42 : GoodAt f g 42 :=
    ⟨(consAll (x := 41) (p := (fun v : Nat => ∃ n : Int, Has g f 42 v n)) (Exists.intro (0) p42_41)
    (consAll (x := 44) (p := (fun v : Nat => ∃ n : Int, Has g f 42 v n)) (Exists.intro (0) p42_44)
    (consAll (x := 50) (p := (fun v : Nat => ∃ n : Int, Has g f 42 v n)) (Exists.intro (0) p42_50)
    (consAll (x := 26) (p := (fun v : Nat => ∃ n : Int, Has g f 42 v n)) (Exists.intro (0) p42_26)
    (consAll (x := 35) (p := (fun v : Nat => ∃ n : Int, Has g f 42 v n)) (Exists.intro (0) p42_35)
    (consAll (x := 56) (p := (fun v : Nat => ∃ n : Int, Has g f 42 v n)) (Exists.intro (0) p42_56)
    (consAll (x := 14) (p := (fun v : Nat => ∃ n : Int, Has g f 42 v n)) (Exists.intro (0) p42_14)
    (consAll (x := 98) (p := (fun v : Nat => ∃ n : Int, Has g f 42 v n)) (Exists.intro (0) p42_98)
    (consAll (x := 266) (p := (fun v : Nat => ∃ n : Int, Has g f 42 v n)) (Exists.intro (0) p42_266)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 42 v n)))))))))))),
    (consAll (x := (50,162,98)) (p := (fun e : Nat × Nat × Nat => circuit f 42 e.1 e.2.1 e.2.2 = g)) (makeTurn p42_50 p50_162 p162_98 p98_42 rfl)
    (consAll (x := (266,138,26)) (p := (fun e : Nat × Nat × Nat => circuit f 42 e.1 e.2.1 e.2.2 = g)) (makeTurn p42_266 p266_138 p138_26 p26_42 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 42 e.1 e.2.1 e.2.2 = g)))))⟩
  have g44 : GoodAt f g 44 :=
    ⟨(consAll (x := 42) (p := (fun v : Nat => ∃ n : Int, Has g f 44 v n)) (Exists.intro (0) p44_42)
    (consAll (x := 52) (p := (fun v : Nat => ∃ n : Int, Has g f 44 v n)) (Exists.intro (0) p44_52)
    (consAll (x := 28) (p := (fun v : Nat => ∃ n : Int, Has g f 44 v n)) (Exists.intro (0) p44_28)
    (consAll (x := 37) (p := (fun v : Nat => ∃ n : Int, Has g f 44 v n)) (Exists.intro (0) p44_37)
    (consAll (x := 100) (p := (fun v : Nat => ∃ n : Int, Has g f 44 v n)) (Exists.intro (0) p44_100)
    (consAll (x := 268) (p := (fun v : Nat => ∃ n : Int, Has g f 44 v n)) (Exists.intro (0) p44_268)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 44 v n))))))))),
    (consAll (x := (37,38,52)) (p := (fun e : Nat × Nat × Nat => circuit f 44 e.1 e.2.1 e.2.2 = g)) (makeTurn p44_37 p37_38 p38_52 p52_44 rfl)
    (consAll (x := (52,164,100)) (p := (fun e : Nat × Nat × Nat => circuit f 44 e.1 e.2.1 e.2.2 = g)) (makeTurn p44_52 p52_164 p164_100 p100_44 rfl)
    (consAll (x := (268,140,28)) (p := (fun e : Nat × Nat × Nat => circuit f 44 e.1 e.2.1 e.2.2 = g)) (makeTurn p44_268 p268_140 p140_28 p28_44 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 44 e.1 e.2.1 e.2.2 = g))))))⟩
  have g49 : GoodAt f g 49 :=
    ⟨(consAll (x := 50) (p := (fun v : Nat => ∃ n : Int, Has g f 49 v n)) (Exists.intro (0) p49_50)
    (consAll (x := 41) (p := (fun v : Nat => ∃ n : Int, Has g f 49 v n)) (Exists.intro (0) p49_41)
    (consAll (x := 56) (p := (fun v : Nat => ∃ n : Int, Has g f 49 v n)) (Exists.intro (0) p49_56)
    (consAll (x := 35) (p := (fun v : Nat => ∃ n : Int, Has g f 49 v n)) (Exists.intro (0) p49_35)
    (consAll (x := 21) (p := (fun v : Nat => ∃ n : Int, Has g f 49 v n)) (Exists.intro (0) p49_21)
    (consAll (x := 161) (p := (fun v : Nat => ∃ n : Int, Has g f 49 v n)) (Exists.intro (0) p49_161)
    (consAll (x := 273) (p := (fun v : Nat => ∃ n : Int, Has g f 49 v n)) (Exists.intro (0) p49_273)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 49 v n)))))))))),
    (consAll (x := (161,97,41)) (p := (fun e : Nat × Nat × Nat => circuit f 49 e.1 e.2.1 e.2.2 = g)) (makeTurn p49_161 p161_97 p97_41 p41_49 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 49 e.1 e.2.1 e.2.2 = g))))⟩
  have g50 : GoodAt f g 50 :=
    ⟨(consAll (x := 49) (p := (fun v : Nat => ∃ n : Int, Has g f 50 v n)) (Exists.intro (0) p50_49)
    (consAll (x := 52) (p := (fun v : Nat => ∃ n : Int, Has g f 50 v n)) (Exists.intro (0) p50_52)
    (consAll (x := 42) (p := (fun v : Nat => ∃ n : Int, Has g f 50 v n)) (Exists.intro (0) p50_42)
    (consAll (x := 22) (p := (fun v : Nat => ∃ n : Int, Has g f 50 v n)) (Exists.intro (0) p50_22)
    (consAll (x := 162) (p := (fun v : Nat => ∃ n : Int, Has g f 50 v n)) (Exists.intro (0) p50_162)
    (consAll (x := 274) (p := (fun v : Nat => ∃ n : Int, Has g f 50 v n)) (Exists.intro (0) p50_274)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 50 v n))))))))),
    (consAll (x := (22,38,52)) (p := (fun e : Nat × Nat × Nat => circuit f 50 e.1 e.2.1 e.2.2 = g)) (makeTurn p50_22 p22_38 p38_52 p52_50 rfl)
    (consAll (x := (162,98,42)) (p := (fun e : Nat × Nat × Nat => circuit f 50 e.1 e.2.1 e.2.2 = g)) (makeTurn p50_162 p162_98 p98_42 p42_50 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 50 e.1 e.2.1 e.2.2 = g)))))⟩
  have g52 : GoodAt f g 52 :=
    ⟨(consAll (x := 50) (p := (fun v : Nat => ∃ n : Int, Has g f 52 v n)) (Exists.intro (0) p52_50)
    (consAll (x := 44) (p := (fun v : Nat => ∃ n : Int, Has g f 52 v n)) (Exists.intro (0) p52_44)
    (consAll (x := 38) (p := (fun v : Nat => ∃ n : Int, Has g f 52 v n)) (Exists.intro (-1) p52_38)
    (consAll (x := 164) (p := (fun v : Nat => ∃ n : Int, Has g f 52 v n)) (Exists.intro (1) p52_164)
    (consAll (x := 276) (p := (fun v : Nat => ∃ n : Int, Has g f 52 v n)) (Exists.intro (1) p52_276)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 52 v n)))))))),
    (consAll (x := (44,37,38)) (p := (fun e : Nat × Nat × Nat => circuit f 52 e.1 e.2.1 e.2.2 = g)) (makeTurn p52_44 p44_37 p37_38 p38_52 rfl)
    (consAll (x := (50,22,38)) (p := (fun e : Nat × Nat × Nat => circuit f 52 e.1 e.2.1 e.2.2 = g)) (makeTurn p52_50 p50_22 p22_38 p38_52 rfl)
    (consAll (x := (164,100,44)) (p := (fun e : Nat × Nat × Nat => circuit f 52 e.1 e.2.1 e.2.2 = g)) (makeTurn p52_164 p164_100 p100_44 p44_52 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 52 e.1 e.2.1 e.2.2 = g))))))⟩
  have g56 : GoodAt f g 56 :=
    ⟨(consAll (x := 49) (p := (fun v : Nat => ∃ n : Int, Has g f 56 v n)) (Exists.intro (0) p56_49)
    (consAll (x := 42) (p := (fun v : Nat => ∃ n : Int, Has g f 56 v n)) (Exists.intro (0) p56_42)
    (consAll (x := 28) (p := (fun v : Nat => ∃ n : Int, Has g f 56 v n)) (Exists.intro (0) p56_28)
    (consAll (x := 112) (p := (fun v : Nat => ∃ n : Int, Has g f 56 v n)) (Exists.intro (0) p56_112)
    (consAll (x := 168) (p := (fun v : Nat => ∃ n : Int, Has g f 56 v n)) (Exists.intro (0) p56_168)
    (consAll (x := 280) (p := (fun v : Nat => ∃ n : Int, Has g f 56 v n)) (Exists.intro (0) p56_280)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 56 v n))))))))),
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 56 e.1 e.2.1 e.2.2 = g)))⟩
  have g67 : GoodAt f g 67 :=
    ⟨(consAll (x := 69) (p := (fun v : Nat => ∃ n : Int, Has g f 67 v n)) (Exists.intro (0) p67_69)
    (consAll (x := 131) (p := (fun v : Nat => ∃ n : Int, Has g f 67 v n)) (Exists.intro (-1) p67_131)
    (consAll (x := 74) (p := (fun v : Nat => ∃ n : Int, Has g f 67 v n)) (Exists.intro (0) p67_74)
    (consAll (x := 81) (p := (fun v : Nat => ∃ n : Int, Has g f 67 v n)) (Exists.intro (0) p67_81)
    (consAll (x := 11) (p := (fun v : Nat => ∃ n : Int, Has g f 67 v n)) (Exists.intro (0) p67_11)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 67 v n)))))))),
    (consAll (x := (69,97,81)) (p := (fun e : Nat × Nat × Nat => circuit f 67 e.1 e.2.1 e.2.2 = g)) (makeTurn p67_69 p69_97 p97_81 p81_67 rfl)
    (consAll (x := (11,19,131)) (p := (fun e : Nat × Nat × Nat => circuit f 67 e.1 e.2.1 e.2.2 = g)) (makeTurn p67_11 p11_19 p19_131 p131_67 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 67 e.1 e.2.1 e.2.2 = g)))))⟩
  have g69 : GoodAt f g 69 :=
    ⟨(consAll (x := 70) (p := (fun v : Nat => ∃ n : Int, Has g f 69 v n)) (Exists.intro (0) p69_70)
    (consAll (x := 67) (p := (fun v : Nat => ∃ n : Int, Has g f 69 v n)) (Exists.intro (0) p69_67)
    (consAll (x := 133) (p := (fun v : Nat => ∃ n : Int, Has g f 69 v n)) (Exists.intro (-1) p69_133)
    (consAll (x := 76) (p := (fun v : Nat => ∃ n : Int, Has g f 69 v n)) (Exists.intro (0) p69_76)
    (consAll (x := 97) (p := (fun v : Nat => ∃ n : Int, Has g f 69 v n)) (Exists.intro (0) p69_97)
    (consAll (x := 13) (p := (fun v : Nat => ∃ n : Int, Has g f 69 v n)) (Exists.intro (0) p69_13)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 69 v n))))))))),
    (consAll (x := (70,84,76)) (p := (fun e : Nat × Nat × Nat => circuit f 69 e.1 e.2.1 e.2.2 = g)) (makeTurn p69_70 p70_84 p84_76 p76_69 rfl)
    (consAll (x := (97,81,67)) (p := (fun e : Nat × Nat × Nat => circuit f 69 e.1 e.2.1 e.2.2 = g)) (makeTurn p69_97 p97_81 p81_67 p67_69 rfl)
    (consAll (x := (13,21,133)) (p := (fun e : Nat × Nat × Nat => circuit f 69 e.1 e.2.1 e.2.2 = g)) (makeTurn p69_13 p13_21 p21_133 p133_69 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 69 e.1 e.2.1 e.2.2 = g))))))⟩
  have g70 : GoodAt f g 70 :=
    ⟨(consAll (x := 69) (p := (fun v : Nat => ∃ n : Int, Has g f 70 v n)) (Exists.intro (0) p70_69)
    (consAll (x := 134) (p := (fun v : Nat => ∃ n : Int, Has g f 70 v n)) (Exists.intro (-1) p70_134)
    (consAll (x := 84) (p := (fun v : Nat => ∃ n : Int, Has g f 70 v n)) (Exists.intro (0) p70_84)
    (consAll (x := 98) (p := (fun v : Nat => ∃ n : Int, Has g f 70 v n)) (Exists.intro (0) p70_98)
    (consAll (x := 14) (p := (fun v : Nat => ∃ n : Int, Has g f 70 v n)) (Exists.intro (0) p70_14)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 70 v n)))))))),
    (consAll (x := (84,76,69)) (p := (fun e : Nat × Nat × Nat => circuit f 70 e.1 e.2.1 e.2.2 = g)) (makeTurn p70_84 p84_76 p76_69 p69_70 rfl)
    (consAll (x := (14,22,134)) (p := (fun e : Nat × Nat × Nat => circuit f 70 e.1 e.2.1 e.2.2 = g)) (makeTurn p70_14 p14_22 p22_134 p134_70 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 70 e.1 e.2.1 e.2.2 = g)))))⟩
  have g73 : GoodAt f g 73 :=
    ⟨(consAll (x := 74) (p := (fun v : Nat => ∃ n : Int, Has g f 73 v n)) (Exists.intro (0) p73_74)
    (consAll (x := 81) (p := (fun v : Nat => ∃ n : Int, Has g f 73 v n)) (Exists.intro (0) p73_81)
    (consAll (x := 137) (p := (fun v : Nat => ∃ n : Int, Has g f 73 v n)) (Exists.intro (0) p73_137)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 73 v n)))))),
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 73 e.1 e.2.1 e.2.2 = g)))⟩
  have g74 : GoodAt f g 74 :=
    ⟨(consAll (x := 73) (p := (fun v : Nat => ∃ n : Int, Has g f 74 v n)) (Exists.intro (0) p74_73)
    (consAll (x := 76) (p := (fun v : Nat => ∃ n : Int, Has g f 74 v n)) (Exists.intro (0) p74_76)
    (consAll (x := 82) (p := (fun v : Nat => ∃ n : Int, Has g f 74 v n)) (Exists.intro (-1) p74_82)
    (consAll (x := 138) (p := (fun v : Nat => ∃ n : Int, Has g f 74 v n)) (Exists.intro (-1) p74_138)
    (consAll (x := 67) (p := (fun v : Nat => ∃ n : Int, Has g f 74 v n)) (Exists.intro (0) p74_67)
    (consAll (x := 88) (p := (fun v : Nat => ∃ n : Int, Has g f 74 v n)) (Exists.intro (0) p74_88)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 74 v n))))))))),
    (consAll (x := (76,104,88)) (p := (fun e : Nat × Nat × Nat => circuit f 74 e.1 e.2.1 e.2.2 = g)) (makeTurn p74_76 p76_104 p104_88 p88_74 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 74 e.1 e.2.1 e.2.2 = g))))⟩
  have g76 : GoodAt f g 76 :=
    ⟨(consAll (x := 74) (p := (fun v : Nat => ∃ n : Int, Has g f 76 v n)) (Exists.intro (0) p76_74)
    (consAll (x := 84) (p := (fun v : Nat => ∃ n : Int, Has g f 76 v n)) (Exists.intro (-1) p76_84)
    (consAll (x := 140) (p := (fun v : Nat => ∃ n : Int, Has g f 76 v n)) (Exists.intro (-1) p76_140)
    (consAll (x := 69) (p := (fun v : Nat => ∃ n : Int, Has g f 76 v n)) (Exists.intro (0) p76_69)
    (consAll (x := 104) (p := (fun v : Nat => ∃ n : Int, Has g f 76 v n)) (Exists.intro (0) p76_104)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 76 v n)))))))),
    (consAll (x := (69,70,84)) (p := (fun e : Nat × Nat × Nat => circuit f 76 e.1 e.2.1 e.2.2 = g)) (makeTurn p76_69 p69_70 p70_84 p84_76 rfl)
    (consAll (x := (104,88,74)) (p := (fun e : Nat × Nat × Nat => circuit f 76 e.1 e.2.1 e.2.2 = g)) (makeTurn p76_104 p104_88 p88_74 p74_76 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 76 e.1 e.2.1 e.2.2 = g)))))⟩
  have g81 : GoodAt f g 81 :=
    ⟨(consAll (x := 82) (p := (fun v : Nat => ∃ n : Int, Has g f 81 v n)) (Exists.intro (-1) p81_82)
    (consAll (x := 73) (p := (fun v : Nat => ∃ n : Int, Has g f 81 v n)) (Exists.intro (0) p81_73)
    (consAll (x := 97) (p := (fun v : Nat => ∃ n : Int, Has g f 81 v n)) (Exists.intro (-1) p81_97)
    (consAll (x := 145) (p := (fun v : Nat => ∃ n : Int, Has g f 81 v n)) (Exists.intro (-1) p81_145)
    (consAll (x := 88) (p := (fun v : Nat => ∃ n : Int, Has g f 81 v n)) (Exists.intro (0) p81_88)
    (consAll (x := 67) (p := (fun v : Nat => ∃ n : Int, Has g f 81 v n)) (Exists.intro (0) p81_67)
    (consAll (x := 25) (p := (fun v : Nat => ∃ n : Int, Has g f 81 v n)) (Exists.intro (0) p81_25)
    (consAll (x := 193) (p := (fun v : Nat => ∃ n : Int, Has g f 81 v n)) (Exists.intro (0) p81_193)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 81 v n))))))))))),
    (consAll (x := (67,69,97)) (p := (fun e : Nat × Nat × Nat => circuit f 81 e.1 e.2.1 e.2.2 = g)) (makeTurn p81_67 p67_69 p69_97 p97_81 rfl)
    (consAll (x := (97,321,193)) (p := (fun e : Nat × Nat × Nat => circuit f 81 e.1 e.2.1 e.2.2 = g)) (makeTurn p81_97 p97_321 p321_193 p193_81 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 81 e.1 e.2.1 e.2.2 = g)))))⟩
  have g82 : GoodAt f g 82 :=
    ⟨(consAll (x := 81) (p := (fun v : Nat => ∃ n : Int, Has g f 82 v n)) (Exists.intro (1) p82_81)
    (consAll (x := 84) (p := (fun v : Nat => ∃ n : Int, Has g f 82 v n)) (Exists.intro (0) p82_84)
    (consAll (x := 74) (p := (fun v : Nat => ∃ n : Int, Has g f 82 v n)) (Exists.intro (1) p82_74)
    (consAll (x := 98) (p := (fun v : Nat => ∃ n : Int, Has g f 82 v n)) (Exists.intro (0) p82_98)
    (consAll (x := 146) (p := (fun v : Nat => ∃ n : Int, Has g f 82 v n)) (Exists.intro (0) p82_146)
    (consAll (x := 26) (p := (fun v : Nat => ∃ n : Int, Has g f 82 v n)) (Exists.intro (0) p82_26)
    (consAll (x := 194) (p := (fun v : Nat => ∃ n : Int, Has g f 82 v n)) (Exists.intro (0) p82_194)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 82 v n)))))))))),
    (consAll (x := (98,322,194)) (p := (fun e : Nat × Nat × Nat => circuit f 82 e.1 e.2.1 e.2.2 = g)) (makeTurn p82_98 p98_322 p322_194 p194_82 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 82 e.1 e.2.1 e.2.2 = g))))⟩
  have g84 : GoodAt f g 84 :=
    ⟨(consAll (x := 82) (p := (fun v : Nat => ∃ n : Int, Has g f 84 v n)) (Exists.intro (0) p84_82)
    (consAll (x := 76) (p := (fun v : Nat => ∃ n : Int, Has g f 84 v n)) (Exists.intro (1) p84_76)
    (consAll (x := 100) (p := (fun v : Nat => ∃ n : Int, Has g f 84 v n)) (Exists.intro (0) p84_100)
    (consAll (x := 148) (p := (fun v : Nat => ∃ n : Int, Has g f 84 v n)) (Exists.intro (0) p84_148)
    (consAll (x := 70) (p := (fun v : Nat => ∃ n : Int, Has g f 84 v n)) (Exists.intro (0) p84_70)
    (consAll (x := 112) (p := (fun v : Nat => ∃ n : Int, Has g f 84 v n)) (Exists.intro (0) p84_112)
    (consAll (x := 28) (p := (fun v : Nat => ∃ n : Int, Has g f 84 v n)) (Exists.intro (0) p84_28)
    (consAll (x := 196) (p := (fun v : Nat => ∃ n : Int, Has g f 84 v n)) (Exists.intro (0) p84_196)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 84 v n))))))))))),
    (consAll (x := (76,69,70)) (p := (fun e : Nat × Nat × Nat => circuit f 84 e.1 e.2.1 e.2.2 = g)) (makeTurn p84_76 p76_69 p69_70 p70_84 rfl)
    (consAll (x := (100,324,196)) (p := (fun e : Nat × Nat × Nat => circuit f 84 e.1 e.2.1 e.2.2 = g)) (makeTurn p84_100 p100_324 p324_196 p196_84 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 84 e.1 e.2.1 e.2.2 = g)))))⟩
  have g88 : GoodAt f g 88 :=
    ⟨(consAll (x := 104) (p := (fun v : Nat => ∃ n : Int, Has g f 88 v n)) (Exists.intro (-1) p88_104)
    (consAll (x := 152) (p := (fun v : Nat => ∃ n : Int, Has g f 88 v n)) (Exists.intro (-1) p88_152)
    (consAll (x := 81) (p := (fun v : Nat => ∃ n : Int, Has g f 88 v n)) (Exists.intro (0) p88_81)
    (consAll (x := 74) (p := (fun v : Nat => ∃ n : Int, Has g f 88 v n)) (Exists.intro (0) p88_74)
    (consAll (x := 200) (p := (fun v : Nat => ∃ n : Int, Has g f 88 v n)) (Exists.intro (0) p88_200)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 88 v n)))))))),
    (consAll (x := (74,76,104)) (p := (fun e : Nat × Nat × Nat => circuit f 88 e.1 e.2.1 e.2.2 = g)) (makeTurn p88_74 p74_76 p76_104 p104_88 rfl)
    (consAll (x := (152,208,200)) (p := (fun e : Nat × Nat × Nat => circuit f 88 e.1 e.2.1 e.2.2 = g)) (makeTurn p88_152 p152_208 p208_200 p200_88 rfl)
    (consAll (x := (104,328,200)) (p := (fun e : Nat × Nat × Nat => circuit f 88 e.1 e.2.1 e.2.2 = g)) (makeTurn p88_104 p104_328 p328_200 p200_88 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 88 e.1 e.2.1 e.2.2 = g))))))⟩
  have g97 : GoodAt f g 97 :=
    ⟨(consAll (x := 98) (p := (fun v : Nat => ∃ n : Int, Has g f 97 v n)) (Exists.intro (0) p97_98)
    (consAll (x := 81) (p := (fun v : Nat => ∃ n : Int, Has g f 97 v n)) (Exists.intro (1) p97_81)
    (consAll (x := 161) (p := (fun v : Nat => ∃ n : Int, Has g f 97 v n)) (Exists.intro (-1) p97_161)
    (consAll (x := 104) (p := (fun v : Nat => ∃ n : Int, Has g f 97 v n)) (Exists.intro (0) p97_104)
    (consAll (x := 69) (p := (fun v : Nat => ∃ n : Int, Has g f 97 v n)) (Exists.intro (0) p97_69)
    (consAll (x := 41) (p := (fun v : Nat => ∃ n : Int, Has g f 97 v n)) (Exists.intro (0) p97_41)
    (consAll (x := 321) (p := (fun v : Nat => ∃ n : Int, Has g f 97 v n)) (Exists.intro (0) p97_321)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 97 v n)))))))))),
    (consAll (x := (98,112,104)) (p := (fun e : Nat × Nat × Nat => circuit f 97 e.1 e.2.1 e.2.2 = g)) (makeTurn p97_98 p98_112 p112_104 p104_97 rfl)
    (consAll (x := (81,67,69)) (p := (fun e : Nat × Nat × Nat => circuit f 97 e.1 e.2.1 e.2.2 = g)) (makeTurn p97_81 p81_67 p67_69 p69_97 rfl)
    (consAll (x := (41,49,161)) (p := (fun e : Nat × Nat × Nat => circuit f 97 e.1 e.2.1 e.2.2 = g)) (makeTurn p97_41 p41_49 p49_161 p161_97 rfl)
    (consAll (x := (321,193,81)) (p := (fun e : Nat × Nat × Nat => circuit f 97 e.1 e.2.1 e.2.2 = g)) (makeTurn p97_321 p321_193 p193_81 p81_97 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 97 e.1 e.2.1 e.2.2 = g)))))))⟩
  have g98 : GoodAt f g 98 :=
    ⟨(consAll (x := 97) (p := (fun v : Nat => ∃ n : Int, Has g f 98 v n)) (Exists.intro (0) p98_97)
    (consAll (x := 100) (p := (fun v : Nat => ∃ n : Int, Has g f 98 v n)) (Exists.intro (0) p98_100)
    (consAll (x := 82) (p := (fun v : Nat => ∃ n : Int, Has g f 98 v n)) (Exists.intro (0) p98_82)
    (consAll (x := 162) (p := (fun v : Nat => ∃ n : Int, Has g f 98 v n)) (Exists.intro (-1) p98_162)
    (consAll (x := 112) (p := (fun v : Nat => ∃ n : Int, Has g f 98 v n)) (Exists.intro (0) p98_112)
    (consAll (x := 70) (p := (fun v : Nat => ∃ n : Int, Has g f 98 v n)) (Exists.intro (0) p98_70)
    (consAll (x := 42) (p := (fun v : Nat => ∃ n : Int, Has g f 98 v n)) (Exists.intro (0) p98_42)
    (consAll (x := 322) (p := (fun v : Nat => ∃ n : Int, Has g f 98 v n)) (Exists.intro (0) p98_322)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 98 v n))))))))))),
    (consAll (x := (112,104,97)) (p := (fun e : Nat × Nat × Nat => circuit f 98 e.1 e.2.1 e.2.2 = g)) (makeTurn p98_112 p112_104 p104_97 p97_98 rfl)
    (consAll (x := (42,50,162)) (p := (fun e : Nat × Nat × Nat => circuit f 98 e.1 e.2.1 e.2.2 = g)) (makeTurn p98_42 p42_50 p50_162 p162_98 rfl)
    (consAll (x := (322,194,82)) (p := (fun e : Nat × Nat × Nat => circuit f 98 e.1 e.2.1 e.2.2 = g)) (makeTurn p98_322 p322_194 p194_82 p82_98 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 98 e.1 e.2.1 e.2.2 = g))))))⟩
  have g100 : GoodAt f g 100 :=
    ⟨(consAll (x := 98) (p := (fun v : Nat => ∃ n : Int, Has g f 100 v n)) (Exists.intro (0) p100_98)
    (consAll (x := 84) (p := (fun v : Nat => ∃ n : Int, Has g f 100 v n)) (Exists.intro (0) p100_84)
    (consAll (x := 164) (p := (fun v : Nat => ∃ n : Int, Has g f 100 v n)) (Exists.intro (0) p100_164)
    (consAll (x := 44) (p := (fun v : Nat => ∃ n : Int, Has g f 100 v n)) (Exists.intro (0) p100_44)
    (consAll (x := 324) (p := (fun v : Nat => ∃ n : Int, Has g f 100 v n)) (Exists.intro (0) p100_324)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 100 v n)))))))),
    (consAll (x := (44,52,164)) (p := (fun e : Nat × Nat × Nat => circuit f 100 e.1 e.2.1 e.2.2 = g)) (makeTurn p100_44 p44_52 p52_164 p164_100 rfl)
    (consAll (x := (324,196,84)) (p := (fun e : Nat × Nat × Nat => circuit f 100 e.1 e.2.1 e.2.2 = g)) (makeTurn p100_324 p324_196 p196_84 p84_100 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 100 e.1 e.2.1 e.2.2 = g)))))⟩
  have g104 : GoodAt f g 104 :=
    ⟨(consAll (x := 112) (p := (fun v : Nat => ∃ n : Int, Has g f 104 v n)) (Exists.intro (-1) p104_112)
    (consAll (x := 88) (p := (fun v : Nat => ∃ n : Int, Has g f 104 v n)) (Exists.intro (1) p104_88)
    (consAll (x := 168) (p := (fun v : Nat => ∃ n : Int, Has g f 104 v n)) (Exists.intro (-1) p104_168)
    (consAll (x := 97) (p := (fun v : Nat => ∃ n : Int, Has g f 104 v n)) (Exists.intro (0) p104_97)
    (consAll (x := 76) (p := (fun v : Nat => ∃ n : Int, Has g f 104 v n)) (Exists.intro (0) p104_76)
    (consAll (x := 328) (p := (fun v : Nat => ∃ n : Int, Has g f 104 v n)) (Exists.intro (0) p104_328)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 104 v n))))))))),
    (consAll (x := (97,98,112)) (p := (fun e : Nat × Nat × Nat => circuit f 104 e.1 e.2.1 e.2.2 = g)) (makeTurn p104_97 p97_98 p98_112 p112_104 rfl)
    (consAll (x := (88,74,76)) (p := (fun e : Nat × Nat × Nat => circuit f 104 e.1 e.2.1 e.2.2 = g)) (makeTurn p104_88 p88_74 p74_76 p76_104 rfl)
    (consAll (x := (328,200,88)) (p := (fun e : Nat × Nat × Nat => circuit f 104 e.1 e.2.1 e.2.2 = g)) (makeTurn p104_328 p328_200 p200_88 p88_104 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 104 e.1 e.2.1 e.2.2 = g))))))⟩
  have g112 : GoodAt f g 112 :=
    ⟨(consAll (x := 104) (p := (fun v : Nat => ∃ n : Int, Has g f 112 v n)) (Exists.intro (1) p112_104)
    (consAll (x := 176) (p := (fun v : Nat => ∃ n : Int, Has g f 112 v n)) (Exists.intro (0) p112_176)
    (consAll (x := 98) (p := (fun v : Nat => ∃ n : Int, Has g f 112 v n)) (Exists.intro (0) p112_98)
    (consAll (x := 84) (p := (fun v : Nat => ∃ n : Int, Has g f 112 v n)) (Exists.intro (0) p112_84)
    (consAll (x := 56) (p := (fun v : Nat => ∃ n : Int, Has g f 112 v n)) (Exists.intro (0) p112_56)
    (consAll (x := 224) (p := (fun v : Nat => ∃ n : Int, Has g f 112 v n)) (Exists.intro (0) p112_224)
    (consAll (x := 336) (p := (fun v : Nat => ∃ n : Int, Has g f 112 v n)) (Exists.intro (0) p112_336)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 112 v n)))))))))),
    (consAll (x := (104,97,98)) (p := (fun e : Nat × Nat × Nat => circuit f 112 e.1 e.2.1 e.2.2 = g)) (makeTurn p112_104 p104_97 p97_98 p98_112 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 112 e.1 e.2.1 e.2.2 = g))))⟩
  have g131 : GoodAt f g 131 :=
    ⟨(consAll (x := 133) (p := (fun v : Nat => ∃ n : Int, Has g f 131 v n)) (Exists.intro (0) p131_133)
    (consAll (x := 67) (p := (fun v : Nat => ∃ n : Int, Has g f 131 v n)) (Exists.intro (1) p131_67)
    (consAll (x := 259) (p := (fun v : Nat => ∃ n : Int, Has g f 131 v n)) (Exists.intro (-1) p131_259)
    (consAll (x := 138) (p := (fun v : Nat => ∃ n : Int, Has g f 131 v n)) (Exists.intro (0) p131_138)
    (consAll (x := 145) (p := (fun v : Nat => ∃ n : Int, Has g f 131 v n)) (Exists.intro (0) p131_145)
    (consAll (x := 19) (p := (fun v : Nat => ∃ n : Int, Has g f 131 v n)) (Exists.intro (0) p131_19)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 131 v n))))))))),
    (consAll (x := (133,161,145)) (p := (fun e : Nat × Nat × Nat => circuit f 131 e.1 e.2.1 e.2.2 = g)) (makeTurn p131_133 p133_161 p161_145 p145_131 rfl)
    (consAll (x := (67,11,19)) (p := (fun e : Nat × Nat × Nat => circuit f 131 e.1 e.2.1 e.2.2 = g)) (makeTurn p131_67 p67_11 p11_19 p19_131 rfl)
    (consAll (x := (19,35,259)) (p := (fun e : Nat × Nat × Nat => circuit f 131 e.1 e.2.1 e.2.2 = g)) (makeTurn p131_19 p19_35 p35_259 p259_131 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 131 e.1 e.2.1 e.2.2 = g))))))⟩
  have g133 : GoodAt f g 133 :=
    ⟨(consAll (x := 134) (p := (fun v : Nat => ∃ n : Int, Has g f 133 v n)) (Exists.intro (0) p133_134)
    (consAll (x := 131) (p := (fun v : Nat => ∃ n : Int, Has g f 133 v n)) (Exists.intro (0) p133_131)
    (consAll (x := 69) (p := (fun v : Nat => ∃ n : Int, Has g f 133 v n)) (Exists.intro (1) p133_69)
    (consAll (x := 261) (p := (fun v : Nat => ∃ n : Int, Has g f 133 v n)) (Exists.intro (-1) p133_261)
    (consAll (x := 140) (p := (fun v : Nat => ∃ n : Int, Has g f 133 v n)) (Exists.intro (0) p133_140)
    (consAll (x := 161) (p := (fun v : Nat => ∃ n : Int, Has g f 133 v n)) (Exists.intro (0) p133_161)
    (consAll (x := 21) (p := (fun v : Nat => ∃ n : Int, Has g f 133 v n)) (Exists.intro (0) p133_21)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 133 v n)))))))))),
    (consAll (x := (134,148,140)) (p := (fun e : Nat × Nat × Nat => circuit f 133 e.1 e.2.1 e.2.2 = g)) (makeTurn p133_134 p134_148 p148_140 p140_133 rfl)
    (consAll (x := (161,145,131)) (p := (fun e : Nat × Nat × Nat => circuit f 133 e.1 e.2.1 e.2.2 = g)) (makeTurn p133_161 p161_145 p145_131 p131_133 rfl)
    (consAll (x := (69,13,21)) (p := (fun e : Nat × Nat × Nat => circuit f 133 e.1 e.2.1 e.2.2 = g)) (makeTurn p133_69 p69_13 p13_21 p21_133 rfl)
    (consAll (x := (21,37,261)) (p := (fun e : Nat × Nat × Nat => circuit f 133 e.1 e.2.1 e.2.2 = g)) (makeTurn p133_21 p21_37 p37_261 p261_133 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 133 e.1 e.2.1 e.2.2 = g)))))))⟩
  have g134 : GoodAt f g 134 :=
    ⟨(consAll (x := 133) (p := (fun v : Nat => ∃ n : Int, Has g f 134 v n)) (Exists.intro (0) p134_133)
    (consAll (x := 70) (p := (fun v : Nat => ∃ n : Int, Has g f 134 v n)) (Exists.intro (1) p134_70)
    (consAll (x := 262) (p := (fun v : Nat => ∃ n : Int, Has g f 134 v n)) (Exists.intro (-1) p134_262)
    (consAll (x := 148) (p := (fun v : Nat => ∃ n : Int, Has g f 134 v n)) (Exists.intro (1) p134_148)
    (consAll (x := 162) (p := (fun v : Nat => ∃ n : Int, Has g f 134 v n)) (Exists.intro (0) p134_162)
    (consAll (x := 22) (p := (fun v : Nat => ∃ n : Int, Has g f 134 v n)) (Exists.intro (0) p134_22)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 134 v n))))))))),
    (consAll (x := (148,140,133)) (p := (fun e : Nat × Nat × Nat => circuit f 134 e.1 e.2.1 e.2.2 = g)) (makeTurn p134_148 p148_140 p140_133 p133_134 rfl)
    (consAll (x := (70,14,22)) (p := (fun e : Nat × Nat × Nat => circuit f 134 e.1 e.2.1 e.2.2 = g)) (makeTurn p134_70 p70_14 p14_22 p22_134 rfl)
    (consAll (x := (22,38,262)) (p := (fun e : Nat × Nat × Nat => circuit f 134 e.1 e.2.1 e.2.2 = g)) (makeTurn p134_22 p22_38 p38_262 p262_134 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 134 e.1 e.2.1 e.2.2 = g))))))⟩
  have g137 : GoodAt f g 137 :=
    ⟨(consAll (x := 138) (p := (fun v : Nat => ∃ n : Int, Has g f 137 v n)) (Exists.intro (-1) p137_138)
    (consAll (x := 145) (p := (fun v : Nat => ∃ n : Int, Has g f 137 v n)) (Exists.intro (-1) p137_145)
    (consAll (x := 73) (p := (fun v : Nat => ∃ n : Int, Has g f 137 v n)) (Exists.intro (0) p137_73)
    (consAll (x := 265) (p := (fun v : Nat => ∃ n : Int, Has g f 137 v n)) (Exists.intro (-2) p137_265)
    (consAll (x := 193) (p := (fun v : Nat => ∃ n : Int, Has g f 137 v n)) (Exists.intro (0) p137_193)
    (consAll (x := 25) (p := (fun v : Nat => ∃ n : Int, Has g f 137 v n)) (Exists.intro (0) p137_25)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 137 v n))))))))),
    (consAll (x := (25,41,265)) (p := (fun e : Nat × Nat × Nat => circuit f 137 e.1 e.2.1 e.2.2 = g)) (makeTurn p137_25 p25_41 p41_265 p265_137 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 137 e.1 e.2.1 e.2.2 = g))))⟩
  have g138 : GoodAt f g 138 :=
    ⟨(consAll (x := 137) (p := (fun v : Nat => ∃ n : Int, Has g f 138 v n)) (Exists.intro (1) p138_137)
    (consAll (x := 140) (p := (fun v : Nat => ∃ n : Int, Has g f 138 v n)) (Exists.intro (0) p138_140)
    (consAll (x := 146) (p := (fun v : Nat => ∃ n : Int, Has g f 138 v n)) (Exists.intro (0) p138_146)
    (consAll (x := 74) (p := (fun v : Nat => ∃ n : Int, Has g f 138 v n)) (Exists.intro (1) p138_74)
    (consAll (x := 266) (p := (fun v : Nat => ∃ n : Int, Has g f 138 v n)) (Exists.intro (-1) p138_266)
    (consAll (x := 131) (p := (fun v : Nat => ∃ n : Int, Has g f 138 v n)) (Exists.intro (0) p138_131)
    (consAll (x := 152) (p := (fun v : Nat => ∃ n : Int, Has g f 138 v n)) (Exists.intro (0) p138_152)
    (consAll (x := 194) (p := (fun v : Nat => ∃ n : Int, Has g f 138 v n)) (Exists.intro (0) p138_194)
    (consAll (x := 26) (p := (fun v : Nat => ∃ n : Int, Has g f 138 v n)) (Exists.intro (0) p138_26)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 138 v n)))))))))))),
    (consAll (x := (140,168,152)) (p := (fun e : Nat × Nat × Nat => circuit f 138 e.1 e.2.1 e.2.2 = g)) (makeTurn p138_140 p140_168 p168_152 p152_138 rfl)
    (consAll (x := (26,42,266)) (p := (fun e : Nat × Nat × Nat => circuit f 138 e.1 e.2.1 e.2.2 = g)) (makeTurn p138_26 p26_42 p42_266 p266_138 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 138 e.1 e.2.1 e.2.2 = g)))))⟩
  have g140 : GoodAt f g 140 :=
    ⟨(consAll (x := 138) (p := (fun v : Nat => ∃ n : Int, Has g f 140 v n)) (Exists.intro (0) p140_138)
    (consAll (x := 148) (p := (fun v : Nat => ∃ n : Int, Has g f 140 v n)) (Exists.intro (0) p140_148)
    (consAll (x := 76) (p := (fun v : Nat => ∃ n : Int, Has g f 140 v n)) (Exists.intro (1) p140_76)
    (consAll (x := 268) (p := (fun v : Nat => ∃ n : Int, Has g f 140 v n)) (Exists.intro (-1) p140_268)
    (consAll (x := 133) (p := (fun v : Nat => ∃ n : Int, Has g f 140 v n)) (Exists.intro (0) p140_133)
    (consAll (x := 168) (p := (fun v : Nat => ∃ n : Int, Has g f 140 v n)) (Exists.intro (0) p140_168)
    (consAll (x := 196) (p := (fun v : Nat => ∃ n : Int, Has g f 140 v n)) (Exists.intro (0) p140_196)
    (consAll (x := 28) (p := (fun v : Nat => ∃ n : Int, Has g f 140 v n)) (Exists.intro (0) p140_28)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 140 v n))))))))))),
    (consAll (x := (133,134,148)) (p := (fun e : Nat × Nat × Nat => circuit f 140 e.1 e.2.1 e.2.2 = g)) (makeTurn p140_133 p133_134 p134_148 p148_140 rfl)
    (consAll (x := (168,152,138)) (p := (fun e : Nat × Nat × Nat => circuit f 140 e.1 e.2.1 e.2.2 = g)) (makeTurn p140_168 p168_152 p152_138 p138_140 rfl)
    (consAll (x := (28,44,268)) (p := (fun e : Nat × Nat × Nat => circuit f 140 e.1 e.2.1 e.2.2 = g)) (makeTurn p140_28 p28_44 p44_268 p268_140 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 140 e.1 e.2.1 e.2.2 = g))))))⟩
  have g145 : GoodAt f g 145 :=
    ⟨(consAll (x := 146) (p := (fun v : Nat => ∃ n : Int, Has g f 145 v n)) (Exists.intro (0) p145_146)
    (consAll (x := 137) (p := (fun v : Nat => ∃ n : Int, Has g f 145 v n)) (Exists.intro (1) p145_137)
    (consAll (x := 161) (p := (fun v : Nat => ∃ n : Int, Has g f 145 v n)) (Exists.intro (-1) p145_161)
    (consAll (x := 81) (p := (fun v : Nat => ∃ n : Int, Has g f 145 v n)) (Exists.intro (1) p145_81)
    (consAll (x := 273) (p := (fun v : Nat => ∃ n : Int, Has g f 145 v n)) (Exists.intro (-1) p145_273)
    (consAll (x := 152) (p := (fun v : Nat => ∃ n : Int, Has g f 145 v n)) (Exists.intro (0) p145_152)
    (consAll (x := 131) (p := (fun v : Nat => ∃ n : Int, Has g f 145 v n)) (Exists.intro (0) p145_131)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 145 v n)))))))))),
    (consAll (x := (131,133,161)) (p := (fun e : Nat × Nat × Nat => circuit f 145 e.1 e.2.1 e.2.2 = g)) (makeTurn p145_131 p131_133 p133_161 p161_145 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 145 e.1 e.2.1 e.2.2 = g))))⟩
  have g146 : GoodAt f g 146 :=
    ⟨(consAll (x := 145) (p := (fun v : Nat => ∃ n : Int, Has g f 146 v n)) (Exists.intro (0) p146_145)
    (consAll (x := 148) (p := (fun v : Nat => ∃ n : Int, Has g f 146 v n)) (Exists.intro (0) p146_148)
    (consAll (x := 138) (p := (fun v : Nat => ∃ n : Int, Has g f 146 v n)) (Exists.intro (0) p146_138)
    (consAll (x := 162) (p := (fun v : Nat => ∃ n : Int, Has g f 146 v n)) (Exists.intro (-1) p146_162)
    (consAll (x := 82) (p := (fun v : Nat => ∃ n : Int, Has g f 146 v n)) (Exists.intro (0) p146_82)
    (consAll (x := 274) (p := (fun v : Nat => ∃ n : Int, Has g f 146 v n)) (Exists.intro (-1) p146_274)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 146 v n))))))))),
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 146 e.1 e.2.1 e.2.2 = g)))⟩
  have g148 : GoodAt f g 148 :=
    ⟨(consAll (x := 146) (p := (fun v : Nat => ∃ n : Int, Has g f 148 v n)) (Exists.intro (0) p148_146)
    (consAll (x := 140) (p := (fun v : Nat => ∃ n : Int, Has g f 148 v n)) (Exists.intro (0) p148_140)
    (consAll (x := 164) (p := (fun v : Nat => ∃ n : Int, Has g f 148 v n)) (Exists.intro (0) p148_164)
    (consAll (x := 84) (p := (fun v : Nat => ∃ n : Int, Has g f 148 v n)) (Exists.intro (0) p148_84)
    (consAll (x := 276) (p := (fun v : Nat => ∃ n : Int, Has g f 148 v n)) (Exists.intro (0) p148_276)
    (consAll (x := 134) (p := (fun v : Nat => ∃ n : Int, Has g f 148 v n)) (Exists.intro (-1) p148_134)
    (consAll (x := 176) (p := (fun v : Nat => ∃ n : Int, Has g f 148 v n)) (Exists.intro (0) p148_176)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 148 v n)))))))))),
    (consAll (x := (140,133,134)) (p := (fun e : Nat × Nat × Nat => circuit f 148 e.1 e.2.1 e.2.2 = g)) (makeTurn p148_140 p140_133 p133_134 p134_148 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 148 e.1 e.2.1 e.2.2 = g))))⟩
  have g152 : GoodAt f g 152 :=
    ⟨(consAll (x := 168) (p := (fun v : Nat => ∃ n : Int, Has g f 152 v n)) (Exists.intro (-1) p152_168)
    (consAll (x := 88) (p := (fun v : Nat => ∃ n : Int, Has g f 152 v n)) (Exists.intro (1) p152_88)
    (consAll (x := 280) (p := (fun v : Nat => ∃ n : Int, Has g f 152 v n)) (Exists.intro (-1) p152_280)
    (consAll (x := 145) (p := (fun v : Nat => ∃ n : Int, Has g f 152 v n)) (Exists.intro (0) p152_145)
    (consAll (x := 138) (p := (fun v : Nat => ∃ n : Int, Has g f 152 v n)) (Exists.intro (0) p152_138)
    (consAll (x := 208) (p := (fun v : Nat => ∃ n : Int, Has g f 152 v n)) (Exists.intro (0) p152_208)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 152 v n))))))))),
    (consAll (x := (138,140,168)) (p := (fun e : Nat × Nat × Nat => circuit f 152 e.1 e.2.1 e.2.2 = g)) (makeTurn p152_138 p138_140 p140_168 p168_152 rfl)
    (consAll (x := (208,200,88)) (p := (fun e : Nat × Nat × Nat => circuit f 152 e.1 e.2.1 e.2.2 = g)) (makeTurn p152_208 p208_200 p200_88 p88_152 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 152 e.1 e.2.1 e.2.2 = g)))))⟩
  have g161 : GoodAt f g 161 :=
    ⟨(consAll (x := 162) (p := (fun v : Nat => ∃ n : Int, Has g f 161 v n)) (Exists.intro (0) p161_162)
    (consAll (x := 145) (p := (fun v : Nat => ∃ n : Int, Has g f 161 v n)) (Exists.intro (1) p161_145)
    (consAll (x := 97) (p := (fun v : Nat => ∃ n : Int, Has g f 161 v n)) (Exists.intro (1) p161_97)
    (consAll (x := 289) (p := (fun v : Nat => ∃ n : Int, Has g f 161 v n)) (Exists.intro (0) p161_289)
    (consAll (x := 168) (p := (fun v : Nat => ∃ n : Int, Has g f 161 v n)) (Exists.intro (0) p161_168)
    (consAll (x := 133) (p := (fun v : Nat => ∃ n : Int, Has g f 161 v n)) (Exists.intro (0) p161_133)
    (consAll (x := 49) (p := (fun v : Nat => ∃ n : Int, Has g f 161 v n)) (Exists.intro (0) p161_49)
    (consAll (x := 385) (p := (fun v : Nat => ∃ n : Int, Has g f 161 v n)) (Exists.intro (0) p161_385)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 161 v n))))))))))),
    (consAll (x := (162,176,168)) (p := (fun e : Nat × Nat × Nat => circuit f 161 e.1 e.2.1 e.2.2 = g)) (makeTurn p161_162 p162_176 p176_168 p168_161 rfl)
    (consAll (x := (145,131,133)) (p := (fun e : Nat × Nat × Nat => circuit f 161 e.1 e.2.1 e.2.2 = g)) (makeTurn p161_145 p145_131 p131_133 p133_161 rfl)
    (consAll (x := (97,41,49)) (p := (fun e : Nat × Nat × Nat => circuit f 161 e.1 e.2.1 e.2.2 = g)) (makeTurn p161_97 p97_41 p41_49 p49_161 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 161 e.1 e.2.1 e.2.2 = g))))))⟩
  have g162 : GoodAt f g 162 :=
    ⟨(consAll (x := 161) (p := (fun v : Nat => ∃ n : Int, Has g f 162 v n)) (Exists.intro (0) p162_161)
    (consAll (x := 164) (p := (fun v : Nat => ∃ n : Int, Has g f 162 v n)) (Exists.intro (1) p162_164)
    (consAll (x := 146) (p := (fun v : Nat => ∃ n : Int, Has g f 162 v n)) (Exists.intro (1) p162_146)
    (consAll (x := 98) (p := (fun v : Nat => ∃ n : Int, Has g f 162 v n)) (Exists.intro (1) p162_98)
    (consAll (x := 290) (p := (fun v : Nat => ∃ n : Int, Has g f 162 v n)) (Exists.intro (0) p162_290)
    (consAll (x := 176) (p := (fun v : Nat => ∃ n : Int, Has g f 162 v n)) (Exists.intro (1) p162_176)
    (consAll (x := 134) (p := (fun v : Nat => ∃ n : Int, Has g f 162 v n)) (Exists.intro (0) p162_134)
    (consAll (x := 50) (p := (fun v : Nat => ∃ n : Int, Has g f 162 v n)) (Exists.intro (0) p162_50)
    (consAll (x := 386) (p := (fun v : Nat => ∃ n : Int, Has g f 162 v n)) (Exists.intro (0) p162_386)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 162 v n)))))))))))),
    (consAll (x := (176,168,161)) (p := (fun e : Nat × Nat × Nat => circuit f 162 e.1 e.2.1 e.2.2 = g)) (makeTurn p162_176 p176_168 p168_161 p161_162 rfl)
    (consAll (x := (98,42,50)) (p := (fun e : Nat × Nat × Nat => circuit f 162 e.1 e.2.1 e.2.2 = g)) (makeTurn p162_98 p98_42 p42_50 p50_162 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 162 e.1 e.2.1 e.2.2 = g)))))⟩
  have g164 : GoodAt f g 164 :=
    ⟨(consAll (x := 162) (p := (fun v : Nat => ∃ n : Int, Has g f 164 v n)) (Exists.intro (-1) p164_162)
    (consAll (x := 148) (p := (fun v : Nat => ∃ n : Int, Has g f 164 v n)) (Exists.intro (0) p164_148)
    (consAll (x := 100) (p := (fun v : Nat => ∃ n : Int, Has g f 164 v n)) (Exists.intro (0) p164_100)
    (consAll (x := 292) (p := (fun v : Nat => ∃ n : Int, Has g f 164 v n)) (Exists.intro (0) p164_292)
    (consAll (x := 52) (p := (fun v : Nat => ∃ n : Int, Has g f 164 v n)) (Exists.intro (-1) p164_52)
    (consAll (x := 388) (p := (fun v : Nat => ∃ n : Int, Has g f 164 v n)) (Exists.intro (0) p164_388)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 164 v n))))))))),
    (consAll (x := (100,44,52)) (p := (fun e : Nat × Nat × Nat => circuit f 164 e.1 e.2.1 e.2.2 = g)) (makeTurn p164_100 p100_44 p44_52 p52_164 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 164 e.1 e.2.1 e.2.2 = g))))⟩
  have g168 : GoodAt f g 168 :=
    ⟨(consAll (x := 176) (p := (fun v : Nat => ∃ n : Int, Has g f 168 v n)) (Exists.intro (0) p168_176)
    (consAll (x := 152) (p := (fun v : Nat => ∃ n : Int, Has g f 168 v n)) (Exists.intro (1) p168_152)
    (consAll (x := 104) (p := (fun v : Nat => ∃ n : Int, Has g f 168 v n)) (Exists.intro (1) p168_104)
    (consAll (x := 296) (p := (fun v : Nat => ∃ n : Int, Has g f 168 v n)) (Exists.intro (0) p168_296)
    (consAll (x := 161) (p := (fun v : Nat => ∃ n : Int, Has g f 168 v n)) (Exists.intro (0) p168_161)
    (consAll (x := 140) (p := (fun v : Nat => ∃ n : Int, Has g f 168 v n)) (Exists.intro (0) p168_140)
    (consAll (x := 224) (p := (fun v : Nat => ∃ n : Int, Has g f 168 v n)) (Exists.intro (0) p168_224)
    (consAll (x := 56) (p := (fun v : Nat => ∃ n : Int, Has g f 168 v n)) (Exists.intro (0) p168_56)
    (consAll (x := 392) (p := (fun v : Nat => ∃ n : Int, Has g f 168 v n)) (Exists.intro (0) p168_392)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 168 v n)))))))))))),
    (consAll (x := (161,162,176)) (p := (fun e : Nat × Nat × Nat => circuit f 168 e.1 e.2.1 e.2.2 = g)) (makeTurn p168_161 p161_162 p162_176 p176_168 rfl)
    (consAll (x := (152,138,140)) (p := (fun e : Nat × Nat × Nat => circuit f 168 e.1 e.2.1 e.2.2 = g)) (makeTurn p168_152 p152_138 p138_140 p140_168 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 168 e.1 e.2.1 e.2.2 = g)))))⟩
  have g176 : GoodAt f g 176 :=
    ⟨(consAll (x := 168) (p := (fun v : Nat => ∃ n : Int, Has g f 176 v n)) (Exists.intro (0) p176_168)
    (consAll (x := 112) (p := (fun v : Nat => ∃ n : Int, Has g f 176 v n)) (Exists.intro (0) p176_112)
    (consAll (x := 304) (p := (fun v : Nat => ∃ n : Int, Has g f 176 v n)) (Exists.intro (0) p176_304)
    (consAll (x := 162) (p := (fun v : Nat => ∃ n : Int, Has g f 176 v n)) (Exists.intro (-1) p176_162)
    (consAll (x := 148) (p := (fun v : Nat => ∃ n : Int, Has g f 176 v n)) (Exists.intro (0) p176_148)
    (consAll (x := 400) (p := (fun v : Nat => ∃ n : Int, Has g f 176 v n)) (Exists.intro (0) p176_400)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 176 v n))))))))),
    (consAll (x := (168,161,162)) (p := (fun e : Nat × Nat × Nat => circuit f 176 e.1 e.2.1 e.2.2 = g)) (makeTurn p176_168 p168_161 p161_162 p162_176 rfl)
    (consAll (x := (304,416,400)) (p := (fun e : Nat × Nat × Nat => circuit f 176 e.1 e.2.1 e.2.2 = g)) (makeTurn p176_304 p304_416 p416_400 p400_176 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 176 e.1 e.2.1 e.2.2 = g)))))⟩
  have g193 : GoodAt f g 193 :=
    ⟨(consAll (x := 194) (p := (fun v : Nat => ∃ n : Int, Has g f 193 v n)) (Exists.intro (-1) p193_194)
    (consAll (x := 321) (p := (fun v : Nat => ∃ n : Int, Has g f 193 v n)) (Exists.intro (-2) p193_321)
    (consAll (x := 200) (p := (fun v : Nat => ∃ n : Int, Has g f 193 v n)) (Exists.intro (0) p193_200)
    (consAll (x := 137) (p := (fun v : Nat => ∃ n : Int, Has g f 193 v n)) (Exists.intro (0) p193_137)
    (consAll (x := 81) (p := (fun v : Nat => ∃ n : Int, Has g f 193 v n)) (Exists.intro (0) p193_81)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 193 v n)))))))),
    (consAll (x := (194,208,200)) (p := (fun e : Nat × Nat × Nat => circuit f 193 e.1 e.2.1 e.2.2 = g)) (makeTurn p193_194 p194_208 p208_200 p200_193 rfl)
    (consAll (x := (81,97,321)) (p := (fun e : Nat × Nat × Nat => circuit f 193 e.1 e.2.1 e.2.2 = g)) (makeTurn p193_81 p81_97 p97_321 p321_193 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 193 e.1 e.2.1 e.2.2 = g)))))⟩
  have g194 : GoodAt f g 194 :=
    ⟨(consAll (x := 193) (p := (fun v : Nat => ∃ n : Int, Has g f 194 v n)) (Exists.intro (1) p194_193)
    (consAll (x := 196) (p := (fun v : Nat => ∃ n : Int, Has g f 194 v n)) (Exists.intro (0) p194_196)
    (consAll (x := 322) (p := (fun v : Nat => ∃ n : Int, Has g f 194 v n)) (Exists.intro (-1) p194_322)
    (consAll (x := 208) (p := (fun v : Nat => ∃ n : Int, Has g f 194 v n)) (Exists.intro (0) p194_208)
    (consAll (x := 138) (p := (fun v : Nat => ∃ n : Int, Has g f 194 v n)) (Exists.intro (0) p194_138)
    (consAll (x := 82) (p := (fun v : Nat => ∃ n : Int, Has g f 194 v n)) (Exists.intro (0) p194_82)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 194 v n))))))))),
    (consAll (x := (208,200,193)) (p := (fun e : Nat × Nat × Nat => circuit f 194 e.1 e.2.1 e.2.2 = g)) (makeTurn p194_208 p208_200 p200_193 p193_194 rfl)
    (consAll (x := (196,224,208)) (p := (fun e : Nat × Nat × Nat => circuit f 194 e.1 e.2.1 e.2.2 = g)) (makeTurn p194_196 p196_224 p224_208 p208_194 rfl)
    (consAll (x := (82,98,322)) (p := (fun e : Nat × Nat × Nat => circuit f 194 e.1 e.2.1 e.2.2 = g)) (makeTurn p194_82 p82_98 p98_322 p322_194 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 194 e.1 e.2.1 e.2.2 = g))))))⟩
  have g196 : GoodAt f g 196 :=
    ⟨(consAll (x := 194) (p := (fun v : Nat => ∃ n : Int, Has g f 196 v n)) (Exists.intro (0) p196_194)
    (consAll (x := 324) (p := (fun v : Nat => ∃ n : Int, Has g f 196 v n)) (Exists.intro (-1) p196_324)
    (consAll (x := 224) (p := (fun v : Nat => ∃ n : Int, Has g f 196 v n)) (Exists.intro (0) p196_224)
    (consAll (x := 140) (p := (fun v : Nat => ∃ n : Int, Has g f 196 v n)) (Exists.intro (0) p196_140)
    (consAll (x := 84) (p := (fun v : Nat => ∃ n : Int, Has g f 196 v n)) (Exists.intro (0) p196_84)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 196 v n)))))))),
    (consAll (x := (224,208,194)) (p := (fun e : Nat × Nat × Nat => circuit f 196 e.1 e.2.1 e.2.2 = g)) (makeTurn p196_224 p224_208 p208_194 p194_196 rfl)
    (consAll (x := (84,100,324)) (p := (fun e : Nat × Nat × Nat => circuit f 196 e.1 e.2.1 e.2.2 = g)) (makeTurn p196_84 p84_100 p100_324 p324_196 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 196 e.1 e.2.1 e.2.2 = g)))))⟩
  have g200 : GoodAt f g 200 :=
    ⟨(consAll (x := 208) (p := (fun v : Nat => ∃ n : Int, Has g f 200 v n)) (Exists.intro (-2) p200_208)
    (consAll (x := 328) (p := (fun v : Nat => ∃ n : Int, Has g f 200 v n)) (Exists.intro (-2) p200_328)
    (consAll (x := 193) (p := (fun v : Nat => ∃ n : Int, Has g f 200 v n)) (Exists.intro (0) p200_193)
    (consAll (x := 88) (p := (fun v : Nat => ∃ n : Int, Has g f 200 v n)) (Exists.intro (0) p200_88)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 200 v n))))))),
    (consAll (x := (193,194,208)) (p := (fun e : Nat × Nat × Nat => circuit f 200 e.1 e.2.1 e.2.2 = g)) (makeTurn p200_193 p193_194 p194_208 p208_200 rfl)
    (consAll (x := (88,152,208)) (p := (fun e : Nat × Nat × Nat => circuit f 200 e.1 e.2.1 e.2.2 = g)) (makeTurn p200_88 p88_152 p152_208 p208_200 rfl)
    (consAll (x := (88,104,328)) (p := (fun e : Nat × Nat × Nat => circuit f 200 e.1 e.2.1 e.2.2 = g)) (makeTurn p200_88 p88_104 p104_328 p328_200 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 200 e.1 e.2.1 e.2.2 = g))))))⟩
  have g208 : GoodAt f g 208 :=
    ⟨(consAll (x := 200) (p := (fun v : Nat => ∃ n : Int, Has g f 208 v n)) (Exists.intro (2) p208_200)
    (consAll (x := 224) (p := (fun v : Nat => ∃ n : Int, Has g f 208 v n)) (Exists.intro (-1) p208_224)
    (consAll (x := 336) (p := (fun v : Nat => ∃ n : Int, Has g f 208 v n)) (Exists.intro (-1) p208_336)
    (consAll (x := 194) (p := (fun v : Nat => ∃ n : Int, Has g f 208 v n)) (Exists.intro (0) p208_194)
    (consAll (x := 152) (p := (fun v : Nat => ∃ n : Int, Has g f 208 v n)) (Exists.intro (0) p208_152)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 208 v n)))))))),
    (consAll (x := (200,193,194)) (p := (fun e : Nat × Nat × Nat => circuit f 208 e.1 e.2.1 e.2.2 = g)) (makeTurn p208_200 p200_193 p193_194 p194_208 rfl)
    (consAll (x := (194,196,224)) (p := (fun e : Nat × Nat × Nat => circuit f 208 e.1 e.2.1 e.2.2 = g)) (makeTurn p208_194 p194_196 p196_224 p224_208 rfl)
    (consAll (x := (200,88,152)) (p := (fun e : Nat × Nat × Nat => circuit f 208 e.1 e.2.1 e.2.2 = g)) (makeTurn p208_200 p200_88 p88_152 p152_208 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 208 e.1 e.2.1 e.2.2 = g))))))⟩
  have g224 : GoodAt f g 224 :=
    ⟨(consAll (x := 208) (p := (fun v : Nat => ∃ n : Int, Has g f 224 v n)) (Exists.intro (1) p224_208)
    (consAll (x := 352) (p := (fun v : Nat => ∃ n : Int, Has g f 224 v n)) (Exists.intro (0) p224_352)
    (consAll (x := 196) (p := (fun v : Nat => ∃ n : Int, Has g f 224 v n)) (Exists.intro (0) p224_196)
    (consAll (x := 168) (p := (fun v : Nat => ∃ n : Int, Has g f 224 v n)) (Exists.intro (0) p224_168)
    (consAll (x := 112) (p := (fun v : Nat => ∃ n : Int, Has g f 224 v n)) (Exists.intro (0) p224_112)
    (consAll (x := 448) (p := (fun v : Nat => ∃ n : Int, Has g f 224 v n)) (Exists.intro (0) p224_448)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 224 v n))))))))),
    (consAll (x := (208,194,196)) (p := (fun e : Nat × Nat × Nat => circuit f 224 e.1 e.2.1 e.2.2 = g)) (makeTurn p224_208 p208_194 p194_196 p196_224 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 224 e.1 e.2.1 e.2.2 = g))))⟩
  have g259 : GoodAt f g 259 :=
    ⟨(consAll (x := 261) (p := (fun v : Nat => ∃ n : Int, Has g f 259 v n)) (Exists.intro (0) p259_261)
    (consAll (x := 131) (p := (fun v : Nat => ∃ n : Int, Has g f 259 v n)) (Exists.intro (1) p259_131)
    (consAll (x := 266) (p := (fun v : Nat => ∃ n : Int, Has g f 259 v n)) (Exists.intro (0) p259_266)
    (consAll (x := 273) (p := (fun v : Nat => ∃ n : Int, Has g f 259 v n)) (Exists.intro (0) p259_273)
    (consAll (x := 35) (p := (fun v : Nat => ∃ n : Int, Has g f 259 v n)) (Exists.intro (0) p259_35)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 259 v n)))))))),
    (consAll (x := (261,289,273)) (p := (fun e : Nat × Nat × Nat => circuit f 259 e.1 e.2.1 e.2.2 = g)) (makeTurn p259_261 p261_289 p289_273 p273_259 rfl)
    (consAll (x := (131,19,35)) (p := (fun e : Nat × Nat × Nat => circuit f 259 e.1 e.2.1 e.2.2 = g)) (makeTurn p259_131 p131_19 p19_35 p35_259 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 259 e.1 e.2.1 e.2.2 = g)))))⟩
  have g261 : GoodAt f g 261 :=
    ⟨(consAll (x := 262) (p := (fun v : Nat => ∃ n : Int, Has g f 261 v n)) (Exists.intro (0) p261_262)
    (consAll (x := 259) (p := (fun v : Nat => ∃ n : Int, Has g f 261 v n)) (Exists.intro (0) p261_259)
    (consAll (x := 133) (p := (fun v : Nat => ∃ n : Int, Has g f 261 v n)) (Exists.intro (1) p261_133)
    (consAll (x := 268) (p := (fun v : Nat => ∃ n : Int, Has g f 261 v n)) (Exists.intro (0) p261_268)
    (consAll (x := 289) (p := (fun v : Nat => ∃ n : Int, Has g f 261 v n)) (Exists.intro (1) p261_289)
    (consAll (x := 37) (p := (fun v : Nat => ∃ n : Int, Has g f 261 v n)) (Exists.intro (0) p261_37)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 261 v n))))))))),
    (consAll (x := (262,276,268)) (p := (fun e : Nat × Nat × Nat => circuit f 261 e.1 e.2.1 e.2.2 = g)) (makeTurn p261_262 p262_276 p276_268 p268_261 rfl)
    (consAll (x := (289,273,259)) (p := (fun e : Nat × Nat × Nat => circuit f 261 e.1 e.2.1 e.2.2 = g)) (makeTurn p261_289 p289_273 p273_259 p259_261 rfl)
    (consAll (x := (133,21,37)) (p := (fun e : Nat × Nat × Nat => circuit f 261 e.1 e.2.1 e.2.2 = g)) (makeTurn p261_133 p133_21 p21_37 p37_261 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 261 e.1 e.2.1 e.2.2 = g))))))⟩
  have g262 : GoodAt f g 262 :=
    ⟨(consAll (x := 261) (p := (fun v : Nat => ∃ n : Int, Has g f 262 v n)) (Exists.intro (0) p262_261)
    (consAll (x := 134) (p := (fun v : Nat => ∃ n : Int, Has g f 262 v n)) (Exists.intro (1) p262_134)
    (consAll (x := 276) (p := (fun v : Nat => ∃ n : Int, Has g f 262 v n)) (Exists.intro (2) p262_276)
    (consAll (x := 290) (p := (fun v : Nat => ∃ n : Int, Has g f 262 v n)) (Exists.intro (1) p262_290)
    (consAll (x := 38) (p := (fun v : Nat => ∃ n : Int, Has g f 262 v n)) (Exists.intro (0) p262_38)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 262 v n)))))))),
    (consAll (x := (276,268,261)) (p := (fun e : Nat × Nat × Nat => circuit f 262 e.1 e.2.1 e.2.2 = g)) (makeTurn p262_276 p276_268 p268_261 p261_262 rfl)
    (consAll (x := (134,22,38)) (p := (fun e : Nat × Nat × Nat => circuit f 262 e.1 e.2.1 e.2.2 = g)) (makeTurn p262_134 p134_22 p22_38 p38_262 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 262 e.1 e.2.1 e.2.2 = g)))))⟩
  have g265 : GoodAt f g 265 :=
    ⟨(consAll (x := 266) (p := (fun v : Nat => ∃ n : Int, Has g f 265 v n)) (Exists.intro (0) p265_266)
    (consAll (x := 273) (p := (fun v : Nat => ∃ n : Int, Has g f 265 v n)) (Exists.intro (0) p265_273)
    (consAll (x := 137) (p := (fun v : Nat => ∃ n : Int, Has g f 265 v n)) (Exists.intro (2) p265_137)
    (consAll (x := 321) (p := (fun v : Nat => ∃ n : Int, Has g f 265 v n)) (Exists.intro (0) p265_321)
    (consAll (x := 41) (p := (fun v : Nat => ∃ n : Int, Has g f 265 v n)) (Exists.intro (0) p265_41)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 265 v n)))))))),
    (consAll (x := (273,385,321)) (p := (fun e : Nat × Nat × Nat => circuit f 265 e.1 e.2.1 e.2.2 = g)) (makeTurn p265_273 p273_385 p385_321 p321_265 rfl)
    (consAll (x := (137,25,41)) (p := (fun e : Nat × Nat × Nat => circuit f 265 e.1 e.2.1 e.2.2 = g)) (makeTurn p265_137 p137_25 p25_41 p41_265 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 265 e.1 e.2.1 e.2.2 = g)))))⟩
  have g266 : GoodAt f g 266 :=
    ⟨(consAll (x := 265) (p := (fun v : Nat => ∃ n : Int, Has g f 266 v n)) (Exists.intro (0) p266_265)
    (consAll (x := 268) (p := (fun v : Nat => ∃ n : Int, Has g f 266 v n)) (Exists.intro (0) p266_268)
    (consAll (x := 274) (p := (fun v : Nat => ∃ n : Int, Has g f 266 v n)) (Exists.intro (0) p266_274)
    (consAll (x := 138) (p := (fun v : Nat => ∃ n : Int, Has g f 266 v n)) (Exists.intro (1) p266_138)
    (consAll (x := 259) (p := (fun v : Nat => ∃ n : Int, Has g f 266 v n)) (Exists.intro (0) p266_259)
    (consAll (x := 280) (p := (fun v : Nat => ∃ n : Int, Has g f 266 v n)) (Exists.intro (0) p266_280)
    (consAll (x := 322) (p := (fun v : Nat => ∃ n : Int, Has g f 266 v n)) (Exists.intro (0) p266_322)
    (consAll (x := 42) (p := (fun v : Nat => ∃ n : Int, Has g f 266 v n)) (Exists.intro (0) p266_42)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 266 v n))))))))))),
    (consAll (x := (268,296,280)) (p := (fun e : Nat × Nat × Nat => circuit f 266 e.1 e.2.1 e.2.2 = g)) (makeTurn p266_268 p268_296 p296_280 p280_266 rfl)
    (consAll (x := (274,386,322)) (p := (fun e : Nat × Nat × Nat => circuit f 266 e.1 e.2.1 e.2.2 = g)) (makeTurn p266_274 p274_386 p386_322 p322_266 rfl)
    (consAll (x := (138,26,42)) (p := (fun e : Nat × Nat × Nat => circuit f 266 e.1 e.2.1 e.2.2 = g)) (makeTurn p266_138 p138_26 p26_42 p42_266 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 266 e.1 e.2.1 e.2.2 = g))))))⟩
  have g268 : GoodAt f g 268 :=
    ⟨(consAll (x := 266) (p := (fun v : Nat => ∃ n : Int, Has g f 268 v n)) (Exists.intro (0) p268_266)
    (consAll (x := 276) (p := (fun v : Nat => ∃ n : Int, Has g f 268 v n)) (Exists.intro (1) p268_276)
    (consAll (x := 140) (p := (fun v : Nat => ∃ n : Int, Has g f 268 v n)) (Exists.intro (1) p268_140)
    (consAll (x := 261) (p := (fun v : Nat => ∃ n : Int, Has g f 268 v n)) (Exists.intro (0) p268_261)
    (consAll (x := 296) (p := (fun v : Nat => ∃ n : Int, Has g f 268 v n)) (Exists.intro (1) p268_296)
    (consAll (x := 324) (p := (fun v : Nat => ∃ n : Int, Has g f 268 v n)) (Exists.intro (0) p268_324)
    (consAll (x := 44) (p := (fun v : Nat => ∃ n : Int, Has g f 268 v n)) (Exists.intro (0) p268_44)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 268 v n)))))))))),
    (consAll (x := (261,262,276)) (p := (fun e : Nat × Nat × Nat => circuit f 268 e.1 e.2.1 e.2.2 = g)) (makeTurn p268_261 p261_262 p262_276 p276_268 rfl)
    (consAll (x := (296,280,266)) (p := (fun e : Nat × Nat × Nat => circuit f 268 e.1 e.2.1 e.2.2 = g)) (makeTurn p268_296 p296_280 p280_266 p266_268 rfl)
    (consAll (x := (276,388,324)) (p := (fun e : Nat × Nat × Nat => circuit f 268 e.1 e.2.1 e.2.2 = g)) (makeTurn p268_276 p276_388 p388_324 p324_268 rfl)
    (consAll (x := (140,28,44)) (p := (fun e : Nat × Nat × Nat => circuit f 268 e.1 e.2.1 e.2.2 = g)) (makeTurn p268_140 p140_28 p28_44 p44_268 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 268 e.1 e.2.1 e.2.2 = g)))))))⟩
  have g273 : GoodAt f g 273 :=
    ⟨(consAll (x := 274) (p := (fun v : Nat => ∃ n : Int, Has g f 273 v n)) (Exists.intro (0) p273_274)
    (consAll (x := 265) (p := (fun v : Nat => ∃ n : Int, Has g f 273 v n)) (Exists.intro (0) p273_265)
    (consAll (x := 289) (p := (fun v : Nat => ∃ n : Int, Has g f 273 v n)) (Exists.intro (0) p273_289)
    (consAll (x := 145) (p := (fun v : Nat => ∃ n : Int, Has g f 273 v n)) (Exists.intro (1) p273_145)
    (consAll (x := 280) (p := (fun v : Nat => ∃ n : Int, Has g f 273 v n)) (Exists.intro (0) p273_280)
    (consAll (x := 259) (p := (fun v : Nat => ∃ n : Int, Has g f 273 v n)) (Exists.intro (0) p273_259)
    (consAll (x := 385) (p := (fun v : Nat => ∃ n : Int, Has g f 273 v n)) (Exists.intro (0) p273_385)
    (consAll (x := 49) (p := (fun v : Nat => ∃ n : Int, Has g f 273 v n)) (Exists.intro (0) p273_49)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 273 v n))))))))))),
    (consAll (x := (259,261,289)) (p := (fun e : Nat × Nat × Nat => circuit f 273 e.1 e.2.1 e.2.2 = g)) (makeTurn p273_259 p259_261 p261_289 p289_273 rfl)
    (consAll (x := (385,321,265)) (p := (fun e : Nat × Nat × Nat => circuit f 273 e.1 e.2.1 e.2.2 = g)) (makeTurn p273_385 p385_321 p321_265 p265_273 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 273 e.1 e.2.1 e.2.2 = g)))))⟩
  have g274 : GoodAt f g 274 :=
    ⟨(consAll (x := 273) (p := (fun v : Nat => ∃ n : Int, Has g f 274 v n)) (Exists.intro (0) p274_273)
    (consAll (x := 276) (p := (fun v : Nat => ∃ n : Int, Has g f 274 v n)) (Exists.intro (1) p274_276)
    (consAll (x := 266) (p := (fun v : Nat => ∃ n : Int, Has g f 274 v n)) (Exists.intro (0) p274_266)
    (consAll (x := 290) (p := (fun v : Nat => ∃ n : Int, Has g f 274 v n)) (Exists.intro (0) p274_290)
    (consAll (x := 146) (p := (fun v : Nat => ∃ n : Int, Has g f 274 v n)) (Exists.intro (1) p274_146)
    (consAll (x := 386) (p := (fun v : Nat => ∃ n : Int, Has g f 274 v n)) (Exists.intro (0) p274_386)
    (consAll (x := 50) (p := (fun v : Nat => ∃ n : Int, Has g f 274 v n)) (Exists.intro (0) p274_50)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 274 v n)))))))))),
    (consAll (x := (386,322,266)) (p := (fun e : Nat × Nat × Nat => circuit f 274 e.1 e.2.1 e.2.2 = g)) (makeTurn p274_386 p386_322 p322_266 p266_274 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 274 e.1 e.2.1 e.2.2 = g))))⟩
  have g276 : GoodAt f g 276 :=
    ⟨(consAll (x := 274) (p := (fun v : Nat => ∃ n : Int, Has g f 276 v n)) (Exists.intro (-1) p276_274)
    (consAll (x := 268) (p := (fun v : Nat => ∃ n : Int, Has g f 276 v n)) (Exists.intro (-1) p276_268)
    (consAll (x := 292) (p := (fun v : Nat => ∃ n : Int, Has g f 276 v n)) (Exists.intro (0) p276_292)
    (consAll (x := 148) (p := (fun v : Nat => ∃ n : Int, Has g f 276 v n)) (Exists.intro (0) p276_148)
    (consAll (x := 262) (p := (fun v : Nat => ∃ n : Int, Has g f 276 v n)) (Exists.intro (-2) p276_262)
    (consAll (x := 304) (p := (fun v : Nat => ∃ n : Int, Has g f 276 v n)) (Exists.intro (0) p276_304)
    (consAll (x := 388) (p := (fun v : Nat => ∃ n : Int, Has g f 276 v n)) (Exists.intro (0) p276_388)
    (consAll (x := 52) (p := (fun v : Nat => ∃ n : Int, Has g f 276 v n)) (Exists.intro (-1) p276_52)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 276 v n))))))))))),
    (consAll (x := (268,261,262)) (p := (fun e : Nat × Nat × Nat => circuit f 276 e.1 e.2.1 e.2.2 = g)) (makeTurn p276_268 p268_261 p261_262 p262_276 rfl)
    (consAll (x := (388,324,268)) (p := (fun e : Nat × Nat × Nat => circuit f 276 e.1 e.2.1 e.2.2 = g)) (makeTurn p276_388 p388_324 p324_268 p268_276 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 276 e.1 e.2.1 e.2.2 = g)))))⟩
  have g280 : GoodAt f g 280 :=
    ⟨(consAll (x := 296) (p := (fun v : Nat => ∃ n : Int, Has g f 280 v n)) (Exists.intro (0) p280_296)
    (consAll (x := 152) (p := (fun v : Nat => ∃ n : Int, Has g f 280 v n)) (Exists.intro (1) p280_152)
    (consAll (x := 273) (p := (fun v : Nat => ∃ n : Int, Has g f 280 v n)) (Exists.intro (0) p280_273)
    (consAll (x := 266) (p := (fun v : Nat => ∃ n : Int, Has g f 280 v n)) (Exists.intro (0) p280_266)
    (consAll (x := 336) (p := (fun v : Nat => ∃ n : Int, Has g f 280 v n)) (Exists.intro (0) p280_336)
    (consAll (x := 392) (p := (fun v : Nat => ∃ n : Int, Has g f 280 v n)) (Exists.intro (0) p280_392)
    (consAll (x := 56) (p := (fun v : Nat => ∃ n : Int, Has g f 280 v n)) (Exists.intro (0) p280_56)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 280 v n)))))))))),
    (consAll (x := (266,268,296)) (p := (fun e : Nat × Nat × Nat => circuit f 280 e.1 e.2.1 e.2.2 = g)) (makeTurn p280_266 p266_268 p268_296 p296_280 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 280 e.1 e.2.1 e.2.2 = g))))⟩
  have g289 : GoodAt f g 289 :=
    ⟨(consAll (x := 290) (p := (fun v : Nat => ∃ n : Int, Has g f 289 v n)) (Exists.intro (0) p289_290)
    (consAll (x := 273) (p := (fun v : Nat => ∃ n : Int, Has g f 289 v n)) (Exists.intro (0) p289_273)
    (consAll (x := 161) (p := (fun v : Nat => ∃ n : Int, Has g f 289 v n)) (Exists.intro (0) p289_161)
    (consAll (x := 296) (p := (fun v : Nat => ∃ n : Int, Has g f 289 v n)) (Exists.intro (0) p289_296)
    (consAll (x := 261) (p := (fun v : Nat => ∃ n : Int, Has g f 289 v n)) (Exists.intro (-1) p289_261)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 289 v n)))))))),
    (consAll (x := (290,304,296)) (p := (fun e : Nat × Nat × Nat => circuit f 289 e.1 e.2.1 e.2.2 = g)) (makeTurn p289_290 p290_304 p304_296 p296_289 rfl)
    (consAll (x := (273,259,261)) (p := (fun e : Nat × Nat × Nat => circuit f 289 e.1 e.2.1 e.2.2 = g)) (makeTurn p289_273 p273_259 p259_261 p261_289 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 289 e.1 e.2.1 e.2.2 = g)))))⟩
  have g290 : GoodAt f g 290 :=
    ⟨(consAll (x := 289) (p := (fun v : Nat => ∃ n : Int, Has g f 290 v n)) (Exists.intro (0) p290_289)
    (consAll (x := 292) (p := (fun v : Nat => ∃ n : Int, Has g f 290 v n)) (Exists.intro (1) p290_292)
    (consAll (x := 274) (p := (fun v : Nat => ∃ n : Int, Has g f 290 v n)) (Exists.intro (0) p290_274)
    (consAll (x := 162) (p := (fun v : Nat => ∃ n : Int, Has g f 290 v n)) (Exists.intro (0) p290_162)
    (consAll (x := 304) (p := (fun v : Nat => ∃ n : Int, Has g f 290 v n)) (Exists.intro (1) p290_304)
    (consAll (x := 262) (p := (fun v : Nat => ∃ n : Int, Has g f 290 v n)) (Exists.intro (-1) p290_262)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 290 v n))))))))),
    (consAll (x := (304,296,289)) (p := (fun e : Nat × Nat × Nat => circuit f 290 e.1 e.2.1 e.2.2 = g)) (makeTurn p290_304 p304_296 p296_289 p289_290 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 290 e.1 e.2.1 e.2.2 = g))))⟩
  have g292 : GoodAt f g 292 :=
    ⟨(consAll (x := 290) (p := (fun v : Nat => ∃ n : Int, Has g f 292 v n)) (Exists.intro (-1) p292_290)
    (consAll (x := 276) (p := (fun v : Nat => ∃ n : Int, Has g f 292 v n)) (Exists.intro (0) p292_276)
    (consAll (x := 164) (p := (fun v : Nat => ∃ n : Int, Has g f 292 v n)) (Exists.intro (0) p292_164)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 292 v n)))))),
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 292 e.1 e.2.1 e.2.2 = g)))⟩
  have g296 : GoodAt f g 296 :=
    ⟨(consAll (x := 304) (p := (fun v : Nat => ∃ n : Int, Has g f 296 v n)) (Exists.intro (0) p296_304)
    (consAll (x := 280) (p := (fun v : Nat => ∃ n : Int, Has g f 296 v n)) (Exists.intro (0) p296_280)
    (consAll (x := 168) (p := (fun v : Nat => ∃ n : Int, Has g f 296 v n)) (Exists.intro (0) p296_168)
    (consAll (x := 289) (p := (fun v : Nat => ∃ n : Int, Has g f 296 v n)) (Exists.intro (0) p296_289)
    (consAll (x := 268) (p := (fun v : Nat => ∃ n : Int, Has g f 296 v n)) (Exists.intro (-1) p296_268)
    (consAll (x := 352) (p := (fun v : Nat => ∃ n : Int, Has g f 296 v n)) (Exists.intro (0) p296_352)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 296 v n))))))))),
    (consAll (x := (289,290,304)) (p := (fun e : Nat × Nat × Nat => circuit f 296 e.1 e.2.1 e.2.2 = g)) (makeTurn p296_289 p289_290 p290_304 p304_296 rfl)
    (consAll (x := (280,266,268)) (p := (fun e : Nat × Nat × Nat => circuit f 296 e.1 e.2.1 e.2.2 = g)) (makeTurn p296_280 p280_266 p266_268 p268_296 rfl)
    (consAll (x := (304,416,352)) (p := (fun e : Nat × Nat × Nat => circuit f 296 e.1 e.2.1 e.2.2 = g)) (makeTurn p296_304 p304_416 p416_352 p352_296 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 296 e.1 e.2.1 e.2.2 = g))))))⟩
  have g304 : GoodAt f g 304 :=
    ⟨(consAll (x := 296) (p := (fun v : Nat => ∃ n : Int, Has g f 304 v n)) (Exists.intro (0) p304_296)
    (consAll (x := 176) (p := (fun v : Nat => ∃ n : Int, Has g f 304 v n)) (Exists.intro (0) p304_176)
    (consAll (x := 290) (p := (fun v : Nat => ∃ n : Int, Has g f 304 v n)) (Exists.intro (-1) p304_290)
    (consAll (x := 276) (p := (fun v : Nat => ∃ n : Int, Has g f 304 v n)) (Exists.intro (0) p304_276)
    (consAll (x := 416) (p := (fun v : Nat => ∃ n : Int, Has g f 304 v n)) (Exists.intro (1) p304_416)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 304 v n)))))))),
    (consAll (x := (296,289,290)) (p := (fun e : Nat × Nat × Nat => circuit f 304 e.1 e.2.1 e.2.2 = g)) (makeTurn p304_296 p296_289 p289_290 p290_304 rfl)
    (consAll (x := (416,352,296)) (p := (fun e : Nat × Nat × Nat => circuit f 304 e.1 e.2.1 e.2.2 = g)) (makeTurn p304_416 p416_352 p352_296 p296_304 rfl)
    (consAll (x := (416,400,176)) (p := (fun e : Nat × Nat × Nat => circuit f 304 e.1 e.2.1 e.2.2 = g)) (makeTurn p304_416 p416_400 p400_176 p176_304 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 304 e.1 e.2.1 e.2.2 = g))))))⟩
  have g321 : GoodAt f g 321 :=
    ⟨(consAll (x := 322) (p := (fun v : Nat => ∃ n : Int, Has g f 321 v n)) (Exists.intro (0) p321_322)
    (consAll (x := 385) (p := (fun v : Nat => ∃ n : Int, Has g f 321 v n)) (Exists.intro (-1) p321_385)
    (consAll (x := 193) (p := (fun v : Nat => ∃ n : Int, Has g f 321 v n)) (Exists.intro (2) p321_193)
    (consAll (x := 328) (p := (fun v : Nat => ∃ n : Int, Has g f 321 v n)) (Exists.intro (0) p321_328)
    (consAll (x := 265) (p := (fun v : Nat => ∃ n : Int, Has g f 321 v n)) (Exists.intro (0) p321_265)
    (consAll (x := 97) (p := (fun v : Nat => ∃ n : Int, Has g f 321 v n)) (Exists.intro (0) p321_97)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 321 v n))))))))),
    (consAll (x := (322,336,328)) (p := (fun e : Nat × Nat × Nat => circuit f 321 e.1 e.2.1 e.2.2 = g)) (makeTurn p321_322 p322_336 p336_328 p328_321 rfl)
    (consAll (x := (265,273,385)) (p := (fun e : Nat × Nat × Nat => circuit f 321 e.1 e.2.1 e.2.2 = g)) (makeTurn p321_265 p265_273 p273_385 p385_321 rfl)
    (consAll (x := (193,81,97)) (p := (fun e : Nat × Nat × Nat => circuit f 321 e.1 e.2.1 e.2.2 = g)) (makeTurn p321_193 p193_81 p81_97 p97_321 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 321 e.1 e.2.1 e.2.2 = g))))))⟩
  have g322 : GoodAt f g 322 :=
    ⟨(consAll (x := 321) (p := (fun v : Nat => ∃ n : Int, Has g f 322 v n)) (Exists.intro (0) p322_321)
    (consAll (x := 324) (p := (fun v : Nat => ∃ n : Int, Has g f 322 v n)) (Exists.intro (0) p322_324)
    (consAll (x := 386) (p := (fun v : Nat => ∃ n : Int, Has g f 322 v n)) (Exists.intro (-1) p322_386)
    (consAll (x := 194) (p := (fun v : Nat => ∃ n : Int, Has g f 322 v n)) (Exists.intro (1) p322_194)
    (consAll (x := 336) (p := (fun v : Nat => ∃ n : Int, Has g f 322 v n)) (Exists.intro (0) p322_336)
    (consAll (x := 266) (p := (fun v : Nat => ∃ n : Int, Has g f 322 v n)) (Exists.intro (0) p322_266)
    (consAll (x := 98) (p := (fun v : Nat => ∃ n : Int, Has g f 322 v n)) (Exists.intro (0) p322_98)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 322 v n)))))))))),
    (consAll (x := (336,328,321)) (p := (fun e : Nat × Nat × Nat => circuit f 322 e.1 e.2.1 e.2.2 = g)) (makeTurn p322_336 p336_328 p328_321 p321_322 rfl)
    (consAll (x := (324,352,336)) (p := (fun e : Nat × Nat × Nat => circuit f 322 e.1 e.2.1 e.2.2 = g)) (makeTurn p322_324 p324_352 p352_336 p336_322 rfl)
    (consAll (x := (266,274,386)) (p := (fun e : Nat × Nat × Nat => circuit f 322 e.1 e.2.1 e.2.2 = g)) (makeTurn p322_266 p266_274 p274_386 p386_322 rfl)
    (consAll (x := (194,82,98)) (p := (fun e : Nat × Nat × Nat => circuit f 322 e.1 e.2.1 e.2.2 = g)) (makeTurn p322_194 p194_82 p82_98 p98_322 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 322 e.1 e.2.1 e.2.2 = g)))))))⟩
  have g324 : GoodAt f g 324 :=
    ⟨(consAll (x := 322) (p := (fun v : Nat => ∃ n : Int, Has g f 324 v n)) (Exists.intro (0) p324_322)
    (consAll (x := 388) (p := (fun v : Nat => ∃ n : Int, Has g f 324 v n)) (Exists.intro (0) p324_388)
    (consAll (x := 196) (p := (fun v : Nat => ∃ n : Int, Has g f 324 v n)) (Exists.intro (1) p324_196)
    (consAll (x := 352) (p := (fun v : Nat => ∃ n : Int, Has g f 324 v n)) (Exists.intro (1) p324_352)
    (consAll (x := 268) (p := (fun v : Nat => ∃ n : Int, Has g f 324 v n)) (Exists.intro (0) p324_268)
    (consAll (x := 100) (p := (fun v : Nat => ∃ n : Int, Has g f 324 v n)) (Exists.intro (0) p324_100)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 324 v n))))))))),
    (consAll (x := (352,336,322)) (p := (fun e : Nat × Nat × Nat => circuit f 324 e.1 e.2.1 e.2.2 = g)) (makeTurn p324_352 p352_336 p336_322 p322_324 rfl)
    (consAll (x := (268,276,388)) (p := (fun e : Nat × Nat × Nat => circuit f 324 e.1 e.2.1 e.2.2 = g)) (makeTurn p324_268 p268_276 p276_388 p388_324 rfl)
    (consAll (x := (196,84,100)) (p := (fun e : Nat × Nat × Nat => circuit f 324 e.1 e.2.1 e.2.2 = g)) (makeTurn p324_196 p196_84 p84_100 p100_324 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 324 e.1 e.2.1 e.2.2 = g))))))⟩
  have g328 : GoodAt f g 328 :=
    ⟨(consAll (x := 336) (p := (fun v : Nat => ∃ n : Int, Has g f 328 v n)) (Exists.intro (-1) p328_336)
    (consAll (x := 392) (p := (fun v : Nat => ∃ n : Int, Has g f 328 v n)) (Exists.intro (-1) p328_392)
    (consAll (x := 200) (p := (fun v : Nat => ∃ n : Int, Has g f 328 v n)) (Exists.intro (2) p328_200)
    (consAll (x := 321) (p := (fun v : Nat => ∃ n : Int, Has g f 328 v n)) (Exists.intro (0) p328_321)
    (consAll (x := 104) (p := (fun v : Nat => ∃ n : Int, Has g f 328 v n)) (Exists.intro (0) p328_104)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 328 v n)))))))),
    (consAll (x := (321,322,336)) (p := (fun e : Nat × Nat × Nat => circuit f 328 e.1 e.2.1 e.2.2 = g)) (makeTurn p328_321 p321_322 p322_336 p336_328 rfl)
    (consAll (x := (200,88,104)) (p := (fun e : Nat × Nat × Nat => circuit f 328 e.1 e.2.1 e.2.2 = g)) (makeTurn p328_200 p200_88 p88_104 p104_328 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 328 e.1 e.2.1 e.2.2 = g)))))⟩
  have g336 : GoodAt f g 336 :=
    ⟨(consAll (x := 328) (p := (fun v : Nat => ∃ n : Int, Has g f 336 v n)) (Exists.intro (1) p336_328)
    (consAll (x := 352) (p := (fun v : Nat => ∃ n : Int, Has g f 336 v n)) (Exists.intro (0) p336_352)
    (consAll (x := 400) (p := (fun v : Nat => ∃ n : Int, Has g f 336 v n)) (Exists.intro (0) p336_400)
    (consAll (x := 208) (p := (fun v : Nat => ∃ n : Int, Has g f 336 v n)) (Exists.intro (1) p336_208)
    (consAll (x := 322) (p := (fun v : Nat => ∃ n : Int, Has g f 336 v n)) (Exists.intro (0) p336_322)
    (consAll (x := 280) (p := (fun v : Nat => ∃ n : Int, Has g f 336 v n)) (Exists.intro (0) p336_280)
    (consAll (x := 448) (p := (fun v : Nat => ∃ n : Int, Has g f 336 v n)) (Exists.intro (0) p336_448)
    (consAll (x := 112) (p := (fun v : Nat => ∃ n : Int, Has g f 336 v n)) (Exists.intro (0) p336_112)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 336 v n))))))))))),
    (consAll (x := (328,321,322)) (p := (fun e : Nat × Nat × Nat => circuit f 336 e.1 e.2.1 e.2.2 = g)) (makeTurn p336_328 p328_321 p321_322 p322_336 rfl)
    (consAll (x := (322,324,352)) (p := (fun e : Nat × Nat × Nat => circuit f 336 e.1 e.2.1 e.2.2 = g)) (makeTurn p336_322 p322_324 p324_352 p352_336 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 336 e.1 e.2.1 e.2.2 = g)))))⟩
  have g352 : GoodAt f g 352 :=
    ⟨(consAll (x := 336) (p := (fun v : Nat => ∃ n : Int, Has g f 352 v n)) (Exists.intro (0) p352_336)
    (consAll (x := 416) (p := (fun v : Nat => ∃ n : Int, Has g f 352 v n)) (Exists.intro (0) p352_416)
    (consAll (x := 224) (p := (fun v : Nat => ∃ n : Int, Has g f 352 v n)) (Exists.intro (0) p352_224)
    (consAll (x := 324) (p := (fun v : Nat => ∃ n : Int, Has g f 352 v n)) (Exists.intro (-1) p352_324)
    (consAll (x := 296) (p := (fun v : Nat => ∃ n : Int, Has g f 352 v n)) (Exists.intro (0) p352_296)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 352 v n)))))))),
    (consAll (x := (336,322,324)) (p := (fun e : Nat × Nat × Nat => circuit f 352 e.1 e.2.1 e.2.2 = g)) (makeTurn p352_336 p336_322 p322_324 p324_352 rfl)
    (consAll (x := (296,304,416)) (p := (fun e : Nat × Nat × Nat => circuit f 352 e.1 e.2.1 e.2.2 = g)) (makeTurn p352_296 p296_304 p304_416 p416_352 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 352 e.1 e.2.1 e.2.2 = g)))))⟩
  have g385 : GoodAt f g 385 :=
    ⟨(consAll (x := 386) (p := (fun v : Nat => ∃ n : Int, Has g f 385 v n)) (Exists.intro (0) p385_386)
    (consAll (x := 321) (p := (fun v : Nat => ∃ n : Int, Has g f 385 v n)) (Exists.intro (1) p385_321)
    (consAll (x := 392) (p := (fun v : Nat => ∃ n : Int, Has g f 385 v n)) (Exists.intro (0) p385_392)
    (consAll (x := 273) (p := (fun v : Nat => ∃ n : Int, Has g f 385 v n)) (Exists.intro (0) p385_273)
    (consAll (x := 161) (p := (fun v : Nat => ∃ n : Int, Has g f 385 v n)) (Exists.intro (0) p385_161)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 385 v n)))))))),
    (consAll (x := (386,400,392)) (p := (fun e : Nat × Nat × Nat => circuit f 385 e.1 e.2.1 e.2.2 = g)) (makeTurn p385_386 p386_400 p400_392 p392_385 rfl)
    (consAll (x := (321,265,273)) (p := (fun e : Nat × Nat × Nat => circuit f 385 e.1 e.2.1 e.2.2 = g)) (makeTurn p385_321 p321_265 p265_273 p273_385 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 385 e.1 e.2.1 e.2.2 = g)))))⟩
  have g386 : GoodAt f g 386 :=
    ⟨(consAll (x := 385) (p := (fun v : Nat => ∃ n : Int, Has g f 386 v n)) (Exists.intro (0) p386_385)
    (consAll (x := 388) (p := (fun v : Nat => ∃ n : Int, Has g f 386 v n)) (Exists.intro (1) p386_388)
    (consAll (x := 322) (p := (fun v : Nat => ∃ n : Int, Has g f 386 v n)) (Exists.intro (1) p386_322)
    (consAll (x := 400) (p := (fun v : Nat => ∃ n : Int, Has g f 386 v n)) (Exists.intro (1) p386_400)
    (consAll (x := 274) (p := (fun v : Nat => ∃ n : Int, Has g f 386 v n)) (Exists.intro (0) p386_274)
    (consAll (x := 162) (p := (fun v : Nat => ∃ n : Int, Has g f 386 v n)) (Exists.intro (0) p386_162)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 386 v n))))))))),
    (consAll (x := (400,392,385)) (p := (fun e : Nat × Nat × Nat => circuit f 386 e.1 e.2.1 e.2.2 = g)) (makeTurn p386_400 p400_392 p392_385 p385_386 rfl)
    (consAll (x := (388,416,400)) (p := (fun e : Nat × Nat × Nat => circuit f 386 e.1 e.2.1 e.2.2 = g)) (makeTurn p386_388 p388_416 p416_400 p400_386 rfl)
    (consAll (x := (322,266,274)) (p := (fun e : Nat × Nat × Nat => circuit f 386 e.1 e.2.1 e.2.2 = g)) (makeTurn p386_322 p322_266 p266_274 p274_386 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 386 e.1 e.2.1 e.2.2 = g))))))⟩
  have g388 : GoodAt f g 388 :=
    ⟨(consAll (x := 386) (p := (fun v : Nat => ∃ n : Int, Has g f 388 v n)) (Exists.intro (-1) p388_386)
    (consAll (x := 324) (p := (fun v : Nat => ∃ n : Int, Has g f 388 v n)) (Exists.intro (0) p388_324)
    (consAll (x := 416) (p := (fun v : Nat => ∃ n : Int, Has g f 388 v n)) (Exists.intro (1) p388_416)
    (consAll (x := 276) (p := (fun v : Nat => ∃ n : Int, Has g f 388 v n)) (Exists.intro (0) p388_276)
    (consAll (x := 164) (p := (fun v : Nat => ∃ n : Int, Has g f 388 v n)) (Exists.intro (0) p388_164)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 388 v n)))))))),
    (consAll (x := (416,400,386)) (p := (fun e : Nat × Nat × Nat => circuit f 388 e.1 e.2.1 e.2.2 = g)) (makeTurn p388_416 p416_400 p400_386 p386_388 rfl)
    (consAll (x := (324,268,276)) (p := (fun e : Nat × Nat × Nat => circuit f 388 e.1 e.2.1 e.2.2 = g)) (makeTurn p388_324 p324_268 p268_276 p276_388 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 388 e.1 e.2.1 e.2.2 = g)))))⟩
  have g392 : GoodAt f g 392 :=
    ⟨(consAll (x := 400) (p := (fun v : Nat => ∃ n : Int, Has g f 392 v n)) (Exists.intro (0) p392_400)
    (consAll (x := 328) (p := (fun v : Nat => ∃ n : Int, Has g f 392 v n)) (Exists.intro (1) p392_328)
    (consAll (x := 385) (p := (fun v : Nat => ∃ n : Int, Has g f 392 v n)) (Exists.intro (0) p392_385)
    (consAll (x := 448) (p := (fun v : Nat => ∃ n : Int, Has g f 392 v n)) (Exists.intro (0) p392_448)
    (consAll (x := 280) (p := (fun v : Nat => ∃ n : Int, Has g f 392 v n)) (Exists.intro (0) p392_280)
    (consAll (x := 168) (p := (fun v : Nat => ∃ n : Int, Has g f 392 v n)) (Exists.intro (0) p392_168)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 392 v n))))))))),
    (consAll (x := (385,386,400)) (p := (fun e : Nat × Nat × Nat => circuit f 392 e.1 e.2.1 e.2.2 = g)) (makeTurn p392_385 p385_386 p386_400 p400_392 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 392 e.1 e.2.1 e.2.2 = g))))⟩
  have g400 : GoodAt f g 400 :=
    ⟨(consAll (x := 392) (p := (fun v : Nat => ∃ n : Int, Has g f 400 v n)) (Exists.intro (0) p400_392)
    (consAll (x := 416) (p := (fun v : Nat => ∃ n : Int, Has g f 400 v n)) (Exists.intro (0) p400_416)
    (consAll (x := 336) (p := (fun v : Nat => ∃ n : Int, Has g f 400 v n)) (Exists.intro (0) p400_336)
    (consAll (x := 386) (p := (fun v : Nat => ∃ n : Int, Has g f 400 v n)) (Exists.intro (-1) p400_386)
    (consAll (x := 176) (p := (fun v : Nat => ∃ n : Int, Has g f 400 v n)) (Exists.intro (0) p400_176)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 400 v n)))))))),
    (consAll (x := (392,385,386)) (p := (fun e : Nat × Nat × Nat => circuit f 400 e.1 e.2.1 e.2.2 = g)) (makeTurn p400_392 p392_385 p385_386 p386_400 rfl)
    (consAll (x := (386,388,416)) (p := (fun e : Nat × Nat × Nat => circuit f 400 e.1 e.2.1 e.2.2 = g)) (makeTurn p400_386 p386_388 p388_416 p416_400 rfl)
    (consAll (x := (176,304,416)) (p := (fun e : Nat × Nat × Nat => circuit f 400 e.1 e.2.1 e.2.2 = g)) (makeTurn p400_176 p176_304 p304_416 p416_400 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 400 e.1 e.2.1 e.2.2 = g))))))⟩
  have g416 : GoodAt f g 416 :=
    ⟨(consAll (x := 400) (p := (fun v : Nat => ∃ n : Int, Has g f 416 v n)) (Exists.intro (0) p416_400)
    (consAll (x := 352) (p := (fun v : Nat => ∃ n : Int, Has g f 416 v n)) (Exists.intro (0) p416_352)
    (consAll (x := 388) (p := (fun v : Nat => ∃ n : Int, Has g f 416 v n)) (Exists.intro (-1) p416_388)
    (consAll (x := 304) (p := (fun v : Nat => ∃ n : Int, Has g f 416 v n)) (Exists.intro (-1) p416_304)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 416 v n))))))),
    (consAll (x := (400,386,388)) (p := (fun e : Nat × Nat × Nat => circuit f 416 e.1 e.2.1 e.2.2 = g)) (makeTurn p416_400 p400_386 p386_388 p388_416 rfl)
    (consAll (x := (352,296,304)) (p := (fun e : Nat × Nat × Nat => circuit f 416 e.1 e.2.1 e.2.2 = g)) (makeTurn p416_352 p352_296 p296_304 p304_416 rfl)
    (consAll (x := (400,176,304)) (p := (fun e : Nat × Nat × Nat => circuit f 416 e.1 e.2.1 e.2.2 = g)) (makeTurn p416_400 p400_176 p176_304 p304_416 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 416 e.1 e.2.1 e.2.2 = g))))))⟩
  have g448 : GoodAt f g 448 :=
    ⟨(consAll (x := 392) (p := (fun v : Nat => ∃ n : Int, Has g f 448 v n)) (Exists.intro (0) p448_392)
    (consAll (x := 336) (p := (fun v : Nat => ∃ n : Int, Has g f 448 v n)) (Exists.intro (0) p448_336)
    (consAll (x := 224) (p := (fun v : Nat => ∃ n : Int, Has g f 448 v n)) (Exists.intro (0) p448_224)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 448 v n)))))),
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 448 e.1 e.2.1 e.2.2 = g)))⟩
  exact ⟨g, (consAll (x := 7) (p := (GoodAt f g)) g7
    (consAll (x := 11) (p := (GoodAt f g)) g11
    (consAll (x := 13) (p := (GoodAt f g)) g13
    (consAll (x := 14) (p := (GoodAt f g)) g14
    (consAll (x := 19) (p := (GoodAt f g)) g19
    (consAll (x := 21) (p := (GoodAt f g)) g21
    (consAll (x := 22) (p := (GoodAt f g)) g22
    (consAll (x := 25) (p := (GoodAt f g)) g25
    (consAll (x := 26) (p := (GoodAt f g)) g26
    (consAll (x := 28) (p := (GoodAt f g)) g28
    (consAll (x := 35) (p := (GoodAt f g)) g35
    (consAll (x := 37) (p := (GoodAt f g)) g37
    (consAll (x := 38) (p := (GoodAt f g)) g38
    (consAll (x := 41) (p := (GoodAt f g)) g41
    (consAll (x := 42) (p := (GoodAt f g)) g42
    (consAll (x := 44) (p := (GoodAt f g)) g44
    (consAll (x := 49) (p := (GoodAt f g)) g49
    (consAll (x := 50) (p := (GoodAt f g)) g50
    (consAll (x := 52) (p := (GoodAt f g)) g52
    (consAll (x := 56) (p := (GoodAt f g)) g56
    (consAll (x := 67) (p := (GoodAt f g)) g67
    (consAll (x := 69) (p := (GoodAt f g)) g69
    (consAll (x := 70) (p := (GoodAt f g)) g70
    (consAll (x := 73) (p := (GoodAt f g)) g73
    (consAll (x := 74) (p := (GoodAt f g)) g74
    (consAll (x := 76) (p := (GoodAt f g)) g76
    (consAll (x := 81) (p := (GoodAt f g)) g81
    (consAll (x := 82) (p := (GoodAt f g)) g82
    (consAll (x := 84) (p := (GoodAt f g)) g84
    (consAll (x := 88) (p := (GoodAt f g)) g88
    (consAll (x := 97) (p := (GoodAt f g)) g97
    (consAll (x := 98) (p := (GoodAt f g)) g98
    (consAll (x := 100) (p := (GoodAt f g)) g100
    (consAll (x := 104) (p := (GoodAt f g)) g104
    (consAll (x := 112) (p := (GoodAt f g)) g112
    (consAll (x := 131) (p := (GoodAt f g)) g131
    (consAll (x := 133) (p := (GoodAt f g)) g133
    (consAll (x := 134) (p := (GoodAt f g)) g134
    (consAll (x := 137) (p := (GoodAt f g)) g137
    (consAll (x := 138) (p := (GoodAt f g)) g138
    (consAll (x := 140) (p := (GoodAt f g)) g140
    (consAll (x := 145) (p := (GoodAt f g)) g145
    (consAll (x := 146) (p := (GoodAt f g)) g146
    (consAll (x := 148) (p := (GoodAt f g)) g148
    (consAll (x := 152) (p := (GoodAt f g)) g152
    (consAll (x := 161) (p := (GoodAt f g)) g161
    (consAll (x := 162) (p := (GoodAt f g)) g162
    (consAll (x := 164) (p := (GoodAt f g)) g164
    (consAll (x := 168) (p := (GoodAt f g)) g168
    (consAll (x := 176) (p := (GoodAt f g)) g176
    (consAll (x := 193) (p := (GoodAt f g)) g193
    (consAll (x := 194) (p := (GoodAt f g)) g194
    (consAll (x := 196) (p := (GoodAt f g)) g196
    (consAll (x := 200) (p := (GoodAt f g)) g200
    (consAll (x := 208) (p := (GoodAt f g)) g208
    (consAll (x := 224) (p := (GoodAt f g)) g224
    (consAll (x := 259) (p := (GoodAt f g)) g259
    (consAll (x := 261) (p := (GoodAt f g)) g261
    (consAll (x := 262) (p := (GoodAt f g)) g262
    (consAll (x := 265) (p := (GoodAt f g)) g265
    (consAll (x := 266) (p := (GoodAt f g)) g266
    (consAll (x := 268) (p := (GoodAt f g)) g268
    (consAll (x := 273) (p := (GoodAt f g)) g273
    (consAll (x := 274) (p := (GoodAt f g)) g274
    (consAll (x := 276) (p := (GoodAt f g)) g276
    (consAll (x := 280) (p := (GoodAt f g)) g280
    (consAll (x := 289) (p := (GoodAt f g)) g289
    (consAll (x := 290) (p := (GoodAt f g)) g290
    (consAll (x := 292) (p := (GoodAt f g)) g292
    (consAll (x := 296) (p := (GoodAt f g)) g296
    (consAll (x := 304) (p := (GoodAt f g)) g304
    (consAll (x := 321) (p := (GoodAt f g)) g321
    (consAll (x := 322) (p := (GoodAt f g)) g322
    (consAll (x := 324) (p := (GoodAt f g)) g324
    (consAll (x := 328) (p := (GoodAt f g)) g328
    (consAll (x := 336) (p := (GoodAt f g)) g336
    (consAll (x := 352) (p := (GoodAt f g)) g352
    (consAll (x := 385) (p := (GoodAt f g)) g385
    (consAll (x := 386) (p := (GoodAt f g)) g386
    (consAll (x := 388) (p := (GoodAt f g)) g388
    (consAll (x := 392) (p := (GoodAt f g)) g392
    (consAll (x := 400) (p := (GoodAt f g)) g400
    (consAll (x := 416) (p := (GoodAt f g)) g416
    (consAll (x := 448) (p := (GoodAt f g)) g448
    (nilAll (p := (GoodAt f g)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
#print axioms patch3
end Window
