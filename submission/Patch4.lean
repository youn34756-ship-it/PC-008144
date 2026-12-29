import Token
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
namespace Window
def tree4 : Nat := 12726814181283994976126813257860913037503359680537093641108832526379713537527367987897284064318398075899473072027235893114165474198848649195861905815371001636207572681063235610541571823355588268994053284534015480679525187413464080718649951246710503948564011196136498858110358805630979771431000333584065155462778431277951139463753639720716204389334373551575401582018462217850357061732558789311973568551735641451158263628189557566049450950779590352813006525017661456795581657980686871256945233059709744632616441013471958236564192152337899050048517538575295757806871407683568435032392781604959712640445503342328731932685028763755114688165782795849616528116655298632613346509373189823076874037695999338485687847593959623409810450924456105426108257465934839180380033043901561675689773762083835680014369930447675437083813454481670371799734739381253282753211103699504256793251332671788825424820186908567512721885648544535125837486413449342262562164896489654622133188347400715463680934437250643076012853367962761919045979045489738369604222992955228688956170161878632718865063895266675606825660112911359707659737611450525996728952332441599060371862932204288642003989801516454588776253200833152297117577910847120681679423496468442230941830904989742604273472144878787100046532529234250196161511340671303954978570240
theorem patch4 {A : Type*} [AddGroup A] (f : Label A) (h : Normal f tree4)  :
    ∃ g : A, ∀ u ∈ states 4, GoodAt f g u := by
  let g := f 23 30
  have p29_15 : Has g f 29 15 (0) := freeStep h g 29 15 rfl
  have p15_29 : Has g f 15 29 (0) := back h p29_15
  have p43_15 : Has g f 43 15 (0) := freeStep h g 43 15 rfl
  have p15_43 : Has g f 15 43 (0) := back h p43_15
  have p23_15 : Has g f 23 15 (0) := freeStep h g 23 15 rfl
  have p15_23 : Has g f 15 23 (0) := back h p23_15
  have p71_15 : Has g f 71 15 (0) := freeStep h g 71 15 rfl
  have p15_71 : Has g f 15 71 (0) := back h p71_15
  have p30_29 : Has g f 30 29 (0) := freeStep h g 30 29 rfl
  have p29_30 : Has g f 29 30 (0) := back h p30_29
  have p27_29 : Has g f 27 29 (0) := freeStep h g 27 29 rfl
  have p29_27 : Has g f 29 27 (0) := back h p27_29
  have p57_29 : Has g f 57 29 (0) := freeStep h g 57 29 rfl
  have p29_57 : Has g f 29 57 (0) := back h p57_29
  have p85_29 : Has g f 85 29 (0) := freeStep h g 85 29 rfl
  have p29_85 : Has g f 29 85 (0) := back h p85_29
  have p45_29 : Has g f 45 29 (0) := freeStep h g 45 29 rfl
  have p29_45 : Has g f 29 45 (0) := back h p45_29
  have p141_29 : Has g f 141 29 (0) := freeStep h g 141 29 rfl
  have p29_141 : Has g f 29 141 (0) := back h p141_29
  have p51_43 : Has g f 51 43 (0) := freeStep h g 51 43 rfl
  have p43_51 : Has g f 43 51 (0) := back h p51_43
  have p99_43 : Has g f 99 43 (0) := freeStep h g 99 43 rfl
  have p43_99 : Has g f 43 99 (0) := back h p99_43
  have p267_43 : Has g f 267 43 (0) := freeStep h g 267 43 rfl
  have p43_267 : Has g f 43 267 (0) := back h p267_43
  have p39_23 : Has g f 39 23 (0) := freeStep h g 39 23 rfl
  have p23_39 : Has g f 23 39 (0) := back h p39_23
  have p135_23 : Has g f 135 23 (0) := freeStep h g 135 23 rfl
  have p23_135 : Has g f 23 135 (0) := back h p135_23
  have p78_71 : Has g f 78 71 (0) := freeStep h g 78 71 rfl
  have p71_78 : Has g f 71 78 (0) := back h p78_71
  have p58_30 : Has g f 58 30 (0) := freeStep h g 58 30 rfl
  have p30_58 : Has g f 30 58 (0) := back h p58_30
  have p86_30 : Has g f 86 30 (0) := freeStep h g 86 30 rfl
  have p30_86 : Has g f 30 86 (0) := back h p86_30
  have p46_30 : Has g f 46 30 (0) := freeStep h g 46 30 rfl
  have p30_46 : Has g f 30 46 (0) := back h p46_30
  have p142_30 : Has g f 142 30 (0) := freeStep h g 142 30 rfl
  have p30_142 : Has g f 30 142 (0) := back h p142_30
  have p83_27 : Has g f 83 27 (0) := freeStep h g 83 27 rfl
  have p27_83 : Has g f 27 83 (0) := back h p83_27
  have p139_27 : Has g f 139 27 (0) := freeStep h g 139 27 rfl
  have p27_139 : Has g f 27 139 (0) := back h p139_27
  have p113_57 : Has g f 113 57 (0) := freeStep h g 113 57 rfl
  have p57_113 : Has g f 57 113 (0) := back h p113_57
  have p169_57 : Has g f 169 57 (0) := freeStep h g 169 57 rfl
  have p57_169 : Has g f 57 169 (0) := back h p169_57
  have p281_57 : Has g f 281 57 (0) := freeStep h g 281 57 rfl
  have p57_281 : Has g f 57 281 (0) := back h p281_57
  have p92_85 : Has g f 92 85 (0) := freeStep h g 92 85 rfl
  have p85_92 : Has g f 85 92 (0) := back h p92_85
  have p77_85 : Has g f 77 85 (0) := freeStep h g 77 85 rfl
  have p85_77 : Has g f 85 77 (0) := back h p77_85
  have p101_85 : Has g f 101 85 (0) := freeStep h g 101 85 rfl
  have p85_101 : Has g f 85 101 (0) := back h p101_85
  have p197_85 : Has g f 197 85 (0) := freeStep h g 197 85 rfl
  have p85_197 : Has g f 85 197 (0) := back h p197_85
  have p149_85 : Has g f 149 85 (0) := freeStep h g 149 85 rfl
  have p85_149 : Has g f 85 149 (0) := back h p149_85
  have p53_45 : Has g f 53 45 (0) := freeStep h g 53 45 rfl
  have p45_53 : Has g f 45 53 (0) := back h p53_45
  have p269_45 : Has g f 269 45 (0) := freeStep h g 269 45 rfl
  have p45_269 : Has g f 45 269 (0) := back h p269_45
  have p163_51 : Has g f 163 51 (0) := freeStep h g 163 51 rfl
  have p51_163 : Has g f 51 163 (0) := back h p163_51
  have p275_51 : Has g f 275 51 (0) := freeStep h g 275 51 rfl
  have p51_275 : Has g f 51 275 (0) := back h p275_51
  have p106_99 : Has g f 106 99 (0) := freeStep h g 106 99 rfl
  have p99_106 : Has g f 99 106 (0) := back h p106_99
  have p323_99 : Has g f 323 99 (0) := freeStep h g 323 99 rfl
  have p99_323 : Has g f 99 323 (0) := back h p323_99
  have p263_39 : Has g f 263 39 (0) := freeStep h g 263 39 rfl
  have p39_263 : Has g f 39 263 (0) := back h p263_39
  have p60_58 : Has g f 60 58 (0) := freeStep h g 60 58 rfl
  have p58_60 : Has g f 58 60 (0) := back h p60_58
  have p114_58 : Has g f 114 58 (0) := freeStep h g 114 58 rfl
  have p58_114 : Has g f 58 114 (0) := back h p114_58
  have p170_58 : Has g f 170 58 (0) := freeStep h g 170 58 rfl
  have p58_170 : Has g f 58 170 (0) := back h p170_58
  have p282_58 : Has g f 282 58 (0) := freeStep h g 282 58 rfl
  have p58_282 : Has g f 58 282 (0) := back h p282_58
  have p102_86 : Has g f 102 86 (0) := freeStep h g 102 86 rfl
  have p86_102 : Has g f 86 102 (0) := back h p102_86
  have p198_86 : Has g f 198 86 (0) := freeStep h g 198 86 rfl
  have p86_198 : Has g f 86 198 (0) := back h p198_86
  have p150_86 : Has g f 150 86 (0) := freeStep h g 150 86 rfl
  have p86_150 : Has g f 86 150 (0) := back h p150_86
  have p54_46 : Has g f 54 46 (0) := freeStep h g 54 46 rfl
  have p46_54 : Has g f 46 54 (0) := back h p54_46
  have p270_46 : Has g f 270 46 (0) := freeStep h g 270 46 rfl
  have p46_270 : Has g f 46 270 (0) := back h p270_46
  have p156_142 : Has g f 156 142 (0) := freeStep h g 156 142 rfl
  have p142_156 : Has g f 142 156 (0) := back h p156_142
  have p90_83 : Has g f 90 83 (0) := freeStep h g 90 83 rfl
  have p83_90 : Has g f 83 90 (0) := back h p90_83
  have p75_83 : Has g f 75 83 (0) := freeStep h g 75 83 rfl
  have p83_75 : Has g f 83 75 (0) := back h p75_83
  have p195_83 : Has g f 195 83 (0) := freeStep h g 195 83 rfl
  have p83_195 : Has g f 83 195 (0) := back h p195_83
  have p147_83 : Has g f 147 83 (0) := freeStep h g 147 83 rfl
  have p83_147 : Has g f 83 147 (0) := back h p147_83
  have p153_139 : Has g f 153 139 (0) := freeStep h g 153 139 rfl
  have p139_153 : Has g f 139 153 (0) := back h p153_139
  have p120_113 : Has g f 120 113 (0) := freeStep h g 120 113 rfl
  have p113_120 : Has g f 113 120 (0) := back h p120_113
  have p105_113 : Has g f 105 113 (0) := freeStep h g 105 113 rfl
  have p113_105 : Has g f 113 105 (0) := back h p105_113
  have p225_113 : Has g f 225 113 (0) := freeStep h g 225 113 rfl
  have p113_225 : Has g f 113 225 (0) := back h p225_113
  have p337_113 : Has g f 337 113 (0) := freeStep h g 337 113 rfl
  have p113_337 : Has g f 113 337 (0) := back h p337_113
  have p177_113 : Has g f 177 113 (0) := freeStep h g 177 113 rfl
  have p113_177 : Has g f 113 177 (0) := back h p177_113
  have p393_169 : Has g f 393 169 (0) := freeStep h g 393 169 rfl
  have p169_393 : Has g f 169 393 (0) := back h p393_169
  have p297_169 : Has g f 297 169 (0) := freeStep h g 297 169 rfl
  have p169_297 : Has g f 169 297 (0) := back h p297_169
  have p108_92 : Has g f 108 92 (0) := freeStep h g 108 92 rfl
  have p92_108 : Has g f 92 108 (0) := back h p108_92
  have p204_92 : Has g f 204 92 (0) := freeStep h g 204 92 rfl
  have p92_204 : Has g f 92 204 (0) := back h p204_92
  have p325_101 : Has g f 325 101 (0) := freeStep h g 325 101 rfl
  have p101_325 : Has g f 101 325 (0) := back h p325_101
  have p165_101 : Has g f 165 101 (0) := freeStep h g 165 101 rfl
  have p101_165 : Has g f 101 165 (0) := back h p165_101
  have p277_149 : Has g f 277 149 (0) := freeStep h g 277 149 rfl
  have p149_277 : Has g f 149 277 (0) := back h p277_149
  have p387_163 : Has g f 387 163 (0) := freeStep h g 387 163 rfl
  have p163_387 : Has g f 163 387 (0) := back h p387_163
  have p291_163 : Has g f 291 163 (0) := freeStep h g 291 163 rfl
  have p163_291 : Has g f 163 291 (0) := back h p291_163
  have p330_106 : Has g f 330 106 (0) := freeStep h g 330 106 rfl
  have p106_330 : Has g f 106 330 (0) := back h p330_106
  have p116_60 : Has g f 116 60 (0) := freeStep h g 116 60 rfl
  have p60_116 : Has g f 60 116 (0) := back h p116_60
  have p172_60 : Has g f 172 60 (0) := freeStep h g 172 60 rfl
  have p60_172 : Has g f 60 172 (0) := back h p172_60
  have p284_60 : Has g f 284 60 (0) := freeStep h g 284 60 rfl
  have p60_284 : Has g f 60 284 (0) := back h p284_60
  have p226_114 : Has g f 226 114 (0) := freeStep h g 226 114 rfl
  have p114_226 : Has g f 114 226 (0) := back h p226_114
  have p338_114 : Has g f 338 114 (0) := freeStep h g 338 114 rfl
  have p114_338 : Has g f 114 338 (0) := back h p338_114
  have p178_114 : Has g f 178 114 (0) := freeStep h g 178 114 rfl
  have p114_178 : Has g f 114 178 (0) := back h p178_114
  have p184_170 : Has g f 184 170 (0) := freeStep h g 184 170 rfl
  have p170_184 : Has g f 170 184 (0) := back h p184_170
  have p154_170 : Has g f 154 170 (0) := freeStep h g 154 170 rfl
  have p170_154 : Has g f 170 154 (0) := back h p154_170
  have p394_170 : Has g f 394 170 (0) := freeStep h g 394 170 rfl
  have p170_394 : Has g f 170 394 (0) := back h p394_170
  have p298_170 : Has g f 298 170 (0) := freeStep h g 298 170 rfl
  have p170_298 : Has g f 170 298 (0) := back h p298_170
  have p326_102 : Has g f 326 102 (0) := freeStep h g 326 102 rfl
  have p102_326 : Has g f 102 326 (0) := back h p326_102
  have p166_102 : Has g f 166 102 (0) := freeStep h g 166 102 rfl
  have p102_166 : Has g f 102 166 (0) := back h p166_102
  have p212_198 : Has g f 212 198 (0) := freeStep h g 212 198 rfl
  have p198_212 : Has g f 198 212 (0) := back h p212_198
  have p278_150 : Has g f 278 150 (0) := freeStep h g 278 150 rfl
  have p150_278 : Has g f 150 278 (0) := back h p278_150
  have p89_90 : Has g f 89 90 (0) := freeStep h g 89 90 rfl
  have p90_89 : Has g f 90 89 (0) := back h p89_90
  have p202_90 : Has g f 202 90 (0) := freeStep h g 202 90 rfl
  have p90_202 : Has g f 90 202 (0) := back h p202_90
  have p209_195 : Has g f 209 195 (0) := freeStep h g 209 195 rfl
  have p195_209 : Has g f 195 209 (0) := back h p209_195
  have p232_120 : Has g f 232 120 (0) := freeStep h g 232 120 rfl
  have p120_232 : Has g f 120 232 (0) := back h p232_120
  have p344_120 : Has g f 344 120 (0) := freeStep h g 344 120 rfl
  have p120_344 : Has g f 120 344 (0) := back h p344_120
  have p329_105 : Has g f 329 105 (0) := freeStep h g 329 105 rfl
  have p105_329 : Has g f 105 329 (0) := back h p329_105
  have p449_225 : Has g f 449 225 (0) := freeStep h g 449 225 rfl
  have p225_449 : Has g f 225 449 (0) := back h p449_225
  have p353_225 : Has g f 353 225 (0) := freeStep h g 353 225 rfl
  have p225_353 : Has g f 225 353 (0) := back h p353_225
  have p401_337 : Has g f 401 337 (0) := freeStep h g 401 337 rfl
  have p337_401 : Has g f 337 401 (0) := back h p401_337
  have p305_177 : Has g f 305 177 (0) := freeStep h g 305 177 rfl
  have p177_305 : Has g f 177 305 (0) := back h p305_177
  have p332_108 : Has g f 332 108 (0) := freeStep h g 332 108 rfl
  have p108_332 : Has g f 108 332 (0) := back h p332_108
  have p389_325 : Has g f 389 325 (0) := freeStep h g 389 325 rfl
  have p325_389 : Has g f 325 389 (0) := back h p389_325
  have p293_165 : Has g f 293 165 (0) := freeStep h g 293 165 rfl
  have p165_293 : Has g f 165 293 (0) := back h p293_165
  have p228_116 : Has g f 228 116 (0) := freeStep h g 228 116 rfl
  have p116_228 : Has g f 116 228 (0) := back h p228_116
  have p340_116 : Has g f 340 116 (0) := freeStep h g 340 116 rfl
  have p116_340 : Has g f 116 340 (0) := back h p340_116
  have p180_116 : Has g f 180 116 (0) := freeStep h g 180 116 rfl
  have p116_180 : Has g f 116 180 (0) := back h p180_116
  have p396_172 : Has g f 396 172 (0) := freeStep h g 396 172 rfl
  have p172_396 : Has g f 172 396 (0) := back h p396_172
  have p300_172 : Has g f 300 172 (0) := freeStep h g 300 172 rfl
  have p172_300 : Has g f 172 300 (0) := back h p300_172
  have p312_284 : Has g f 312 284 (0) := freeStep h g 312 284 rfl
  have p284_312 : Has g f 284 312 (0) := back h p312_284
  have p240_226 : Has g f 240 226 (0) := freeStep h g 240 226 rfl
  have p226_240 : Has g f 226 240 (0) := back h p240_226
  have p210_226 : Has g f 210 226 (0) := freeStep h g 210 226 rfl
  have p226_210 : Has g f 226 210 (0) := back h p210_226
  have p450_226 : Has g f 450 226 (0) := freeStep h g 450 226 rfl
  have p226_450 : Has g f 226 450 (0) := back h p450_226
  have p354_226 : Has g f 354 226 (0) := freeStep h g 354 226 rfl
  have p226_354 : Has g f 226 354 (0) := back h p354_226
  have p402_338 : Has g f 402 338 (0) := freeStep h g 402 338 rfl
  have p338_402 : Has g f 338 402 (0) := back h p402_338
  have p306_178 : Has g f 306 178 (0) := freeStep h g 306 178 rfl
  have p178_306 : Has g f 178 306 (0) := back h p306_178
  have p408_184 : Has g f 408 184 (0) := freeStep h g 408 184 rfl
  have p184_408 : Has g f 184 408 (0) := back h p408_184
  have p390_326 : Has g f 390 326 (0) := freeStep h g 390 326 rfl
  have p326_390 : Has g f 326 390 (0) := back h p390_326
  have p294_166 : Has g f 294 166 (0) := freeStep h g 294 166 rfl
  have p166_294 : Has g f 166 294 (0) := back h p294_166
  have p201_89 : Has g f 201 89 (0) := freeStep h g 201 89 rfl
  have p89_201 : Has g f 89 201 (0) := back h p201_89
  have p216_202 : Has g f 216 202 (0) := freeStep h g 216 202 rfl
  have p202_216 : Has g f 202 216 (0) := back h p216_202
  have p456_232 : Has g f 456 232 (0) := freeStep h g 456 232 rfl
  have p232_456 : Has g f 232 456 (0) := back h p456_232
  have p360_232 : Has g f 360 232 (0) := freeStep h g 360 232 rfl
  have p232_360 : Has g f 232 360 (0) := back h p360_232
  have p417_353 : Has g f 417 353 (0) := freeStep h g 417 353 rfl
  have p353_417 : Has g f 353 417 (0) := back h p417_353
  have p452_228 : Has g f 452 228 (0) := freeStep h g 452 228 rfl
  have p228_452 : Has g f 228 452 (0) := back h p452_228
  have p356_228 : Has g f 356 228 (0) := freeStep h g 356 228 rfl
  have p228_356 : Has g f 228 356 (0) := back h p356_228
  have p368_340 : Has g f 368 340 (0) := freeStep h g 368 340 rfl
  have p340_368 : Has g f 340 368 (0) := back h p368_340
  have p404_340 : Has g f 404 340 (0) := freeStep h g 404 340 rfl
  have p340_404 : Has g f 340 404 (0) := back h p404_340
  have p308_180 : Has g f 308 180 (0) := freeStep h g 308 180 rfl
  have p180_308 : Has g f 180 308 (0) := back h p308_180
  have p424_396 : Has g f 424 396 (0) := freeStep h g 424 396 rfl
  have p396_424 : Has g f 396 424 (0) := back h p424_396
  have p464_240 : Has g f 464 240 (0) := freeStep h g 464 240 rfl
  have p240_464 : Has g f 240 464 (0) := back h p464_240
  have p418_354 : Has g f 418 354 (0) := freeStep h g 418 354 rfl
  have p354_418 : Has g f 354 418 (0) := back h p418_354
  have p480_452 : Has g f 480 452 (0) := freeStep h g 480 452 rfl
  have p452_480 : Has g f 452 480 (0) := back h p480_452
  have p420_356 : Has g f 420 356 (0) := freeStep h g 420 356 rfl
  have p356_420 : Has g f 356 420 (0) := back h p420_356
  have p432_368 : Has g f 432 368 (0) := freeStep h g 432 368 rfl
  have p368_432 : Has g f 368 432 (0) := back h p432_368
  have p23_30 : Has g f 23 30 (1) := first f 23 30
  have p30_23 : Has g f 30 23 (-1) := back h p23_30
  have p57_43 : Has g f 57 43 (0) := deduce h p43_15 p15_29 p29_57 rfl
  have p43_57 : Has g f 43 57 (0) := back h p57_43
  have p85_71 : Has g f 85 71 (0) := deduce h p71_15 p15_29 p29_85 rfl
  have p71_85 : Has g f 71 85 (0) := back h p85_71
  have p51_23 : Has g f 51 23 (0) := deduce h p23_15 p15_43 p43_51 rfl
  have p23_51 : Has g f 23 51 (0) := back h p51_23
  have p99_71 : Has g f 99 71 (0) := deduce h p71_15 p15_43 p43_99 rfl
  have p71_99 : Has g f 71 99 (0) := back h p99_71
  have p58_51 : Has g f 58 51 (-1) := deduce h p51_23 p23_30 p30_58 rfl
  have p51_58 : Has g f 51 58 (1) := back h p58_51
  have p46_39 : Has g f 46 39 (-1) := deduce h p39_23 p23_30 p30_46 rfl
  have p39_46 : Has g f 39 46 (1) := back h p46_39
  have p142_135 : Has g f 142 135 (-1) := deduce h p135_23 p23_30 p30_142 rfl
  have p135_142 : Has g f 135 142 (1) := back h p142_135
  have p163_135 : Has g f 163 135 (0) := deduce h p135_23 p23_51 p51_163 rfl
  have p135_163 : Has g f 135 163 (0) := back h p163_135
  have p85_83 : Has g f 85 83 (0) := deduce h p83_27 p27_29 p29_85 rfl
  have p83_85 : Has g f 83 85 (0) := back h p85_83
  have p141_139 : Has g f 141 139 (0) := deduce h p139_27 p27_29 p29_141 rfl
  have p139_141 : Has g f 139 141 (0) := back h p141_139
  have p195_139 : Has g f 195 139 (0) := deduce h p139_27 p27_83 p83_195 rfl
  have p139_195 : Has g f 139 195 (0) := back h p195_139
  have p58_57 : Has g f 58 57 (0) := deduce h p57_29 p29_30 p30_58 rfl
  have p57_58 : Has g f 57 58 (0) := back h p58_57
  have p86_85 : Has g f 86 85 (0) := deduce h p85_29 p29_30 p30_86 rfl
  have p85_86 : Has g f 85 86 (0) := back h p86_85
  have p46_45 : Has g f 46 45 (0) := deduce h p45_29 p29_30 p30_46 rfl
  have p45_46 : Has g f 45 46 (0) := back h p46_45
  have p142_141 : Has g f 142 141 (0) := deduce h p141_29 p29_30 p30_142 rfl
  have p141_142 : Has g f 141 142 (0) := back h p142_141
  have p27_43 : Has g f 27 43 (0) := deduce h p43_57 p57_29 p29_27 rfl
  have p43_27 : Has g f 43 27 (0) := back h p27_43
  have p113_85 : Has g f 113 85 (0) := deduce h p85_29 p29_57 p57_113 rfl
  have p85_113 : Has g f 85 113 (0) := back h p113_85
  have p169_141 : Has g f 169 141 (0) := deduce h p141_29 p29_57 p57_169 rfl
  have p141_169 : Has g f 141 169 (0) := back h p169_141
  have p101_45 : Has g f 101 45 (0) := deduce h p45_29 p29_85 p85_101 rfl
  have p45_101 : Has g f 45 101 (0) := back h p101_45
  have p197_141 : Has g f 197 141 (0) := deduce h p141_29 p29_85 p85_197 rfl
  have p141_197 : Has g f 141 197 (0) := back h p197_141
  have p114_86 : Has g f 114 86 (0) := deduce h p86_30 p30_58 p58_114 rfl
  have p86_114 : Has g f 86 114 (0) := back h p114_86
  have p170_142 : Has g f 170 142 (0) := deduce h p142_30 p30_58 p58_170 rfl
  have p142_170 : Has g f 142 170 (0) := back h p170_142
  have p102_46 : Has g f 102 46 (0) := deduce h p46_30 p30_86 p86_102 rfl
  have p46_102 : Has g f 46 102 (0) := back h p102_46
  have p198_142 : Has g f 198 142 (0) := deduce h p142_30 p30_86 p86_198 rfl
  have p142_198 : Has g f 142 198 (0) := back h p198_142
  have p270_263 : Has g f 270 263 (-1) := deduce h p263_39 p39_46 p46_270 rfl
  have p263_270 : Has g f 263 270 (1) := back h p270_263
  have p113_99 : Has g f 113 99 (0) := deduce h p99_43 p43_57 p57_113 rfl
  have p99_113 : Has g f 99 113 (0) := back h p113_99
  have p281_267 : Has g f 281 267 (0) := deduce h p267_43 p43_57 p57_281 rfl
  have p267_281 : Has g f 267 281 (0) := back h p281_267
  have p275_267 : Has g f 275 267 (0) := deduce h p267_43 p43_51 p51_275 rfl
  have p267_275 : Has g f 267 275 (0) := back h p275_267
  have p323_267 : Has g f 323 267 (0) := deduce h p267_43 p43_99 p99_323 rfl
  have p267_323 : Has g f 267 323 (0) := back h p323_267
  have p54_53 : Has g f 54 53 (0) := deduce h p53_45 p45_46 p46_54 rfl
  have p53_54 : Has g f 53 54 (0) := back h p54_53
  have p102_101 : Has g f 102 101 (0) := deduce h p101_45 p45_46 p46_102 rfl
  have p101_102 : Has g f 101 102 (0) := back h p102_101
  have p270_269 : Has g f 270 269 (0) := deduce h p269_45 p45_46 p46_270 rfl
  have p269_270 : Has g f 269 270 (0) := back h p270_269
  have p325_269 : Has g f 325 269 (0) := deduce h p269_45 p45_101 p101_325 rfl
  have p269_325 : Has g f 269 325 (0) := back h p325_269
  have p326_270 : Has g f 326 270 (0) := deduce h p270_46 p46_102 p102_326 rfl
  have p270_326 : Has g f 270 326 (0) := back h p326_270
  have p170_163 : Has g f 170 163 (-1) := deduce h p163_51 p51_58 p58_170 rfl
  have p163_170 : Has g f 163 170 (1) := back h p170_163
  have p282_275 : Has g f 282 275 (-1) := deduce h p275_51 p51_58 p58_282 rfl
  have p275_282 : Has g f 275 282 (1) := back h p282_275
  have p387_275 : Has g f 387 275 (0) := deduce h p275_51 p51_163 p163_387 rfl
  have p275_387 : Has g f 275 387 (0) := back h p387_275
  have p114_113 : Has g f 114 113 (0) := deduce h p113_57 p57_58 p58_114 rfl
  have p113_114 : Has g f 113 114 (0) := back h p114_113
  have p170_169 : Has g f 170 169 (0) := deduce h p169_57 p57_58 p58_170 rfl
  have p169_170 : Has g f 169 170 (0) := back h p170_169
  have p282_281 : Has g f 282 281 (0) := deduce h p281_57 p57_58 p58_282 rfl
  have p281_282 : Has g f 281 282 (0) := back h p282_281
  have p225_169 : Has g f 225 169 (0) := deduce h p169_57 p57_113 p113_225 rfl
  have p169_225 : Has g f 169 225 (0) := back h p225_169
  have p337_281 : Has g f 337 281 (0) := deduce h p281_57 p57_113 p113_337 rfl
  have p281_337 : Has g f 281 337 (0) := back h p337_281
  have p393_281 : Has g f 393 281 (0) := deduce h p281_57 p57_169 p169_393 rfl
  have p281_393 : Has g f 281 393 (0) := back h p393_281
  have p116_114 : Has g f 116 114 (0) := deduce h p114_58 p58_60 p60_116 rfl
  have p114_116 : Has g f 114 116 (0) := back h p116_114
  have p172_170 : Has g f 172 170 (0) := deduce h p170_58 p58_60 p60_172 rfl
  have p170_172 : Has g f 170 172 (0) := back h p172_170
  have p284_282 : Has g f 284 282 (0) := deduce h p282_58 p58_60 p60_284 rfl
  have p282_284 : Has g f 282 284 (0) := back h p284_282
  have p226_170 : Has g f 226 170 (0) := deduce h p170_58 p58_114 p114_226 rfl
  have p170_226 : Has g f 170 226 (0) := back h p226_170
  have p338_282 : Has g f 338 282 (0) := deduce h p282_58 p58_114 p114_338 rfl
  have p282_338 : Has g f 282 338 (0) := back h p338_282
  have p394_282 : Has g f 394 282 (0) := deduce h p282_58 p58_170 p170_394 rfl
  have p282_394 : Has g f 282 394 (0) := back h p394_282
  have p228_172 : Has g f 228 172 (0) := deduce h p172_60 p60_116 p116_228 rfl
  have p172_228 : Has g f 172 228 (0) := back h p228_172
  have p340_284 : Has g f 340 284 (0) := deduce h p284_60 p60_116 p116_340 rfl
  have p284_340 : Has g f 284 340 (0) := back h p340_284
  have p396_284 : Has g f 396 284 (0) := deduce h p284_60 p60_172 p172_396 rfl
  have p284_396 : Has g f 284 396 (0) := back h p396_284
  have p78_92 : Has g f 78 92 (0) := deduce h p92_85 p85_71 p71_78 rfl
  have p92_78 : Has g f 92 78 (0) := back h p78_92
  have p78_106 : Has g f 78 106 (0) := deduce h p106_99 p99_71 p71_78 rfl
  have p106_78 : Has g f 106 78 (0) := back h p78_106
  have p75_77 : Has g f 75 77 (0) := deduce h p77_85 p85_83 p83_75 rfl
  have p77_75 : Has g f 77 75 (0) := back h p75_77
  have p77_105 : Has g f 77 105 (0) := deduce h p105_113 p113_85 p85_77 rfl
  have p105_77 : Has g f 105 77 (0) := back h p77_105
  have p78_77 : Has g f 78 77 (0) := deduce h p77_85 p85_92 p92_78 rfl
  have p77_78 : Has g f 77 78 (0) := back h p78_77
  have p90_92 : Has g f 90 92 (0) := deduce h p92_85 p85_83 p83_90 rfl
  have p92_90 : Has g f 92 90 (0) := back h p90_92
  have p202_195 : Has g f 202 195 (0) := deduce h p195_83 p83_90 p90_202 rfl
  have p195_202 : Has g f 195 202 (0) := back h p202_195
  have p197_195 : Has g f 197 195 (0) := deduce h p195_83 p83_85 p85_197 rfl
  have p195_197 : Has g f 195 197 (0) := back h p197_195
  have p149_147 : Has g f 149 147 (0) := deduce h p147_83 p83_85 p85_149 rfl
  have p147_149 : Has g f 147 149 (0) := back h p149_147
  have p75_139 : Has g f 75 139 (0) := deduce h p139_195 p195_83 p83_75 rfl
  have p139_75 : Has g f 139 75 (0) := back h p75_139
  have p198_197 : Has g f 198 197 (0) := deduce h p197_85 p85_86 p86_198 rfl
  have p197_198 : Has g f 197 198 (0) := back h p198_197
  have p150_149 : Has g f 150 149 (0) := deduce h p149_85 p85_86 p86_150 rfl
  have p149_150 : Has g f 149 150 (0) := back h p150_149
  have p92_120 : Has g f 92 120 (0) := deduce h p120_113 p113_85 p85_92 rfl
  have p120_92 : Has g f 120 92 (0) := back h p92_120
  have p108_101 : Has g f 108 101 (0) := deduce h p101_85 p85_92 p92_108 rfl
  have p101_108 : Has g f 101 108 (0) := back h p108_101
  have p204_197 : Has g f 204 197 (0) := deduce h p197_85 p85_92 p92_204 rfl
  have p197_204 : Has g f 197 204 (0) := back h p204_197
  have p83_99 : Has g f 83 99 (0) := deduce h p99_113 p113_85 p85_83 rfl
  have p99_83 : Has g f 99 83 (0) := back h p83_99
  have p225_197 : Has g f 225 197 (0) := deduce h p197_85 p85_113 p113_225 rfl
  have p197_225 : Has g f 197 225 (0) := back h p225_197
  have p177_149 : Has g f 177 149 (0) := deduce h p149_85 p85_113 p113_177 rfl
  have p149_177 : Has g f 149 177 (0) := back h p177_149
  have p77_141 : Has g f 77 141 (0) := deduce h p141_197 p197_85 p85_77 rfl
  have p141_77 : Has g f 141 77 (0) := back h p77_141
  have p165_149 : Has g f 165 149 (0) := deduce h p149_85 p85_101 p101_165 rfl
  have p149_165 : Has g f 149 165 (0) := back h p165_149
  have p226_198 : Has g f 226 198 (0) := deduce h p198_86 p86_114 p114_226 rfl
  have p198_226 : Has g f 198 226 (0) := back h p226_198
  have p178_150 : Has g f 178 150 (0) := deduce h p150_86 p86_114 p114_178 rfl
  have p150_178 : Has g f 150 178 (0) := back h p178_150
  have p166_150 : Has g f 166 150 (0) := deduce h p150_86 p86_102 p102_166 rfl
  have p150_166 : Has g f 150 166 (0) := back h p166_150
  have p202_201 : Has g f 202 201 (0) := deduce h p201_89 p89_90 p90_202 rfl
  have p201_202 : Has g f 201 202 (0) := back h p202_201
  have p204_202 : Has g f 204 202 (0) := deduce h p202_90 p90_92 p92_204 rfl
  have p202_204 : Has g f 202 204 (0) := back h p204_202
  have p232_204 : Has g f 232 204 (0) := deduce h p204_92 p92_120 p120_232 rfl
  have p204_232 : Has g f 204 232 (0) := back h p232_204
  have p106_120 : Has g f 106 120 (0) := deduce h p120_113 p113_99 p99_106 rfl
  have p120_106 : Has g f 120 106 (0) := back h p106_120
  have p330_323 : Has g f 330 323 (0) := deduce h p323_99 p99_106 p106_330 rfl
  have p323_330 : Has g f 323 330 (0) := back h p330_323
  have p337_323 : Has g f 337 323 (0) := deduce h p323_99 p99_113 p113_337 rfl
  have p323_337 : Has g f 323 337 (0) := back h p337_323
  have p326_325 : Has g f 326 325 (0) := deduce h p325_101 p101_102 p102_326 rfl
  have p325_326 : Has g f 325 326 (0) := back h p326_325
  have p166_165 : Has g f 166 165 (0) := deduce h p165_101 p101_102 p102_166 rfl
  have p165_166 : Has g f 165 166 (0) := back h p166_165
  have p332_325 : Has g f 332 325 (0) := deduce h p325_101 p101_108 p108_332 rfl
  have p325_332 : Has g f 325 332 (0) := back h p332_325
  have p389_165 : Has g f 389 165 (0) := deduce h p165_101 p101_325 p325_389 rfl
  have p165_389 : Has g f 165 389 (0) := back h p389_165
  have p390_166 : Has g f 390 166 (0) := deduce h p166_102 p102_326 p326_390 rfl
  have p166_390 : Has g f 166 390 (0) := back h p390_166
  have p337_329 : Has g f 337 329 (0) := deduce h p329_105 p105_113 p113_337 rfl
  have p329_337 : Has g f 329 337 (0) := back h p337_329
  have p106_105 : Has g f 106 105 (0) := deduce h p105_113 p113_120 p120_106 rfl
  have p105_106 : Has g f 105 106 (0) := back h p106_105
  have p344_330 : Has g f 344 330 (0) := deduce h p330_106 p106_120 p120_344 rfl
  have p330_344 : Has g f 330 344 (0) := back h p344_330
  have p226_225 : Has g f 226 225 (0) := deduce h p225_113 p113_114 p114_226 rfl
  have p225_226 : Has g f 225 226 (0) := back h p226_225
  have p338_337 : Has g f 338 337 (0) := deduce h p337_113 p113_114 p114_338 rfl
  have p337_338 : Has g f 337 338 (0) := back h p338_337
  have p178_177 : Has g f 178 177 (0) := deduce h p177_113 p113_114 p114_178 rfl
  have p177_178 : Has g f 177 178 (0) := back h p178_177
  have p232_225 : Has g f 232 225 (0) := deduce h p225_113 p113_120 p120_232 rfl
  have p225_232 : Has g f 225 232 (0) := back h p232_225
  have p344_337 : Has g f 344 337 (0) := deduce h p337_113 p113_120 p120_344 rfl
  have p337_344 : Has g f 337 344 (0) := back h p344_337
  have p105_169 : Has g f 105 169 (0) := deduce h p169_225 p225_113 p113_105 rfl
  have p169_105 : Has g f 169 105 (0) := back h p105_169
  have p449_337 : Has g f 449 337 (0) := deduce h p337_113 p113_225 p225_449 rfl
  have p337_449 : Has g f 337 449 (0) := back h p449_337
  have p401_177 : Has g f 401 177 (0) := deduce h p177_113 p113_337 p337_401 rfl
  have p177_401 : Has g f 177 401 (0) := back h p401_177
  have p228_226 : Has g f 228 226 (0) := deduce h p226_114 p114_116 p116_228 rfl
  have p226_228 : Has g f 226 228 (0) := back h p228_226
  have p340_338 : Has g f 340 338 (0) := deduce h p338_114 p114_116 p116_340 rfl
  have p338_340 : Has g f 338 340 (0) := back h p340_338
  have p180_178 : Has g f 180 178 (0) := deduce h p178_114 p114_116 p116_180 rfl
  have p178_180 : Has g f 178 180 (0) := back h p180_178
  have p450_338 : Has g f 450 338 (0) := deduce h p338_114 p114_226 p226_450 rfl
  have p338_450 : Has g f 338 450 (0) := back h p450_338
  have p402_178 : Has g f 402 178 (0) := deduce h p178_114 p114_338 p338_402 rfl
  have p178_402 : Has g f 178 402 (0) := back h p402_178
  have p452_340 : Has g f 452 340 (0) := deduce h p340_116 p116_228 p228_452 rfl
  have p340_452 : Has g f 340 452 (0) := back h p452_340
  have p404_180 : Has g f 404 180 (0) := deduce h p180_116 p116_340 p340_404 rfl
  have p180_404 : Has g f 180 404 (0) := back h p404_180
  have p456_344 : Has g f 456 344 (0) := deduce h p344_120 p120_232 p232_456 rfl
  have p344_456 : Has g f 344 456 (0) := back h p456_344
  have p153_209 : Has g f 153 209 (0) := deduce h p209_195 p195_139 p139_153 rfl
  have p209_153 : Has g f 209 153 (0) := back h p153_209
  have p156_184 : Has g f 156 184 (0) := deduce h p184_170 p170_142 p142_156 rfl
  have p184_156 : Has g f 184 156 (0) := back h p156_184
  have p156_212 : Has g f 156 212 (0) := deduce h p212_198 p198_142 p142_156 rfl
  have p212_156 : Has g f 212 156 (0) := back h p156_212
  have p278_277 : Has g f 278 277 (0) := deduce h p277_149 p149_150 p150_278 rfl
  have p277_278 : Has g f 277 278 (0) := back h p278_277
  have p305_277 : Has g f 305 277 (0) := deduce h p277_149 p149_177 p177_305 rfl
  have p277_305 : Has g f 277 305 (0) := back h p305_277
  have p293_277 : Has g f 293 277 (0) := deduce h p277_149 p149_165 p165_293 rfl
  have p277_293 : Has g f 277 293 (0) := back h p293_277
  have p306_278 : Has g f 306 278 (0) := deduce h p278_150 p150_178 p178_306 rfl
  have p278_306 : Has g f 278 306 (0) := back h p306_278
  have p294_278 : Has g f 294 278 (0) := deduce h p278_150 p150_166 p166_294 rfl
  have p278_294 : Has g f 278 294 (0) := back h p294_278
  have p154_210 : Has g f 154 210 (0) := deduce h p210_226 p226_170 p170_154 rfl
  have p210_154 : Has g f 210 154 (0) := back h p154_210
  have p156_154 : Has g f 156 154 (0) := deduce h p154_170 p170_184 p184_156 rfl
  have p154_156 : Has g f 154 156 (0) := back h p156_154
  have p394_387 : Has g f 394 387 (-1) := deduce h p387_163 p163_170 p170_394 rfl
  have p387_394 : Has g f 387 394 (1) := back h p394_387
  have p298_291 : Has g f 298 291 (-1) := deduce h p291_163 p163_170 p170_298 rfl
  have p291_298 : Has g f 291 298 (1) := back h p298_291
  have p390_389 : Has g f 390 389 (0) := deduce h p389_165 p165_166 p166_390 rfl
  have p389_390 : Has g f 389 390 (0) := back h p390_389
  have p294_293 : Has g f 294 293 (0) := deduce h p293_165 p165_166 p166_294 rfl
  have p293_294 : Has g f 293 294 (0) := back h p294_293
  have p277_389 : Has g f 277 389 (0) := deduce h p389_165 p165_149 p149_277 rfl
  have p389_277 : Has g f 389 277 (0) := back h p277_389
  have p278_390 : Has g f 278 390 (0) := deduce h p390_166 p166_150 p150_278 rfl
  have p390_278 : Has g f 390 278 (0) := back h p278_390
  have p394_393 : Has g f 394 393 (0) := deduce h p393_169 p169_170 p170_394 rfl
  have p393_394 : Has g f 393 394 (0) := back h p394_393
  have p298_297 : Has g f 298 297 (0) := deduce h p297_169 p169_170 p170_298 rfl
  have p297_298 : Has g f 297 298 (0) := back h p298_297
  have p449_393 : Has g f 449 393 (0) := deduce h p393_169 p169_225 p225_449 rfl
  have p393_449 : Has g f 393 449 (0) := back h p449_393
  have p353_297 : Has g f 353 297 (0) := deduce h p297_169 p169_225 p225_353 rfl
  have p297_353 : Has g f 297 353 (0) := back h p353_297
  have p396_394 : Has g f 396 394 (0) := deduce h p394_170 p170_172 p172_396 rfl
  have p394_396 : Has g f 394 396 (0) := back h p396_394
  have p300_298 : Has g f 300 298 (0) := deduce h p298_170 p170_172 p172_300 rfl
  have p298_300 : Has g f 298 300 (0) := back h p300_298
  have p184_240 : Has g f 184 240 (0) := deduce h p240_226 p226_170 p170_184 rfl
  have p240_184 : Has g f 240 184 (0) := back h p184_240
  have p408_394 : Has g f 408 394 (0) := deduce h p394_170 p170_184 p184_408 rfl
  have p394_408 : Has g f 394 408 (0) := back h p408_394
  have p450_394 : Has g f 450 394 (0) := deduce h p394_170 p170_226 p226_450 rfl
  have p394_450 : Has g f 394 450 (0) := back h p450_394
  have p354_298 : Has g f 354 298 (0) := deduce h p298_170 p170_226 p226_354 rfl
  have p298_354 : Has g f 298 354 (0) := back h p354_298
  have p154_282 : Has g f 154 282 (0) := deduce h p282_394 p394_170 p170_154 rfl
  have p282_154 : Has g f 282 154 (0) := back h p154_282
  have p452_396 : Has g f 452 396 (0) := deduce h p396_172 p172_228 p228_452 rfl
  have p396_452 : Has g f 396 452 (0) := back h p452_396
  have p356_300 : Has g f 356 300 (0) := deduce h p300_172 p172_228 p228_356 rfl
  have p300_356 : Has g f 300 356 (0) := back h p356_300
  have p402_401 : Has g f 402 401 (0) := deduce h p401_177 p177_178 p178_402 rfl
  have p401_402 : Has g f 401 402 (0) := back h p402_401
  have p306_305 : Has g f 306 305 (0) := deduce h p305_177 p177_178 p178_306 rfl
  have p305_306 : Has g f 305 306 (0) := back h p306_305
  have p404_402 : Has g f 404 402 (0) := deduce h p402_178 p178_180 p180_404 rfl
  have p402_404 : Has g f 402 404 (0) := back h p404_402
  have p308_306 : Has g f 308 306 (0) := deduce h p306_178 p178_180 p180_308 rfl
  have p306_308 : Has g f 306 308 (0) := back h p308_306
  have p464_408 : Has g f 464 408 (0) := deduce h p408_184 p184_240 p240_464 rfl
  have p408_464 : Has g f 408 464 (0) := back h p464_408
  have p216_209 : Has g f 216 209 (0) := deduce h p209_195 p195_202 p202_216 rfl
  have p209_216 : Has g f 209 216 (0) := back h p216_209
  have p212_240 : Has g f 212 240 (0) := deduce h p240_226 p226_198 p198_212 rfl
  have p240_212 : Has g f 240 212 (0) := back h p212_240
  have p201_209 : Has g f 201 209 (0) := deduce h p209_216 p216_202 p202_201 rfl
  have p209_201 : Has g f 209 201 (0) := back h p201_209
  have p212_210 : Has g f 212 210 (0) := deduce h p210_226 p226_240 p240_212 rfl
  have p210_212 : Has g f 210 212 (0) := back h p212_210
  have p450_449 : Has g f 450 449 (0) := deduce h p449_225 p225_226 p226_450 rfl
  have p449_450 : Has g f 449 450 (0) := back h p450_449
  have p354_353 : Has g f 354 353 (0) := deduce h p353_225 p225_226 p226_354 rfl
  have p353_354 : Has g f 353 354 (0) := back h p354_353
  have p456_449 : Has g f 456 449 (0) := deduce h p449_225 p225_232 p232_456 rfl
  have p449_456 : Has g f 449 456 (0) := back h p456_449
  have p360_353 : Has g f 360 353 (0) := deduce h p353_225 p225_232 p232_360 rfl
  have p353_360 : Has g f 353 360 (0) := back h p360_353
  have p452_450 : Has g f 452 450 (0) := deduce h p450_226 p226_228 p228_452 rfl
  have p450_452 : Has g f 450 452 (0) := back h p452_450
  have p356_354 : Has g f 356 354 (0) := deduce h p354_226 p226_228 p228_356 rfl
  have p354_356 : Has g f 354 356 (0) := back h p356_354
  have p464_450 : Has g f 464 450 (0) := deduce h p450_226 p226_240 p240_464 rfl
  have p450_464 : Has g f 450 464 (0) := back h p464_450
  have p210_338 : Has g f 210 338 (0) := deduce h p338_450 p450_226 p226_210 rfl
  have p338_210 : Has g f 338 210 (0) := back h p210_338
  have p312_368 : Has g f 312 368 (0) := deduce h p368_340 p340_284 p284_312 rfl
  have p368_312 : Has g f 368 312 (0) := back h p312_368
  have p312_424 : Has g f 312 424 (0) := deduce h p424_396 p396_284 p284_312 rfl
  have p424_312 : Has g f 424 312 (0) := back h p312_424
  have p330_329 : Has g f 330 329 (0) := deduce h p329_337 p337_344 p344_330 rfl
  have p329_330 : Has g f 329 330 (0) := back h p330_329
  have p329_393 : Has g f 329 393 (0) := deduce h p393_449 p449_337 p337_329 rfl
  have p393_329 : Has g f 393 329 (0) := back h p329_393
  have p368_480 : Has g f 368 480 (0) := deduce h p480_452 p452_340 p340_368 rfl
  have p480_368 : Has g f 480 368 (0) := back h p368_480
  have p432_404 : Has g f 432 404 (0) := deduce h p404_340 p340_368 p368_432 rfl
  have p404_432 : Has g f 404 432 (0) := back h p432_404
  have p418_417 : Has g f 418 417 (0) := deduce h p417_353 p353_354 p354_418 rfl
  have p417_418 : Has g f 417 418 (0) := back h p418_417
  have p420_418 : Has g f 420 418 (0) := deduce h p418_354 p354_356 p356_420 rfl
  have p418_420 : Has g f 418 420 (0) := back h p420_418
  have p424_480 : Has g f 424 480 (0) := deduce h p480_452 p452_396 p396_424 rfl
  have p480_424 : Has g f 480 424 (0) := back h p424_480
  have p45_43 : Has g f 45 43 (0) := deduce h p43_27 p27_29 p29_45 rfl
  have p43_45 : Has g f 43 45 (0) := back h p45_43
  have p53_51 : Has g f 53 51 (0) := deduce h p51_43 p43_45 p45_53 rfl
  have p51_53 : Has g f 51 53 (0) := back h p53_51
  have p101_99 : Has g f 101 99 (0) := deduce h p99_43 p43_45 p45_101 rfl
  have p99_101 : Has g f 99 101 (0) := back h p101_99
  have p269_267 : Has g f 269 267 (0) := deduce h p267_43 p43_45 p45_269 rfl
  have p267_269 : Has g f 267 269 (0) := back h p269_267
  have p60_53 : Has g f 60 53 (-1) := deduce h p53_51 p51_58 p58_60 rfl
  have p53_60 : Has g f 53 60 (1) := back h p60_53
  have p147_139 : Has g f 147 139 (0) := deduce h p139_75 p75_83 p83_147 rfl
  have p139_147 : Has g f 139 147 (0) := back h p147_139
  have p78_86 : Has g f 78 86 (0) := deduce h p86_85 p85_77 p77_78 rfl
  have p86_78 : Has g f 86 78 (0) := back h p78_86
  have p78_142 : Has g f 78 142 (0) := deduce h p142_141 p141_77 p77_78 rfl
  have p142_78 : Has g f 142 78 (0) := back h p78_142
  have p149_141 : Has g f 149 141 (0) := deduce h p141_77 p77_85 p85_149 rfl
  have p141_149 : Has g f 141 149 (0) := back h p149_141
  have p92_156 : Has g f 92 156 (0) := deduce h p156_142 p142_78 p78_92 rfl
  have p156_92 : Has g f 156 92 (0) := back h p92_156
  have p106_114 : Has g f 106 114 (0) := deduce h p114_86 p86_78 p78_106 rfl
  have p114_106 : Has g f 114 106 (0) := back h p106_114
  have p106_170 : Has g f 106 170 (0) := deduce h p170_142 p142_78 p78_106 rfl
  have p170_106 : Has g f 170 106 (0) := back h p106_170
  have p150_142 : Has g f 150 142 (0) := deduce h p142_78 p78_86 p86_150 rfl
  have p142_150 : Has g f 142 150 (0) := back h p150_142
  have p90_106 : Has g f 90 106 (0) := deduce h p106_99 p99_83 p83_90 rfl
  have p106_90 : Has g f 106 90 (0) := back h p90_106
  have p156_149 : Has g f 156 149 (0) := deduce h p149_85 p85_92 p92_156 rfl
  have p149_156 : Has g f 149 156 (0) := back h p156_149
  have p105_89 : Has g f 105 89 (0) := deduce h p89_90 p90_106 p106_105 rfl
  have p89_105 : Has g f 89 105 (0) := back h p105_89
  have p108_106 : Has g f 108 106 (0) := deduce h p106_90 p90_92 p92_108 rfl
  have p106_108 : Has g f 106 108 (0) := back h p108_106
  have p154_90 : Has g f 154 90 (0) := deduce h p90_92 p92_156 p156_154 rfl
  have p90_154 : Has g f 90 154 (0) := back h p154_90
  have p120_184 : Has g f 120 184 (0) := deduce h p184_156 p156_92 p92_120 rfl
  have p184_120 : Has g f 184 120 (0) := back h p120_184
  have p163_99 : Has g f 163 99 (1) := deduce h p99_106 p106_170 p170_163 rfl
  have p99_163 : Has g f 99 163 (-1) := back h p163_99
  have p325_323 : Has g f 325 323 (0) := deduce h p323_99 p99_101 p101_325 rfl
  have p323_325 : Has g f 323 325 (0) := back h p325_323
  have p165_163 : Has g f 165 163 (-1) := deduce h p163_99 p99_101 p101_165 rfl
  have p163_165 : Has g f 163 165 (1) := back h p165_163
  have p177_163 : Has g f 177 163 (-1) := deduce h p163_99 p99_113 p113_177 rfl
  have p163_177 : Has g f 163 177 (1) := back h p177_163
  have p323_387 : Has g f 323 387 (-1) := deduce h p387_163 p163_99 p99_323 rfl
  have p387_323 : Has g f 387 323 (1) := back h p323_387
  have p177_169 : Has g f 177 169 (0) := deduce h p169_105 p105_113 p113_177 rfl
  have p169_177 : Has g f 169 177 (0) := back h p177_169
  have p108_116 : Has g f 108 116 (0) := deduce h p116_114 p114_106 p106_108 rfl
  have p116_108 : Has g f 116 108 (0) := back h p108_116
  have p332_330 : Has g f 332 330 (0) := deduce h p330_106 p106_108 p108_332 rfl
  have p330_332 : Has g f 330 332 (0) := back h p332_330
  have p108_172 : Has g f 108 172 (0) := deduce h p172_170 p170_106 p106_108 rfl
  have p172_108 : Has g f 172 108 (0) := back h p108_172
  have p338_330 : Has g f 338 330 (0) := deduce h p330_106 p106_114 p114_338 rfl
  have p330_338 : Has g f 330 338 (0) := back h p338_330
  have p178_170 : Has g f 178 170 (0) := deduce h p170_106 p106_114 p114_178 rfl
  have p170_178 : Has g f 170 178 (0) := back h p178_170
  have p330_394 : Has g f 330 394 (0) := deduce h p394_170 p170_106 p106_330 rfl
  have p394_330 : Has g f 394 330 (0) := back h p330_394
  have p340_332 : Has g f 340 332 (0) := deduce h p332_108 p108_116 p116_340 rfl
  have p332_340 : Has g f 332 340 (0) := back h p340_332
  have p180_172 : Has g f 180 172 (0) := deduce h p172_108 p108_116 p116_180 rfl
  have p172_180 : Has g f 172 180 (0) := back h p180_172
  have p332_396 : Has g f 332 396 (0) := deduce h p396_172 p172_108 p108_332 rfl
  have p396_332 : Has g f 396 332 (0) := back h p332_396
  have p184_177 : Has g f 184 177 (0) := deduce h p177_113 p113_120 p120_184 rfl
  have p177_184 : Has g f 177 184 (0) := back h p184_177
  have p344_408 : Has g f 344 408 (0) := deduce h p408_184 p184_120 p120_344 rfl
  have p408_344 : Has g f 408 344 (0) := back h p344_408
  have p149_135 : Has g f 149 135 (-1) := deduce h p135_142 p142_156 p156_149 rfl
  have p135_149 : Has g f 135 149 (1) := back h p149_135
  have p147_154 : Has g f 147 154 (0) := deduce h p154_156 p156_149 p149_147 rfl
  have p154_147 : Has g f 154 147 (0) := back h p147_154
  have p163_147 : Has g f 163 147 (1) := deduce h p147_154 p154_170 p170_163 rfl
  have p147_163 : Has g f 147 163 (-1) := back h p163_147
  have p275_147 : Has g f 275 147 (1) := deduce h p147_154 p154_282 p282_275 rfl
  have p147_275 : Has g f 147 275 (-1) := back h p275_147
  have p277_275 : Has g f 277 275 (-1) := deduce h p275_147 p147_149 p149_277 rfl
  have p275_277 : Has g f 275 277 (1) := back h p277_275
  have p291_275 : Has g f 291 275 (0) := deduce h p275_147 p147_163 p163_291 rfl
  have p275_291 : Has g f 275 291 (0) := back h p291_275
  have p156_172 : Has g f 156 172 (0) := deduce h p172_170 p170_154 p154_156 rfl
  have p172_156 : Has g f 172 156 (0) := back h p156_172
  have p156_284 : Has g f 156 284 (0) := deduce h p284_282 p282_154 p154_156 rfl
  have p284_156 : Has g f 284 156 (0) := back h p156_284
  have p298_282 : Has g f 298 282 (0) := deduce h p282_154 p154_170 p170_298 rfl
  have p282_298 : Has g f 282 298 (0) := back h p298_282
  have p184_312 : Has g f 184 312 (0) := deduce h p312_284 p284_156 p156_184 rfl
  have p312_184 : Has g f 312 184 (0) := back h p184_312
  have p212_228 : Has g f 212 228 (0) := deduce h p228_172 p172_156 p156_212 rfl
  have p228_212 : Has g f 228 212 (0) := back h p212_228
  have p212_340 : Has g f 212 340 (0) := deduce h p340_284 p284_156 p156_212 rfl
  have p340_212 : Has g f 340 212 (0) := back h p212_340
  have p300_284 : Has g f 300 284 (0) := deduce h p284_156 p156_172 p172_300 rfl
  have p284_300 : Has g f 284 300 (0) := back h p300_284
  have p172_165 : Has g f 172 165 (0) := deduce h p165_163 p163_170 p170_172 rfl
  have p165_172 : Has g f 165 172 (0) := back h p172_165
  have p389_387 : Has g f 389 387 (-1) := deduce h p387_163 p163_165 p165_389 rfl
  have p387_389 : Has g f 387 389 (1) := back h p389_387
  have p293_291 : Has g f 293 291 (-1) := deduce h p291_163 p163_165 p165_293 rfl
  have p291_293 : Has g f 291 293 (1) := back h p293_291
  have p401_387 : Has g f 401 387 (-1) := deduce h p387_163 p163_177 p177_401 rfl
  have p387_401 : Has g f 387 401 (1) := back h p401_387
  have p305_291 : Has g f 305 291 (-1) := deduce h p291_163 p163_177 p177_305 rfl
  have p291_305 : Has g f 291 305 (1) := back h p305_291
  have p396_389 : Has g f 396 389 (0) := deduce h p389_165 p165_172 p172_396 rfl
  have p389_396 : Has g f 389 396 (0) := back h p396_389
  have p300_293 : Has g f 300 293 (0) := deduce h p293_165 p165_172 p172_300 rfl
  have p293_300 : Has g f 293 300 (0) := back h p300_293
  have p401_393 : Has g f 401 393 (0) := deduce h p393_169 p169_177 p177_401 rfl
  have p393_401 : Has g f 393 401 (0) := back h p401_393
  have p305_297 : Has g f 305 297 (0) := deduce h p297_169 p169_177 p177_305 rfl
  have p297_305 : Has g f 297 305 (0) := back h p305_297
  have p312_298 : Has g f 312 298 (0) := deduce h p298_170 p170_184 p184_312 rfl
  have p298_312 : Has g f 298 312 (0) := back h p312_298
  have p402_394 : Has g f 402 394 (0) := deduce h p394_170 p170_178 p178_402 rfl
  have p394_402 : Has g f 394 402 (0) := back h p402_394
  have p306_298 : Has g f 306 298 (0) := deduce h p298_170 p170_178 p178_306 rfl
  have p298_306 : Has g f 298 306 (0) := back h p306_298
  have p404_396 : Has g f 404 396 (0) := deduce h p396_172 p172_180 p180_404 rfl
  have p396_404 : Has g f 396 404 (0) := back h p404_396
  have p308_300 : Has g f 308 300 (0) := deduce h p300_172 p172_180 p180_308 rfl
  have p300_308 : Has g f 300 308 (0) := back h p308_300
  have p408_401 : Has g f 408 401 (0) := deduce h p401_177 p177_184 p184_408 rfl
  have p401_408 : Has g f 401 408 (0) := back h p408_401
  have p312_305 : Has g f 312 305 (0) := deduce h p305_177 p177_184 p184_312 rfl
  have p305_312 : Has g f 305 312 (0) := back h p312_305
  have p240_368 : Has g f 240 368 (0) := deduce h p368_312 p312_184 p184_240 rfl
  have p368_240 : Has g f 368 240 (0) := back h p240_368
  have p354_338 : Has g f 354 338 (0) := deduce h p338_210 p210_226 p226_354 rfl
  have p338_354 : Has g f 338 354 (0) := back h p354_338
  have p356_340 : Has g f 356 340 (0) := deduce h p340_212 p212_228 p228_356 rfl
  have p340_356 : Has g f 340 356 (0) := back h p356_340
  have p368_354 : Has g f 368 354 (0) := deduce h p354_226 p226_240 p240_368 rfl
  have p354_368 : Has g f 354 368 (0) := back h p368_354
  have p269_277 : Has g f 269 277 (1) := deduce h p277_275 p275_267 p267_269 rfl
  have p277_269 : Has g f 277 269 (-1) := back h p269_277
  have p270_278 : Has g f 270 278 (1) := deduce h p278_277 p277_269 p269_270 rfl
  have p278_270 : Has g f 278 270 (-1) := back h p270_278
  have p269_297 : Has g f 269 297 (1) := deduce h p297_305 p305_277 p277_269 rfl
  have p297_269 : Has g f 297 269 (-1) := back h p269_297
  have p353_325 : Has g f 353 325 (-1) := deduce h p325_269 p269_297 p297_353 rfl
  have p325_353 : Has g f 325 353 (1) := back h p353_325
  have p270_298 : Has g f 270 298 (1) := deduce h p298_306 p306_278 p278_270 rfl
  have p298_270 : Has g f 298 270 (-1) := back h p270_298
  have p354_326 : Has g f 354 326 (-1) := deduce h p326_270 p270_298 p298_354 rfl
  have p326_354 : Has g f 326 354 (1) := back h p354_326
  have p284_277 : Has g f 284 277 (0) := deduce h p277_275 p275_282 p282_284 rfl
  have p277_284 : Has g f 277 284 (0) := back h p284_277
  have p297_281 : Has g f 297 281 (0) := deduce h p281_282 p282_298 p298_297 rfl
  have p281_297 : Has g f 281 297 (0) := back h p297_281
  have p337_353 : Has g f 337 353 (0) := deduce h p353_297 p297_281 p281_337 rfl
  have p353_337 : Has g f 353 337 (0) := back h p337_353
  have p332_360 : Has g f 332 360 (1) := deduce h p360_353 p353_325 p325_332 rfl
  have p360_332 : Has g f 360 332 (-1) := back h p332_360
  have p417_389 : Has g f 417 389 (-1) := deduce h p389_325 p325_353 p353_417 rfl
  have p389_417 : Has g f 389 417 (1) := back h p417_389
  have p326_340 : Has g f 326 340 (1) := deduce h p340_368 p368_354 p354_326 rfl
  have p340_326 : Has g f 340 326 (-1) := back h p326_340
  have p404_390 : Has g f 404 390 (-1) := deduce h p390_326 p326_340 p340_404 rfl
  have p390_404 : Has g f 390 404 (1) := back h p404_390
  have p418_390 : Has g f 418 390 (-1) := deduce h p390_326 p326_354 p354_418 rfl
  have p390_418 : Has g f 390 418 (1) := back h p418_390
  have p360_368 : Has g f 360 368 (-1) := deduce h p368_340 p340_332 p332_360 rfl
  have p368_360 : Has g f 368 360 (1) := back h p360_368
  have p360_424 : Has g f 360 424 (-1) := deduce h p424_396 p396_332 p332_360 rfl
  have p424_360 : Has g f 424 360 (1) := back h p360_424
  have p344_360 : Has g f 344 360 (0) := deduce h p360_353 p353_337 p337_344 rfl
  have p360_344 : Has g f 360 344 (0) := back h p344_360
  have p417_401 : Has g f 417 401 (0) := deduce h p401_337 p337_353 p353_417 rfl
  have p401_417 : Has g f 401 417 (0) := back h p417_401
  have p418_402 : Has g f 418 402 (0) := deduce h p402_338 p338_354 p354_418 rfl
  have p402_418 : Has g f 402 418 (0) := back h p418_402
  have p420_404 : Has g f 420 404 (0) := deduce h p404_340 p340_356 p356_420 rfl
  have p404_420 : Has g f 404 420 (0) := back h p420_404
  have p424_408 : Has g f 424 408 (1) := deduce h p408_344 p344_360 p360_424 rfl
  have p408_424 : Has g f 408 424 (-1) := back h p424_408
  have p424_417 : Has g f 424 417 (1) := deduce h p417_353 p353_360 p360_424 rfl
  have p417_424 : Has g f 417 424 (-1) := back h p424_417
  have p432_418 : Has g f 432 418 (0) := deduce h p418_354 p354_368 p368_432 rfl
  have p418_432 : Has g f 418 432 (0) := back h p432_418
  have p432_424 : Has g f 432 424 (0) := deduce h p424_360 p360_368 p368_432 rfl
  have p424_432 : Has g f 424 432 (0) := back h p432_424
  have p464_480 : Has g f 464 480 (-1) := deduce h p480_424 p424_408 p408_464 rfl
  have p480_464 : Has g f 480 464 (1) := back h p464_480
  have p53_277 : Has g f 53 277 (1) := deduce h p277_269 p269_45 p45_53 rfl
  have p277_53 : Has g f 277 53 (-1) := back h p53_277
  have p60_46 : Has g f 60 46 (-1) := deduce h p46_45 p45_53 p53_60 rfl
  have p46_60 : Has g f 46 60 (1) := back h p60_46
  have p116_102 : Has g f 116 102 (-1) := deduce h p102_46 p46_60 p60_116 rfl
  have p102_116 : Has g f 102 116 (1) := back h p116_102
  have p284_270 : Has g f 284 270 (-1) := deduce h p270_46 p46_60 p60_284 rfl
  have p270_284 : Has g f 270 284 (1) := back h p284_270
  have p54_278 : Has g f 54 278 (1) := deduce h p278_270 p270_46 p46_54 rfl
  have p278_54 : Has g f 278 54 (-1) := back h p54_278
  have p53_165 : Has g f 53 165 (1) := deduce h p165_163 p163_51 p51_53 rfl
  have p165_53 : Has g f 165 53 (-1) := back h p53_165
  have p54_166 : Has g f 54 166 (1) := deduce h p166_165 p165_53 p53_54 rfl
  have p166_54 : Has g f 166 54 (-1) := back h p54_166
  have p135_71 : Has g f 135 71 (1) := deduce h p71_78 p78_142 p142_135 rfl
  have p71_135 : Has g f 71 135 (-1) := back h p135_71
  have p180_166 : Has g f 180 166 (-1) := deduce h p166_102 p102_116 p116_180 rfl
  have p166_180 : Has g f 166 180 (1) := back h p180_166
  have p267_139 : Has g f 267 139 (1) := deduce h p139_147 p147_275 p275_267 rfl
  have p139_267 : Has g f 139 267 (-1) := back h p267_139
  have p195_323 : Has g f 195 323 (-1) := deduce h p323_267 p267_139 p139_195 rfl
  have p323_195 : Has g f 323 195 (1) := back h p195_323
  have p269_141 : Has g f 269 141 (1) := deduce h p141_169 p169_297 p297_269 rfl
  have p141_269 : Has g f 141 269 (-1) := back h p269_141
  have p197_325 : Has g f 197 325 (-1) := deduce h p325_269 p269_141 p141_197 rfl
  have p325_197 : Has g f 325 197 (1) := back h p197_325
  have p270_142 : Has g f 270 142 (1) := deduce h p142_156 p156_284 p284_270 rfl
  have p142_270 : Has g f 142 270 (-1) := back h p270_142
  have p198_326 : Has g f 198 326 (-1) := deduce h p326_270 p270_142 p142_198 rfl
  have p326_198 : Has g f 326 198 (1) := back h p198_326
  have p308_294 : Has g f 308 294 (-1) := deduce h p294_166 p166_180 p180_308 rfl
  have p294_308 : Has g f 294 308 (1) := back h p308_294
  have p202_330 : Has g f 202 330 (-1) := deduce h p330_323 p323_195 p195_202 rfl
  have p330_202 : Has g f 330 202 (1) := back h p202_330
  have p209_337 : Has g f 209 337 (-1) := deduce h p337_323 p323_195 p195_209 rfl
  have p337_209 : Has g f 337 209 (1) := back h p209_337
  have p204_332 : Has g f 204 332 (-1) := deduce h p332_325 p325_197 p197_204 rfl
  have p332_204 : Has g f 332 204 (1) := back h p204_332
  have p329_201 : Has g f 329 201 (1) := deduce h p201_202 p202_330 p330_329 rfl
  have p201_329 : Has g f 201 329 (-1) := back h p329_201
  have p216_344 : Has g f 216 344 (-1) := deduce h p344_330 p330_202 p202_216 rfl
  have p344_216 : Has g f 344 216 (1) := back h p216_344
  have p202_210 : Has g f 202 210 (-1) := deduce h p210_338 p338_330 p330_202 rfl
  have p210_202 : Has g f 210 202 (1) := back h p202_210
  have p204_212 : Has g f 204 212 (-1) := deduce h p212_340 p340_332 p332_204 rfl
  have p212_204 : Has g f 212 204 (1) := back h p204_212
  have p209_210 : Has g f 209 210 (-1) := deduce h p210_338 p338_337 p337_209 rfl
  have p210_209 : Has g f 210 209 (1) := back h p209_210
  have p209_225 : Has g f 209 225 (-1) := deduce h p225_353 p353_337 p337_209 rfl
  have p225_209 : Has g f 225 209 (1) := back h p209_225
  have p216_232 : Has g f 216 232 (-1) := deduce h p232_360 p360_344 p344_216 rfl
  have p232_216 : Has g f 232 216 (1) := back h p216_232
  have p232_240 : Has g f 232 240 (-1) := deduce h p240_368 p368_360 p360_232 rfl
  have p240_232 : Has g f 240 232 (1) := back h p232_240
  have p277_263 : Has g f 277 263 (-2) := deduce h p263_270 p270_284 p284_277 rfl
  have p263_277 : Has g f 263 277 (2) := back h p277_263
  have p291_263 : Has g f 291 263 (-1) := deduce h p263_270 p270_298 p298_291 rfl
  have p263_291 : Has g f 263 291 (1) := back h p291_263
  have p305_417 : Has g f 305 417 (1) := deduce h p417_389 p389_277 p277_305 rfl
  have p417_305 : Has g f 417 305 (-1) := back h p305_417
  have p306_418 : Has g f 306 418 (1) := deduce h p418_390 p390_278 p278_306 rfl
  have p418_306 : Has g f 418 306 (-1) := back h p306_418
  have p308_420 : Has g f 308 420 (1) := deduce h p420_418 p418_306 p306_308 rfl
  have p420_308 : Has g f 420 308 (-1) := back h p308_420
  have p53_39 : Has g f 53 39 (-1) := deduce h p39_46 p46_60 p60_53 rfl
  have p39_53 : Has g f 39 53 (1) := back h p53_39
  have p263_135 : Has g f 263 135 (1) := deduce h p135_142 p142_270 p270_263 rfl
  have p135_263 : Has g f 135 263 (-1) := back h p263_135
  have p153_281 : Has g f 153 281 (-1) := deduce h p281_267 p267_139 p139_153 rfl
  have p281_153 : Has g f 281 153 (1) := back h p153_281
  have p153_154 : Has g f 153 154 (-1) := deduce h p154_210 p210_209 p209_153 rfl
  have p154_153 : Has g f 154 153 (1) := back h p153_154
  have p169_153 : Has g f 169 153 (1) := deduce h p153_154 p154_170 p170_169 rfl
  have p153_169 : Has g f 153 169 (-1) := back h p169_153
  have p464_456 : Has g f 464 456 (1) := deduce h p456_232 p232_240 p240_464 rfl
  have p456_464 : Has g f 456 464 (-1) := back h p464_456
  have p153_89 : Has g f 153 89 (-1) := deduce h p89_90 p90_154 p154_153 rfl
  have p89_153 : Has g f 89 153 (1) := back h p153_89
  have p75_89 : Has g f 75 89 (-1) := deduce h p89_153 p153_139 p139_75 rfl
  have p89_75 : Has g f 89 75 (1) := back h p75_89
  have g15 : GoodAt f g 15 :=
    ⟨(consAll (x := 23) (p := (fun v : Nat => ∃ n : Int, Has g f 15 v n)) (Exists.intro (0) p15_23)
    (consAll (x := 29) (p := (fun v : Nat => ∃ n : Int, Has g f 15 v n)) (Exists.intro (0) p15_29)
    (consAll (x := 43) (p := (fun v : Nat => ∃ n : Int, Has g f 15 v n)) (Exists.intro (0) p15_43)
    (consAll (x := 71) (p := (fun v : Nat => ∃ n : Int, Has g f 15 v n)) (Exists.intro (0) p15_71)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 15 v n))))))),
    (consAll (x := (23,30,29)) (p := (fun e : Nat × Nat × Nat => circuit f 15 e.1 e.2.1 e.2.2 = g)) (makeTurn p15_23 p23_30 p30_29 p29_15 rfl)
    (consAll (x := (23,135,71)) (p := (fun e : Nat × Nat × Nat => circuit f 15 e.1 e.2.1 e.2.2 = g)) (makeTurn p15_23 p23_135 p135_71 p71_15 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 15 e.1 e.2.1 e.2.2 = g)))))⟩
  have g23 : GoodAt f g 23 :=
    ⟨(consAll (x := 15) (p := (fun v : Nat => ∃ n : Int, Has g f 23 v n)) (Exists.intro (0) p23_15)
    (consAll (x := 39) (p := (fun v : Nat => ∃ n : Int, Has g f 23 v n)) (Exists.intro (0) p23_39)
    (consAll (x := 30) (p := (fun v : Nat => ∃ n : Int, Has g f 23 v n)) (Exists.intro (1) p23_30)
    (consAll (x := 51) (p := (fun v : Nat => ∃ n : Int, Has g f 23 v n)) (Exists.intro (0) p23_51)
    (consAll (x := 135) (p := (fun v : Nat => ∃ n : Int, Has g f 23 v n)) (Exists.intro (0) p23_135)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 23 v n)))))))),
    (consAll (x := (30,29,15)) (p := (fun e : Nat × Nat × Nat => circuit f 23 e.1 e.2.1 e.2.2 = g)) (makeTurn p23_30 p30_29 p29_15 p15_23 rfl)
    (consAll (x := (39,53,51)) (p := (fun e : Nat × Nat × Nat => circuit f 23 e.1 e.2.1 e.2.2 = g)) (makeTurn p23_39 p39_53 p53_51 p51_23 rfl)
    (consAll (x := (135,71,15)) (p := (fun e : Nat × Nat × Nat => circuit f 23 e.1 e.2.1 e.2.2 = g)) (makeTurn p23_135 p135_71 p71_15 p15_23 rfl)
    (consAll (x := (39,263,135)) (p := (fun e : Nat × Nat × Nat => circuit f 23 e.1 e.2.1 e.2.2 = g)) (makeTurn p23_39 p39_263 p263_135 p135_23 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 23 e.1 e.2.1 e.2.2 = g)))))))⟩
  have g27 : GoodAt f g 27 :=
    ⟨(consAll (x := 29) (p := (fun v : Nat => ∃ n : Int, Has g f 27 v n)) (Exists.intro (0) p27_29)
    (consAll (x := 43) (p := (fun v : Nat => ∃ n : Int, Has g f 27 v n)) (Exists.intro (0) p27_43)
    (consAll (x := 83) (p := (fun v : Nat => ∃ n : Int, Has g f 27 v n)) (Exists.intro (0) p27_83)
    (consAll (x := 139) (p := (fun v : Nat => ∃ n : Int, Has g f 27 v n)) (Exists.intro (0) p27_139)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 27 v n))))))),
    (consAll (x := (43,267,139)) (p := (fun e : Nat × Nat × Nat => circuit f 27 e.1 e.2.1 e.2.2 = g)) (makeTurn p27_43 p43_267 p267_139 p139_27 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 27 e.1 e.2.1 e.2.2 = g))))⟩
  have g29 : GoodAt f g 29 :=
    ⟨(consAll (x := 30) (p := (fun v : Nat => ∃ n : Int, Has g f 29 v n)) (Exists.intro (0) p29_30)
    (consAll (x := 27) (p := (fun v : Nat => ∃ n : Int, Has g f 29 v n)) (Exists.intro (0) p29_27)
    (consAll (x := 45) (p := (fun v : Nat => ∃ n : Int, Has g f 29 v n)) (Exists.intro (0) p29_45)
    (consAll (x := 15) (p := (fun v : Nat => ∃ n : Int, Has g f 29 v n)) (Exists.intro (0) p29_15)
    (consAll (x := 57) (p := (fun v : Nat => ∃ n : Int, Has g f 29 v n)) (Exists.intro (0) p29_57)
    (consAll (x := 85) (p := (fun v : Nat => ∃ n : Int, Has g f 29 v n)) (Exists.intro (0) p29_85)
    (consAll (x := 141) (p := (fun v : Nat => ∃ n : Int, Has g f 29 v n)) (Exists.intro (0) p29_141)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 29 v n)))))))))),
    (consAll (x := (15,23,30)) (p := (fun e : Nat × Nat × Nat => circuit f 29 e.1 e.2.1 e.2.2 = g)) (makeTurn p29_15 p15_23 p23_30 p30_29 rfl)
    (consAll (x := (45,269,141)) (p := (fun e : Nat × Nat × Nat => circuit f 29 e.1 e.2.1 e.2.2 = g)) (makeTurn p29_45 p45_269 p269_141 p141_29 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 29 e.1 e.2.1 e.2.2 = g)))))⟩
  have g30 : GoodAt f g 30 :=
    ⟨(consAll (x := 29) (p := (fun v : Nat => ∃ n : Int, Has g f 30 v n)) (Exists.intro (0) p30_29)
    (consAll (x := 46) (p := (fun v : Nat => ∃ n : Int, Has g f 30 v n)) (Exists.intro (0) p30_46)
    (consAll (x := 23) (p := (fun v : Nat => ∃ n : Int, Has g f 30 v n)) (Exists.intro (-1) p30_23)
    (consAll (x := 58) (p := (fun v : Nat => ∃ n : Int, Has g f 30 v n)) (Exists.intro (0) p30_58)
    (consAll (x := 86) (p := (fun v : Nat => ∃ n : Int, Has g f 30 v n)) (Exists.intro (0) p30_86)
    (consAll (x := 142) (p := (fun v : Nat => ∃ n : Int, Has g f 30 v n)) (Exists.intro (0) p30_142)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 30 v n))))))))),
    (consAll (x := (29,15,23)) (p := (fun e : Nat × Nat × Nat => circuit f 30 e.1 e.2.1 e.2.2 = g)) (makeTurn p30_29 p29_15 p15_23 p23_30 rfl)
    (consAll (x := (46,60,58)) (p := (fun e : Nat × Nat × Nat => circuit f 30 e.1 e.2.1 e.2.2 = g)) (makeTurn p30_46 p46_60 p60_58 p58_30 rfl)
    (consAll (x := (46,270,142)) (p := (fun e : Nat × Nat × Nat => circuit f 30 e.1 e.2.1 e.2.2 = g)) (makeTurn p30_46 p46_270 p270_142 p142_30 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 30 e.1 e.2.1 e.2.2 = g))))))⟩
  have g39 : GoodAt f g 39 :=
    ⟨(consAll (x := 23) (p := (fun v : Nat => ∃ n : Int, Has g f 39 v n)) (Exists.intro (0) p39_23)
    (consAll (x := 46) (p := (fun v : Nat => ∃ n : Int, Has g f 39 v n)) (Exists.intro (1) p39_46)
    (consAll (x := 53) (p := (fun v : Nat => ∃ n : Int, Has g f 39 v n)) (Exists.intro (1) p39_53)
    (consAll (x := 263) (p := (fun v : Nat => ∃ n : Int, Has g f 39 v n)) (Exists.intro (0) p39_263)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 39 v n))))))),
    (consAll (x := (53,51,23)) (p := (fun e : Nat × Nat × Nat => circuit f 39 e.1 e.2.1 e.2.2 = g)) (makeTurn p39_53 p53_51 p51_23 p23_39 rfl)
    (consAll (x := (263,135,23)) (p := (fun e : Nat × Nat × Nat => circuit f 39 e.1 e.2.1 e.2.2 = g)) (makeTurn p39_263 p263_135 p135_23 p23_39 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 39 e.1 e.2.1 e.2.2 = g)))))⟩
  have g43 : GoodAt f g 43 :=
    ⟨(consAll (x := 45) (p := (fun v : Nat => ∃ n : Int, Has g f 43 v n)) (Exists.intro (0) p43_45)
    (consAll (x := 51) (p := (fun v : Nat => ∃ n : Int, Has g f 43 v n)) (Exists.intro (0) p43_51)
    (consAll (x := 27) (p := (fun v : Nat => ∃ n : Int, Has g f 43 v n)) (Exists.intro (0) p43_27)
    (consAll (x := 57) (p := (fun v : Nat => ∃ n : Int, Has g f 43 v n)) (Exists.intro (0) p43_57)
    (consAll (x := 15) (p := (fun v : Nat => ∃ n : Int, Has g f 43 v n)) (Exists.intro (0) p43_15)
    (consAll (x := 99) (p := (fun v : Nat => ∃ n : Int, Has g f 43 v n)) (Exists.intro (0) p43_99)
    (consAll (x := 267) (p := (fun v : Nat => ∃ n : Int, Has g f 43 v n)) (Exists.intro (0) p43_267)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 43 v n)))))))))),
    (consAll (x := (51,58,57)) (p := (fun e : Nat × Nat × Nat => circuit f 43 e.1 e.2.1 e.2.2 = g)) (makeTurn p43_51 p51_58 p58_57 p57_43 rfl)
    (consAll (x := (51,163,99)) (p := (fun e : Nat × Nat × Nat => circuit f 43 e.1 e.2.1 e.2.2 = g)) (makeTurn p43_51 p51_163 p163_99 p99_43 rfl)
    (consAll (x := (267,139,27)) (p := (fun e : Nat × Nat × Nat => circuit f 43 e.1 e.2.1 e.2.2 = g)) (makeTurn p43_267 p267_139 p139_27 p27_43 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 43 e.1 e.2.1 e.2.2 = g))))))⟩
  have g45 : GoodAt f g 45 :=
    ⟨(consAll (x := 46) (p := (fun v : Nat => ∃ n : Int, Has g f 45 v n)) (Exists.intro (0) p45_46)
    (consAll (x := 43) (p := (fun v : Nat => ∃ n : Int, Has g f 45 v n)) (Exists.intro (0) p45_43)
    (consAll (x := 53) (p := (fun v : Nat => ∃ n : Int, Has g f 45 v n)) (Exists.intro (0) p45_53)
    (consAll (x := 29) (p := (fun v : Nat => ∃ n : Int, Has g f 45 v n)) (Exists.intro (0) p45_29)
    (consAll (x := 101) (p := (fun v : Nat => ∃ n : Int, Has g f 45 v n)) (Exists.intro (0) p45_101)
    (consAll (x := 269) (p := (fun v : Nat => ∃ n : Int, Has g f 45 v n)) (Exists.intro (0) p45_269)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 45 v n))))))))),
    (consAll (x := (53,165,101)) (p := (fun e : Nat × Nat × Nat => circuit f 45 e.1 e.2.1 e.2.2 = g)) (makeTurn p45_53 p53_165 p165_101 p101_45 rfl)
    (consAll (x := (269,141,29)) (p := (fun e : Nat × Nat × Nat => circuit f 45 e.1 e.2.1 e.2.2 = g)) (makeTurn p45_269 p269_141 p141_29 p29_45 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 45 e.1 e.2.1 e.2.2 = g)))))⟩
  have g46 : GoodAt f g 46 :=
    ⟨(consAll (x := 45) (p := (fun v : Nat => ∃ n : Int, Has g f 46 v n)) (Exists.intro (0) p46_45)
    (consAll (x := 54) (p := (fun v : Nat => ∃ n : Int, Has g f 46 v n)) (Exists.intro (0) p46_54)
    (consAll (x := 30) (p := (fun v : Nat => ∃ n : Int, Has g f 46 v n)) (Exists.intro (0) p46_30)
    (consAll (x := 39) (p := (fun v : Nat => ∃ n : Int, Has g f 46 v n)) (Exists.intro (-1) p46_39)
    (consAll (x := 60) (p := (fun v : Nat => ∃ n : Int, Has g f 46 v n)) (Exists.intro (1) p46_60)
    (consAll (x := 102) (p := (fun v : Nat => ∃ n : Int, Has g f 46 v n)) (Exists.intro (0) p46_102)
    (consAll (x := 270) (p := (fun v : Nat => ∃ n : Int, Has g f 46 v n)) (Exists.intro (0) p46_270)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 46 v n)))))))))),
    (consAll (x := (60,58,30)) (p := (fun e : Nat × Nat × Nat => circuit f 46 e.1 e.2.1 e.2.2 = g)) (makeTurn p46_60 p60_58 p58_30 p30_46 rfl)
    (consAll (x := (54,166,102)) (p := (fun e : Nat × Nat × Nat => circuit f 46 e.1 e.2.1 e.2.2 = g)) (makeTurn p46_54 p54_166 p166_102 p102_46 rfl)
    (consAll (x := (270,142,30)) (p := (fun e : Nat × Nat × Nat => circuit f 46 e.1 e.2.1 e.2.2 = g)) (makeTurn p46_270 p270_142 p142_30 p30_46 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 46 e.1 e.2.1 e.2.2 = g))))))⟩
  have g51 : GoodAt f g 51 :=
    ⟨(consAll (x := 53) (p := (fun v : Nat => ∃ n : Int, Has g f 51 v n)) (Exists.intro (0) p51_53)
    (consAll (x := 43) (p := (fun v : Nat => ∃ n : Int, Has g f 51 v n)) (Exists.intro (0) p51_43)
    (consAll (x := 58) (p := (fun v : Nat => ∃ n : Int, Has g f 51 v n)) (Exists.intro (1) p51_58)
    (consAll (x := 23) (p := (fun v : Nat => ∃ n : Int, Has g f 51 v n)) (Exists.intro (0) p51_23)
    (consAll (x := 163) (p := (fun v : Nat => ∃ n : Int, Has g f 51 v n)) (Exists.intro (0) p51_163)
    (consAll (x := 275) (p := (fun v : Nat => ∃ n : Int, Has g f 51 v n)) (Exists.intro (0) p51_275)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 51 v n))))))))),
    (consAll (x := (58,57,43)) (p := (fun e : Nat × Nat × Nat => circuit f 51 e.1 e.2.1 e.2.2 = g)) (makeTurn p51_58 p58_57 p57_43 p43_51 rfl)
    (consAll (x := (23,39,53)) (p := (fun e : Nat × Nat × Nat => circuit f 51 e.1 e.2.1 e.2.2 = g)) (makeTurn p51_23 p23_39 p39_53 p53_51 rfl)
    (consAll (x := (163,99,43)) (p := (fun e : Nat × Nat × Nat => circuit f 51 e.1 e.2.1 e.2.2 = g)) (makeTurn p51_163 p163_99 p99_43 p43_51 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 51 e.1 e.2.1 e.2.2 = g))))))⟩
  have g53 : GoodAt f g 53 :=
    ⟨(consAll (x := 54) (p := (fun v : Nat => ∃ n : Int, Has g f 53 v n)) (Exists.intro (0) p53_54)
    (consAll (x := 51) (p := (fun v : Nat => ∃ n : Int, Has g f 53 v n)) (Exists.intro (0) p53_51)
    (consAll (x := 45) (p := (fun v : Nat => ∃ n : Int, Has g f 53 v n)) (Exists.intro (0) p53_45)
    (consAll (x := 60) (p := (fun v : Nat => ∃ n : Int, Has g f 53 v n)) (Exists.intro (1) p53_60)
    (consAll (x := 39) (p := (fun v : Nat => ∃ n : Int, Has g f 53 v n)) (Exists.intro (-1) p53_39)
    (consAll (x := 165) (p := (fun v : Nat => ∃ n : Int, Has g f 53 v n)) (Exists.intro (1) p53_165)
    (consAll (x := 277) (p := (fun v : Nat => ∃ n : Int, Has g f 53 v n)) (Exists.intro (1) p53_277)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 53 v n)))))))))),
    (consAll (x := (51,23,39)) (p := (fun e : Nat × Nat × Nat => circuit f 53 e.1 e.2.1 e.2.2 = g)) (makeTurn p53_51 p51_23 p23_39 p39_53 rfl)
    (consAll (x := (165,101,45)) (p := (fun e : Nat × Nat × Nat => circuit f 53 e.1 e.2.1 e.2.2 = g)) (makeTurn p53_165 p165_101 p101_45 p45_53 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 53 e.1 e.2.1 e.2.2 = g)))))⟩
  have g54 : GoodAt f g 54 :=
    ⟨(consAll (x := 53) (p := (fun v : Nat => ∃ n : Int, Has g f 54 v n)) (Exists.intro (0) p54_53)
    (consAll (x := 46) (p := (fun v : Nat => ∃ n : Int, Has g f 54 v n)) (Exists.intro (0) p54_46)
    (consAll (x := 166) (p := (fun v : Nat => ∃ n : Int, Has g f 54 v n)) (Exists.intro (1) p54_166)
    (consAll (x := 278) (p := (fun v : Nat => ∃ n : Int, Has g f 54 v n)) (Exists.intro (1) p54_278)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 54 v n))))))),
    (consAll (x := (166,102,46)) (p := (fun e : Nat × Nat × Nat => circuit f 54 e.1 e.2.1 e.2.2 = g)) (makeTurn p54_166 p166_102 p102_46 p46_54 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 54 e.1 e.2.1 e.2.2 = g))))⟩
  have g57 : GoodAt f g 57 :=
    ⟨(consAll (x := 58) (p := (fun v : Nat => ∃ n : Int, Has g f 57 v n)) (Exists.intro (0) p57_58)
    (consAll (x := 43) (p := (fun v : Nat => ∃ n : Int, Has g f 57 v n)) (Exists.intro (0) p57_43)
    (consAll (x := 29) (p := (fun v : Nat => ∃ n : Int, Has g f 57 v n)) (Exists.intro (0) p57_29)
    (consAll (x := 113) (p := (fun v : Nat => ∃ n : Int, Has g f 57 v n)) (Exists.intro (0) p57_113)
    (consAll (x := 169) (p := (fun v : Nat => ∃ n : Int, Has g f 57 v n)) (Exists.intro (0) p57_169)
    (consAll (x := 281) (p := (fun v : Nat => ∃ n : Int, Has g f 57 v n)) (Exists.intro (0) p57_281)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 57 v n))))))))),
    (consAll (x := (43,51,58)) (p := (fun e : Nat × Nat × Nat => circuit f 57 e.1 e.2.1 e.2.2 = g)) (makeTurn p57_43 p43_51 p51_58 p58_57 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 57 e.1 e.2.1 e.2.2 = g))))⟩
  have g58 : GoodAt f g 58 :=
    ⟨(consAll (x := 57) (p := (fun v : Nat => ∃ n : Int, Has g f 58 v n)) (Exists.intro (0) p58_57)
    (consAll (x := 60) (p := (fun v : Nat => ∃ n : Int, Has g f 58 v n)) (Exists.intro (0) p58_60)
    (consAll (x := 51) (p := (fun v : Nat => ∃ n : Int, Has g f 58 v n)) (Exists.intro (-1) p58_51)
    (consAll (x := 30) (p := (fun v : Nat => ∃ n : Int, Has g f 58 v n)) (Exists.intro (0) p58_30)
    (consAll (x := 114) (p := (fun v : Nat => ∃ n : Int, Has g f 58 v n)) (Exists.intro (0) p58_114)
    (consAll (x := 170) (p := (fun v : Nat => ∃ n : Int, Has g f 58 v n)) (Exists.intro (0) p58_170)
    (consAll (x := 282) (p := (fun v : Nat => ∃ n : Int, Has g f 58 v n)) (Exists.intro (0) p58_282)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 58 v n)))))))))),
    (consAll (x := (57,43,51)) (p := (fun e : Nat × Nat × Nat => circuit f 58 e.1 e.2.1 e.2.2 = g)) (makeTurn p58_57 p57_43 p43_51 p51_58 rfl)
    (consAll (x := (30,46,60)) (p := (fun e : Nat × Nat × Nat => circuit f 58 e.1 e.2.1 e.2.2 = g)) (makeTurn p58_30 p30_46 p46_60 p60_58 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 58 e.1 e.2.1 e.2.2 = g)))))⟩
  have g60 : GoodAt f g 60 :=
    ⟨(consAll (x := 58) (p := (fun v : Nat => ∃ n : Int, Has g f 60 v n)) (Exists.intro (0) p60_58)
    (consAll (x := 53) (p := (fun v : Nat => ∃ n : Int, Has g f 60 v n)) (Exists.intro (-1) p60_53)
    (consAll (x := 46) (p := (fun v : Nat => ∃ n : Int, Has g f 60 v n)) (Exists.intro (-1) p60_46)
    (consAll (x := 116) (p := (fun v : Nat => ∃ n : Int, Has g f 60 v n)) (Exists.intro (0) p60_116)
    (consAll (x := 172) (p := (fun v : Nat => ∃ n : Int, Has g f 60 v n)) (Exists.intro (0) p60_172)
    (consAll (x := 284) (p := (fun v : Nat => ∃ n : Int, Has g f 60 v n)) (Exists.intro (0) p60_284)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 60 v n))))))))),
    (consAll (x := (58,30,46)) (p := (fun e : Nat × Nat × Nat => circuit f 60 e.1 e.2.1 e.2.2 = g)) (makeTurn p60_58 p58_30 p30_46 p46_60 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 60 e.1 e.2.1 e.2.2 = g))))⟩
  have g71 : GoodAt f g 71 :=
    ⟨(consAll (x := 135) (p := (fun v : Nat => ∃ n : Int, Has g f 71 v n)) (Exists.intro (-1) p71_135)
    (consAll (x := 78) (p := (fun v : Nat => ∃ n : Int, Has g f 71 v n)) (Exists.intro (0) p71_78)
    (consAll (x := 85) (p := (fun v : Nat => ∃ n : Int, Has g f 71 v n)) (Exists.intro (0) p71_85)
    (consAll (x := 99) (p := (fun v : Nat => ∃ n : Int, Has g f 71 v n)) (Exists.intro (0) p71_99)
    (consAll (x := 15) (p := (fun v : Nat => ∃ n : Int, Has g f 71 v n)) (Exists.intro (0) p71_15)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 71 v n)))))))),
    (consAll (x := (15,23,135)) (p := (fun e : Nat × Nat × Nat => circuit f 71 e.1 e.2.1 e.2.2 = g)) (makeTurn p71_15 p15_23 p23_135 p135_71 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 71 e.1 e.2.1 e.2.2 = g))))⟩
  have g75 : GoodAt f g 75 :=
    ⟨(consAll (x := 77) (p := (fun v : Nat => ∃ n : Int, Has g f 75 v n)) (Exists.intro (0) p75_77)
    (consAll (x := 83) (p := (fun v : Nat => ∃ n : Int, Has g f 75 v n)) (Exists.intro (0) p75_83)
    (consAll (x := 139) (p := (fun v : Nat => ∃ n : Int, Has g f 75 v n)) (Exists.intro (0) p75_139)
    (consAll (x := 89) (p := (fun v : Nat => ∃ n : Int, Has g f 75 v n)) (Exists.intro (-1) p75_89)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 75 v n))))))),
    (consAll (x := (83,90,89)) (p := (fun e : Nat × Nat × Nat => circuit f 75 e.1 e.2.1 e.2.2 = g)) (makeTurn p75_83 p83_90 p90_89 p89_75 rfl)
    (consAll (x := (77,105,89)) (p := (fun e : Nat × Nat × Nat => circuit f 75 e.1 e.2.1 e.2.2 = g)) (makeTurn p75_77 p77_105 p105_89 p89_75 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 75 e.1 e.2.1 e.2.2 = g)))))⟩
  have g77 : GoodAt f g 77 :=
    ⟨(consAll (x := 78) (p := (fun v : Nat => ∃ n : Int, Has g f 77 v n)) (Exists.intro (0) p77_78)
    (consAll (x := 75) (p := (fun v : Nat => ∃ n : Int, Has g f 77 v n)) (Exists.intro (0) p77_75)
    (consAll (x := 85) (p := (fun v : Nat => ∃ n : Int, Has g f 77 v n)) (Exists.intro (0) p77_85)
    (consAll (x := 141) (p := (fun v : Nat => ∃ n : Int, Has g f 77 v n)) (Exists.intro (0) p77_141)
    (consAll (x := 105) (p := (fun v : Nat => ∃ n : Int, Has g f 77 v n)) (Exists.intro (0) p77_105)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 77 v n)))))))),
    (consAll (x := (105,89,75)) (p := (fun e : Nat × Nat × Nat => circuit f 77 e.1 e.2.1 e.2.2 = g)) (makeTurn p77_105 p105_89 p89_75 p75_77 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 77 e.1 e.2.1 e.2.2 = g))))⟩
  have g78 : GoodAt f g 78 :=
    ⟨(consAll (x := 77) (p := (fun v : Nat => ∃ n : Int, Has g f 78 v n)) (Exists.intro (0) p78_77)
    (consAll (x := 86) (p := (fun v : Nat => ∃ n : Int, Has g f 78 v n)) (Exists.intro (0) p78_86)
    (consAll (x := 142) (p := (fun v : Nat => ∃ n : Int, Has g f 78 v n)) (Exists.intro (0) p78_142)
    (consAll (x := 71) (p := (fun v : Nat => ∃ n : Int, Has g f 78 v n)) (Exists.intro (0) p78_71)
    (consAll (x := 92) (p := (fun v : Nat => ∃ n : Int, Has g f 78 v n)) (Exists.intro (0) p78_92)
    (consAll (x := 106) (p := (fun v : Nat => ∃ n : Int, Has g f 78 v n)) (Exists.intro (0) p78_106)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 78 v n))))))))),
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 78 e.1 e.2.1 e.2.2 = g)))⟩
  have g83 : GoodAt f g 83 :=
    ⟨(consAll (x := 85) (p := (fun v : Nat => ∃ n : Int, Has g f 83 v n)) (Exists.intro (0) p83_85)
    (consAll (x := 75) (p := (fun v : Nat => ∃ n : Int, Has g f 83 v n)) (Exists.intro (0) p83_75)
    (consAll (x := 99) (p := (fun v : Nat => ∃ n : Int, Has g f 83 v n)) (Exists.intro (0) p83_99)
    (consAll (x := 147) (p := (fun v : Nat => ∃ n : Int, Has g f 83 v n)) (Exists.intro (0) p83_147)
    (consAll (x := 90) (p := (fun v : Nat => ∃ n : Int, Has g f 83 v n)) (Exists.intro (0) p83_90)
    (consAll (x := 27) (p := (fun v : Nat => ∃ n : Int, Has g f 83 v n)) (Exists.intro (0) p83_27)
    (consAll (x := 195) (p := (fun v : Nat => ∃ n : Int, Has g f 83 v n)) (Exists.intro (0) p83_195)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 83 v n)))))))))),
    (consAll (x := (90,89,75)) (p := (fun e : Nat × Nat × Nat => circuit f 83 e.1 e.2.1 e.2.2 = g)) (makeTurn p83_90 p90_89 p89_75 p75_83 rfl)
    (consAll (x := (99,323,195)) (p := (fun e : Nat × Nat × Nat => circuit f 83 e.1 e.2.1 e.2.2 = g)) (makeTurn p83_99 p99_323 p323_195 p195_83 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 83 e.1 e.2.1 e.2.2 = g)))))⟩
  have g85 : GoodAt f g 85 :=
    ⟨(consAll (x := 86) (p := (fun v : Nat => ∃ n : Int, Has g f 85 v n)) (Exists.intro (0) p85_86)
    (consAll (x := 83) (p := (fun v : Nat => ∃ n : Int, Has g f 85 v n)) (Exists.intro (0) p85_83)
    (consAll (x := 77) (p := (fun v : Nat => ∃ n : Int, Has g f 85 v n)) (Exists.intro (0) p85_77)
    (consAll (x := 101) (p := (fun v : Nat => ∃ n : Int, Has g f 85 v n)) (Exists.intro (0) p85_101)
    (consAll (x := 149) (p := (fun v : Nat => ∃ n : Int, Has g f 85 v n)) (Exists.intro (0) p85_149)
    (consAll (x := 92) (p := (fun v : Nat => ∃ n : Int, Has g f 85 v n)) (Exists.intro (0) p85_92)
    (consAll (x := 71) (p := (fun v : Nat => ∃ n : Int, Has g f 85 v n)) (Exists.intro (0) p85_71)
    (consAll (x := 113) (p := (fun v : Nat => ∃ n : Int, Has g f 85 v n)) (Exists.intro (0) p85_113)
    (consAll (x := 29) (p := (fun v : Nat => ∃ n : Int, Has g f 85 v n)) (Exists.intro (0) p85_29)
    (consAll (x := 197) (p := (fun v : Nat => ∃ n : Int, Has g f 85 v n)) (Exists.intro (0) p85_197)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 85 v n))))))))))))),
    (consAll (x := (101,325,197)) (p := (fun e : Nat × Nat × Nat => circuit f 85 e.1 e.2.1 e.2.2 = g)) (makeTurn p85_101 p101_325 p325_197 p197_85 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 85 e.1 e.2.1 e.2.2 = g))))⟩
  have g86 : GoodAt f g 86 :=
    ⟨(consAll (x := 85) (p := (fun v : Nat => ∃ n : Int, Has g f 86 v n)) (Exists.intro (0) p86_85)
    (consAll (x := 78) (p := (fun v : Nat => ∃ n : Int, Has g f 86 v n)) (Exists.intro (0) p86_78)
    (consAll (x := 102) (p := (fun v : Nat => ∃ n : Int, Has g f 86 v n)) (Exists.intro (0) p86_102)
    (consAll (x := 150) (p := (fun v : Nat => ∃ n : Int, Has g f 86 v n)) (Exists.intro (0) p86_150)
    (consAll (x := 114) (p := (fun v : Nat => ∃ n : Int, Has g f 86 v n)) (Exists.intro (0) p86_114)
    (consAll (x := 30) (p := (fun v : Nat => ∃ n : Int, Has g f 86 v n)) (Exists.intro (0) p86_30)
    (consAll (x := 198) (p := (fun v : Nat => ∃ n : Int, Has g f 86 v n)) (Exists.intro (0) p86_198)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 86 v n)))))))))),
    (consAll (x := (102,116,114)) (p := (fun e : Nat × Nat × Nat => circuit f 86 e.1 e.2.1 e.2.2 = g)) (makeTurn p86_102 p102_116 p116_114 p114_86 rfl)
    (consAll (x := (102,326,198)) (p := (fun e : Nat × Nat × Nat => circuit f 86 e.1 e.2.1 e.2.2 = g)) (makeTurn p86_102 p102_326 p326_198 p198_86 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 86 e.1 e.2.1 e.2.2 = g)))))⟩
  have g89 : GoodAt f g 89 :=
    ⟨(consAll (x := 90) (p := (fun v : Nat => ∃ n : Int, Has g f 89 v n)) (Exists.intro (0) p89_90)
    (consAll (x := 105) (p := (fun v : Nat => ∃ n : Int, Has g f 89 v n)) (Exists.intro (0) p89_105)
    (consAll (x := 153) (p := (fun v : Nat => ∃ n : Int, Has g f 89 v n)) (Exists.intro (1) p89_153)
    (consAll (x := 75) (p := (fun v : Nat => ∃ n : Int, Has g f 89 v n)) (Exists.intro (1) p89_75)
    (consAll (x := 201) (p := (fun v : Nat => ∃ n : Int, Has g f 89 v n)) (Exists.intro (0) p89_201)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 89 v n)))))))),
    (consAll (x := (75,83,90)) (p := (fun e : Nat × Nat × Nat => circuit f 89 e.1 e.2.1 e.2.2 = g)) (makeTurn p89_75 p75_83 p83_90 p90_89 rfl)
    (consAll (x := (75,77,105)) (p := (fun e : Nat × Nat × Nat => circuit f 89 e.1 e.2.1 e.2.2 = g)) (makeTurn p89_75 p75_77 p77_105 p105_89 rfl)
    (consAll (x := (153,209,201)) (p := (fun e : Nat × Nat × Nat => circuit f 89 e.1 e.2.1 e.2.2 = g)) (makeTurn p89_153 p153_209 p209_201 p201_89 rfl)
    (consAll (x := (105,329,201)) (p := (fun e : Nat × Nat × Nat => circuit f 89 e.1 e.2.1 e.2.2 = g)) (makeTurn p89_105 p105_329 p329_201 p201_89 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 89 e.1 e.2.1 e.2.2 = g)))))))⟩
  have g90 : GoodAt f g 90 :=
    ⟨(consAll (x := 89) (p := (fun v : Nat => ∃ n : Int, Has g f 90 v n)) (Exists.intro (0) p90_89)
    (consAll (x := 92) (p := (fun v : Nat => ∃ n : Int, Has g f 90 v n)) (Exists.intro (0) p90_92)
    (consAll (x := 106) (p := (fun v : Nat => ∃ n : Int, Has g f 90 v n)) (Exists.intro (0) p90_106)
    (consAll (x := 154) (p := (fun v : Nat => ∃ n : Int, Has g f 90 v n)) (Exists.intro (0) p90_154)
    (consAll (x := 83) (p := (fun v : Nat => ∃ n : Int, Has g f 90 v n)) (Exists.intro (0) p90_83)
    (consAll (x := 202) (p := (fun v : Nat => ∃ n : Int, Has g f 90 v n)) (Exists.intro (0) p90_202)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 90 v n))))))))),
    (consAll (x := (89,75,83)) (p := (fun e : Nat × Nat × Nat => circuit f 90 e.1 e.2.1 e.2.2 = g)) (makeTurn p90_89 p89_75 p75_83 p83_90 rfl)
    (consAll (x := (154,210,202)) (p := (fun e : Nat × Nat × Nat => circuit f 90 e.1 e.2.1 e.2.2 = g)) (makeTurn p90_154 p154_210 p210_202 p202_90 rfl)
    (consAll (x := (106,330,202)) (p := (fun e : Nat × Nat × Nat => circuit f 90 e.1 e.2.1 e.2.2 = g)) (makeTurn p90_106 p106_330 p330_202 p202_90 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 90 e.1 e.2.1 e.2.2 = g))))))⟩
  have g92 : GoodAt f g 92 :=
    ⟨(consAll (x := 90) (p := (fun v : Nat => ∃ n : Int, Has g f 92 v n)) (Exists.intro (0) p92_90)
    (consAll (x := 108) (p := (fun v : Nat => ∃ n : Int, Has g f 92 v n)) (Exists.intro (0) p92_108)
    (consAll (x := 156) (p := (fun v : Nat => ∃ n : Int, Has g f 92 v n)) (Exists.intro (0) p92_156)
    (consAll (x := 85) (p := (fun v : Nat => ∃ n : Int, Has g f 92 v n)) (Exists.intro (0) p92_85)
    (consAll (x := 78) (p := (fun v : Nat => ∃ n : Int, Has g f 92 v n)) (Exists.intro (0) p92_78)
    (consAll (x := 120) (p := (fun v : Nat => ∃ n : Int, Has g f 92 v n)) (Exists.intro (0) p92_120)
    (consAll (x := 204) (p := (fun v : Nat => ∃ n : Int, Has g f 92 v n)) (Exists.intro (0) p92_204)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 92 v n)))))))))),
    (consAll (x := (156,212,204)) (p := (fun e : Nat × Nat × Nat => circuit f 92 e.1 e.2.1 e.2.2 = g)) (makeTurn p92_156 p156_212 p212_204 p204_92 rfl)
    (consAll (x := (108,332,204)) (p := (fun e : Nat × Nat × Nat => circuit f 92 e.1 e.2.1 e.2.2 = g)) (makeTurn p92_108 p108_332 p332_204 p204_92 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 92 e.1 e.2.1 e.2.2 = g)))))⟩
  have g99 : GoodAt f g 99 :=
    ⟨(consAll (x := 101) (p := (fun v : Nat => ∃ n : Int, Has g f 99 v n)) (Exists.intro (0) p99_101)
    (consAll (x := 83) (p := (fun v : Nat => ∃ n : Int, Has g f 99 v n)) (Exists.intro (0) p99_83)
    (consAll (x := 163) (p := (fun v : Nat => ∃ n : Int, Has g f 99 v n)) (Exists.intro (-1) p99_163)
    (consAll (x := 106) (p := (fun v : Nat => ∃ n : Int, Has g f 99 v n)) (Exists.intro (0) p99_106)
    (consAll (x := 113) (p := (fun v : Nat => ∃ n : Int, Has g f 99 v n)) (Exists.intro (0) p99_113)
    (consAll (x := 71) (p := (fun v : Nat => ∃ n : Int, Has g f 99 v n)) (Exists.intro (0) p99_71)
    (consAll (x := 43) (p := (fun v : Nat => ∃ n : Int, Has g f 99 v n)) (Exists.intro (0) p99_43)
    (consAll (x := 323) (p := (fun v : Nat => ∃ n : Int, Has g f 99 v n)) (Exists.intro (0) p99_323)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 99 v n))))))))))),
    (consAll (x := (43,51,163)) (p := (fun e : Nat × Nat × Nat => circuit f 99 e.1 e.2.1 e.2.2 = g)) (makeTurn p99_43 p43_51 p51_163 p163_99 rfl)
    (consAll (x := (323,195,83)) (p := (fun e : Nat × Nat × Nat => circuit f 99 e.1 e.2.1 e.2.2 = g)) (makeTurn p99_323 p323_195 p195_83 p83_99 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 99 e.1 e.2.1 e.2.2 = g)))))⟩
  have g101 : GoodAt f g 101 :=
    ⟨(consAll (x := 102) (p := (fun v : Nat => ∃ n : Int, Has g f 101 v n)) (Exists.intro (0) p101_102)
    (consAll (x := 99) (p := (fun v : Nat => ∃ n : Int, Has g f 101 v n)) (Exists.intro (0) p101_99)
    (consAll (x := 85) (p := (fun v : Nat => ∃ n : Int, Has g f 101 v n)) (Exists.intro (0) p101_85)
    (consAll (x := 165) (p := (fun v : Nat => ∃ n : Int, Has g f 101 v n)) (Exists.intro (0) p101_165)
    (consAll (x := 108) (p := (fun v : Nat => ∃ n : Int, Has g f 101 v n)) (Exists.intro (0) p101_108)
    (consAll (x := 45) (p := (fun v : Nat => ∃ n : Int, Has g f 101 v n)) (Exists.intro (0) p101_45)
    (consAll (x := 325) (p := (fun v : Nat => ∃ n : Int, Has g f 101 v n)) (Exists.intro (0) p101_325)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 101 v n)))))))))),
    (consAll (x := (102,116,108)) (p := (fun e : Nat × Nat × Nat => circuit f 101 e.1 e.2.1 e.2.2 = g)) (makeTurn p101_102 p102_116 p116_108 p108_101 rfl)
    (consAll (x := (45,53,165)) (p := (fun e : Nat × Nat × Nat => circuit f 101 e.1 e.2.1 e.2.2 = g)) (makeTurn p101_45 p45_53 p53_165 p165_101 rfl)
    (consAll (x := (325,197,85)) (p := (fun e : Nat × Nat × Nat => circuit f 101 e.1 e.2.1 e.2.2 = g)) (makeTurn p101_325 p325_197 p197_85 p85_101 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 101 e.1 e.2.1 e.2.2 = g))))))⟩
  have g102 : GoodAt f g 102 :=
    ⟨(consAll (x := 101) (p := (fun v : Nat => ∃ n : Int, Has g f 102 v n)) (Exists.intro (0) p102_101)
    (consAll (x := 86) (p := (fun v : Nat => ∃ n : Int, Has g f 102 v n)) (Exists.intro (0) p102_86)
    (consAll (x := 166) (p := (fun v : Nat => ∃ n : Int, Has g f 102 v n)) (Exists.intro (0) p102_166)
    (consAll (x := 116) (p := (fun v : Nat => ∃ n : Int, Has g f 102 v n)) (Exists.intro (1) p102_116)
    (consAll (x := 46) (p := (fun v : Nat => ∃ n : Int, Has g f 102 v n)) (Exists.intro (0) p102_46)
    (consAll (x := 326) (p := (fun v : Nat => ∃ n : Int, Has g f 102 v n)) (Exists.intro (0) p102_326)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 102 v n))))))))),
    (consAll (x := (116,108,101)) (p := (fun e : Nat × Nat × Nat => circuit f 102 e.1 e.2.1 e.2.2 = g)) (makeTurn p102_116 p116_108 p108_101 p101_102 rfl)
    (consAll (x := (116,114,86)) (p := (fun e : Nat × Nat × Nat => circuit f 102 e.1 e.2.1 e.2.2 = g)) (makeTurn p102_116 p116_114 p114_86 p86_102 rfl)
    (consAll (x := (46,54,166)) (p := (fun e : Nat × Nat × Nat => circuit f 102 e.1 e.2.1 e.2.2 = g)) (makeTurn p102_46 p46_54 p54_166 p166_102 rfl)
    (consAll (x := (326,198,86)) (p := (fun e : Nat × Nat × Nat => circuit f 102 e.1 e.2.1 e.2.2 = g)) (makeTurn p102_326 p326_198 p198_86 p86_102 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 102 e.1 e.2.1 e.2.2 = g)))))))⟩
  have g105 : GoodAt f g 105 :=
    ⟨(consAll (x := 106) (p := (fun v : Nat => ∃ n : Int, Has g f 105 v n)) (Exists.intro (0) p105_106)
    (consAll (x := 113) (p := (fun v : Nat => ∃ n : Int, Has g f 105 v n)) (Exists.intro (0) p105_113)
    (consAll (x := 89) (p := (fun v : Nat => ∃ n : Int, Has g f 105 v n)) (Exists.intro (0) p105_89)
    (consAll (x := 169) (p := (fun v : Nat => ∃ n : Int, Has g f 105 v n)) (Exists.intro (0) p105_169)
    (consAll (x := 77) (p := (fun v : Nat => ∃ n : Int, Has g f 105 v n)) (Exists.intro (0) p105_77)
    (consAll (x := 329) (p := (fun v : Nat => ∃ n : Int, Has g f 105 v n)) (Exists.intro (0) p105_329)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 105 v n))))))))),
    (consAll (x := (89,75,77)) (p := (fun e : Nat × Nat × Nat => circuit f 105 e.1 e.2.1 e.2.2 = g)) (makeTurn p105_89 p89_75 p75_77 p77_105 rfl)
    (consAll (x := (329,201,89)) (p := (fun e : Nat × Nat × Nat => circuit f 105 e.1 e.2.1 e.2.2 = g)) (makeTurn p105_329 p329_201 p201_89 p89_105 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 105 e.1 e.2.1 e.2.2 = g)))))⟩
  have g106 : GoodAt f g 106 :=
    ⟨(consAll (x := 105) (p := (fun v : Nat => ∃ n : Int, Has g f 106 v n)) (Exists.intro (0) p106_105)
    (consAll (x := 108) (p := (fun v : Nat => ∃ n : Int, Has g f 106 v n)) (Exists.intro (0) p106_108)
    (consAll (x := 114) (p := (fun v : Nat => ∃ n : Int, Has g f 106 v n)) (Exists.intro (0) p106_114)
    (consAll (x := 90) (p := (fun v : Nat => ∃ n : Int, Has g f 106 v n)) (Exists.intro (0) p106_90)
    (consAll (x := 170) (p := (fun v : Nat => ∃ n : Int, Has g f 106 v n)) (Exists.intro (0) p106_170)
    (consAll (x := 99) (p := (fun v : Nat => ∃ n : Int, Has g f 106 v n)) (Exists.intro (0) p106_99)
    (consAll (x := 120) (p := (fun v : Nat => ∃ n : Int, Has g f 106 v n)) (Exists.intro (0) p106_120)
    (consAll (x := 78) (p := (fun v : Nat => ∃ n : Int, Has g f 106 v n)) (Exists.intro (0) p106_78)
    (consAll (x := 330) (p := (fun v : Nat => ∃ n : Int, Has g f 106 v n)) (Exists.intro (0) p106_330)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 106 v n)))))))))))),
    (consAll (x := (330,202,90)) (p := (fun e : Nat × Nat × Nat => circuit f 106 e.1 e.2.1 e.2.2 = g)) (makeTurn p106_330 p330_202 p202_90 p90_106 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 106 e.1 e.2.1 e.2.2 = g))))⟩
  have g108 : GoodAt f g 108 :=
    ⟨(consAll (x := 106) (p := (fun v : Nat => ∃ n : Int, Has g f 108 v n)) (Exists.intro (0) p108_106)
    (consAll (x := 116) (p := (fun v : Nat => ∃ n : Int, Has g f 108 v n)) (Exists.intro (0) p108_116)
    (consAll (x := 92) (p := (fun v : Nat => ∃ n : Int, Has g f 108 v n)) (Exists.intro (0) p108_92)
    (consAll (x := 172) (p := (fun v : Nat => ∃ n : Int, Has g f 108 v n)) (Exists.intro (0) p108_172)
    (consAll (x := 101) (p := (fun v : Nat => ∃ n : Int, Has g f 108 v n)) (Exists.intro (0) p108_101)
    (consAll (x := 332) (p := (fun v : Nat => ∃ n : Int, Has g f 108 v n)) (Exists.intro (0) p108_332)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 108 v n))))))))),
    (consAll (x := (101,102,116)) (p := (fun e : Nat × Nat × Nat => circuit f 108 e.1 e.2.1 e.2.2 = g)) (makeTurn p108_101 p101_102 p102_116 p116_108 rfl)
    (consAll (x := (332,204,92)) (p := (fun e : Nat × Nat × Nat => circuit f 108 e.1 e.2.1 e.2.2 = g)) (makeTurn p108_332 p332_204 p204_92 p92_108 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 108 e.1 e.2.1 e.2.2 = g)))))⟩
  have g113 : GoodAt f g 113 :=
    ⟨(consAll (x := 114) (p := (fun v : Nat => ∃ n : Int, Has g f 113 v n)) (Exists.intro (0) p113_114)
    (consAll (x := 105) (p := (fun v : Nat => ∃ n : Int, Has g f 113 v n)) (Exists.intro (0) p113_105)
    (consAll (x := 177) (p := (fun v : Nat => ∃ n : Int, Has g f 113 v n)) (Exists.intro (0) p113_177)
    (consAll (x := 120) (p := (fun v : Nat => ∃ n : Int, Has g f 113 v n)) (Exists.intro (0) p113_120)
    (consAll (x := 99) (p := (fun v : Nat => ∃ n : Int, Has g f 113 v n)) (Exists.intro (0) p113_99)
    (consAll (x := 85) (p := (fun v : Nat => ∃ n : Int, Has g f 113 v n)) (Exists.intro (0) p113_85)
    (consAll (x := 57) (p := (fun v : Nat => ∃ n : Int, Has g f 113 v n)) (Exists.intro (0) p113_57)
    (consAll (x := 225) (p := (fun v : Nat => ∃ n : Int, Has g f 113 v n)) (Exists.intro (0) p113_225)
    (consAll (x := 337) (p := (fun v : Nat => ∃ n : Int, Has g f 113 v n)) (Exists.intro (0) p113_337)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 113 v n)))))))))))),
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 113 e.1 e.2.1 e.2.2 = g)))⟩
  have g114 : GoodAt f g 114 :=
    ⟨(consAll (x := 113) (p := (fun v : Nat => ∃ n : Int, Has g f 114 v n)) (Exists.intro (0) p114_113)
    (consAll (x := 116) (p := (fun v : Nat => ∃ n : Int, Has g f 114 v n)) (Exists.intro (0) p114_116)
    (consAll (x := 106) (p := (fun v : Nat => ∃ n : Int, Has g f 114 v n)) (Exists.intro (0) p114_106)
    (consAll (x := 178) (p := (fun v : Nat => ∃ n : Int, Has g f 114 v n)) (Exists.intro (0) p114_178)
    (consAll (x := 86) (p := (fun v : Nat => ∃ n : Int, Has g f 114 v n)) (Exists.intro (0) p114_86)
    (consAll (x := 58) (p := (fun v : Nat => ∃ n : Int, Has g f 114 v n)) (Exists.intro (0) p114_58)
    (consAll (x := 226) (p := (fun v : Nat => ∃ n : Int, Has g f 114 v n)) (Exists.intro (0) p114_226)
    (consAll (x := 338) (p := (fun v : Nat => ∃ n : Int, Has g f 114 v n)) (Exists.intro (0) p114_338)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 114 v n))))))))))),
    (consAll (x := (86,102,116)) (p := (fun e : Nat × Nat × Nat => circuit f 114 e.1 e.2.1 e.2.2 = g)) (makeTurn p114_86 p86_102 p102_116 p116_114 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 114 e.1 e.2.1 e.2.2 = g))))⟩
  have g116 : GoodAt f g 116 :=
    ⟨(consAll (x := 114) (p := (fun v : Nat => ∃ n : Int, Has g f 116 v n)) (Exists.intro (0) p116_114)
    (consAll (x := 108) (p := (fun v : Nat => ∃ n : Int, Has g f 116 v n)) (Exists.intro (0) p116_108)
    (consAll (x := 180) (p := (fun v : Nat => ∃ n : Int, Has g f 116 v n)) (Exists.intro (0) p116_180)
    (consAll (x := 102) (p := (fun v : Nat => ∃ n : Int, Has g f 116 v n)) (Exists.intro (-1) p116_102)
    (consAll (x := 60) (p := (fun v : Nat => ∃ n : Int, Has g f 116 v n)) (Exists.intro (0) p116_60)
    (consAll (x := 228) (p := (fun v : Nat => ∃ n : Int, Has g f 116 v n)) (Exists.intro (0) p116_228)
    (consAll (x := 340) (p := (fun v : Nat => ∃ n : Int, Has g f 116 v n)) (Exists.intro (0) p116_340)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 116 v n)))))))))),
    (consAll (x := (108,101,102)) (p := (fun e : Nat × Nat × Nat => circuit f 116 e.1 e.2.1 e.2.2 = g)) (makeTurn p116_108 p108_101 p101_102 p102_116 rfl)
    (consAll (x := (114,86,102)) (p := (fun e : Nat × Nat × Nat => circuit f 116 e.1 e.2.1 e.2.2 = g)) (makeTurn p116_114 p114_86 p86_102 p102_116 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 116 e.1 e.2.1 e.2.2 = g)))))⟩
  have g120 : GoodAt f g 120 :=
    ⟨(consAll (x := 184) (p := (fun v : Nat => ∃ n : Int, Has g f 120 v n)) (Exists.intro (0) p120_184)
    (consAll (x := 113) (p := (fun v : Nat => ∃ n : Int, Has g f 120 v n)) (Exists.intro (0) p120_113)
    (consAll (x := 106) (p := (fun v : Nat => ∃ n : Int, Has g f 120 v n)) (Exists.intro (0) p120_106)
    (consAll (x := 92) (p := (fun v : Nat => ∃ n : Int, Has g f 120 v n)) (Exists.intro (0) p120_92)
    (consAll (x := 232) (p := (fun v : Nat => ∃ n : Int, Has g f 120 v n)) (Exists.intro (0) p120_232)
    (consAll (x := 344) (p := (fun v : Nat => ∃ n : Int, Has g f 120 v n)) (Exists.intro (0) p120_344)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 120 v n))))))))),
    (consAll (x := (184,240,232)) (p := (fun e : Nat × Nat × Nat => circuit f 120 e.1 e.2.1 e.2.2 = g)) (makeTurn p120_184 p184_240 p240_232 p232_120 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 120 e.1 e.2.1 e.2.2 = g))))⟩
  have g135 : GoodAt f g 135 :=
    ⟨(consAll (x := 71) (p := (fun v : Nat => ∃ n : Int, Has g f 135 v n)) (Exists.intro (1) p135_71)
    (consAll (x := 263) (p := (fun v : Nat => ∃ n : Int, Has g f 135 v n)) (Exists.intro (-1) p135_263)
    (consAll (x := 142) (p := (fun v : Nat => ∃ n : Int, Has g f 135 v n)) (Exists.intro (1) p135_142)
    (consAll (x := 149) (p := (fun v : Nat => ∃ n : Int, Has g f 135 v n)) (Exists.intro (1) p135_149)
    (consAll (x := 163) (p := (fun v : Nat => ∃ n : Int, Has g f 135 v n)) (Exists.intro (0) p135_163)
    (consAll (x := 23) (p := (fun v : Nat => ∃ n : Int, Has g f 135 v n)) (Exists.intro (0) p135_23)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 135 v n))))))))),
    (consAll (x := (71,15,23)) (p := (fun e : Nat × Nat × Nat => circuit f 135 e.1 e.2.1 e.2.2 = g)) (makeTurn p135_71 p71_15 p15_23 p23_135 rfl)
    (consAll (x := (23,39,263)) (p := (fun e : Nat × Nat × Nat => circuit f 135 e.1 e.2.1 e.2.2 = g)) (makeTurn p135_23 p23_39 p39_263 p263_135 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 135 e.1 e.2.1 e.2.2 = g)))))⟩
  have g139 : GoodAt f g 139 :=
    ⟨(consAll (x := 141) (p := (fun v : Nat => ∃ n : Int, Has g f 139 v n)) (Exists.intro (0) p139_141)
    (consAll (x := 147) (p := (fun v : Nat => ∃ n : Int, Has g f 139 v n)) (Exists.intro (0) p139_147)
    (consAll (x := 75) (p := (fun v : Nat => ∃ n : Int, Has g f 139 v n)) (Exists.intro (0) p139_75)
    (consAll (x := 267) (p := (fun v : Nat => ∃ n : Int, Has g f 139 v n)) (Exists.intro (-1) p139_267)
    (consAll (x := 153) (p := (fun v : Nat => ∃ n : Int, Has g f 139 v n)) (Exists.intro (0) p139_153)
    (consAll (x := 195) (p := (fun v : Nat => ∃ n : Int, Has g f 139 v n)) (Exists.intro (0) p139_195)
    (consAll (x := 27) (p := (fun v : Nat => ∃ n : Int, Has g f 139 v n)) (Exists.intro (0) p139_27)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 139 v n)))))))))),
    (consAll (x := (147,154,153)) (p := (fun e : Nat × Nat × Nat => circuit f 139 e.1 e.2.1 e.2.2 = g)) (makeTurn p139_147 p147_154 p154_153 p153_139 rfl)
    (consAll (x := (141,169,153)) (p := (fun e : Nat × Nat × Nat => circuit f 139 e.1 e.2.1 e.2.2 = g)) (makeTurn p139_141 p141_169 p169_153 p153_139 rfl)
    (consAll (x := (27,43,267)) (p := (fun e : Nat × Nat × Nat => circuit f 139 e.1 e.2.1 e.2.2 = g)) (makeTurn p139_27 p27_43 p43_267 p267_139 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 139 e.1 e.2.1 e.2.2 = g))))))⟩
  have g141 : GoodAt f g 141 :=
    ⟨(consAll (x := 142) (p := (fun v : Nat => ∃ n : Int, Has g f 141 v n)) (Exists.intro (0) p141_142)
    (consAll (x := 139) (p := (fun v : Nat => ∃ n : Int, Has g f 141 v n)) (Exists.intro (0) p141_139)
    (consAll (x := 149) (p := (fun v : Nat => ∃ n : Int, Has g f 141 v n)) (Exists.intro (0) p141_149)
    (consAll (x := 77) (p := (fun v : Nat => ∃ n : Int, Has g f 141 v n)) (Exists.intro (0) p141_77)
    (consAll (x := 269) (p := (fun v : Nat => ∃ n : Int, Has g f 141 v n)) (Exists.intro (-1) p141_269)
    (consAll (x := 169) (p := (fun v : Nat => ∃ n : Int, Has g f 141 v n)) (Exists.intro (0) p141_169)
    (consAll (x := 197) (p := (fun v : Nat => ∃ n : Int, Has g f 141 v n)) (Exists.intro (0) p141_197)
    (consAll (x := 29) (p := (fun v : Nat => ∃ n : Int, Has g f 141 v n)) (Exists.intro (0) p141_29)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 141 v n))))))))))),
    (consAll (x := (169,153,139)) (p := (fun e : Nat × Nat × Nat => circuit f 141 e.1 e.2.1 e.2.2 = g)) (makeTurn p141_169 p169_153 p153_139 p139_141 rfl)
    (consAll (x := (29,45,269)) (p := (fun e : Nat × Nat × Nat => circuit f 141 e.1 e.2.1 e.2.2 = g)) (makeTurn p141_29 p29_45 p45_269 p269_141 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 141 e.1 e.2.1 e.2.2 = g)))))⟩
  have g142 : GoodAt f g 142 :=
    ⟨(consAll (x := 141) (p := (fun v : Nat => ∃ n : Int, Has g f 142 v n)) (Exists.intro (0) p142_141)
    (consAll (x := 150) (p := (fun v : Nat => ∃ n : Int, Has g f 142 v n)) (Exists.intro (0) p142_150)
    (consAll (x := 78) (p := (fun v : Nat => ∃ n : Int, Has g f 142 v n)) (Exists.intro (0) p142_78)
    (consAll (x := 270) (p := (fun v : Nat => ∃ n : Int, Has g f 142 v n)) (Exists.intro (-1) p142_270)
    (consAll (x := 135) (p := (fun v : Nat => ∃ n : Int, Has g f 142 v n)) (Exists.intro (-1) p142_135)
    (consAll (x := 156) (p := (fun v : Nat => ∃ n : Int, Has g f 142 v n)) (Exists.intro (0) p142_156)
    (consAll (x := 170) (p := (fun v : Nat => ∃ n : Int, Has g f 142 v n)) (Exists.intro (0) p142_170)
    (consAll (x := 198) (p := (fun v : Nat => ∃ n : Int, Has g f 142 v n)) (Exists.intro (0) p142_198)
    (consAll (x := 30) (p := (fun v : Nat => ∃ n : Int, Has g f 142 v n)) (Exists.intro (0) p142_30)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 142 v n)))))))))))),
    (consAll (x := (30,46,270)) (p := (fun e : Nat × Nat × Nat => circuit f 142 e.1 e.2.1 e.2.2 = g)) (makeTurn p142_30 p30_46 p46_270 p270_142 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 142 e.1 e.2.1 e.2.2 = g))))⟩
  have g147 : GoodAt f g 147 :=
    ⟨(consAll (x := 149) (p := (fun v : Nat => ∃ n : Int, Has g f 147 v n)) (Exists.intro (0) p147_149)
    (consAll (x := 139) (p := (fun v : Nat => ∃ n : Int, Has g f 147 v n)) (Exists.intro (0) p147_139)
    (consAll (x := 163) (p := (fun v : Nat => ∃ n : Int, Has g f 147 v n)) (Exists.intro (-1) p147_163)
    (consAll (x := 83) (p := (fun v : Nat => ∃ n : Int, Has g f 147 v n)) (Exists.intro (0) p147_83)
    (consAll (x := 275) (p := (fun v : Nat => ∃ n : Int, Has g f 147 v n)) (Exists.intro (-1) p147_275)
    (consAll (x := 154) (p := (fun v : Nat => ∃ n : Int, Has g f 147 v n)) (Exists.intro (0) p147_154)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 147 v n))))))))),
    (consAll (x := (154,153,139)) (p := (fun e : Nat × Nat × Nat => circuit f 147 e.1 e.2.1 e.2.2 = g)) (makeTurn p147_154 p154_153 p153_139 p139_147 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 147 e.1 e.2.1 e.2.2 = g))))⟩
  have g149 : GoodAt f g 149 :=
    ⟨(consAll (x := 150) (p := (fun v : Nat => ∃ n : Int, Has g f 149 v n)) (Exists.intro (0) p149_150)
    (consAll (x := 147) (p := (fun v : Nat => ∃ n : Int, Has g f 149 v n)) (Exists.intro (0) p149_147)
    (consAll (x := 141) (p := (fun v : Nat => ∃ n : Int, Has g f 149 v n)) (Exists.intro (0) p149_141)
    (consAll (x := 165) (p := (fun v : Nat => ∃ n : Int, Has g f 149 v n)) (Exists.intro (0) p149_165)
    (consAll (x := 85) (p := (fun v : Nat => ∃ n : Int, Has g f 149 v n)) (Exists.intro (0) p149_85)
    (consAll (x := 277) (p := (fun v : Nat => ∃ n : Int, Has g f 149 v n)) (Exists.intro (0) p149_277)
    (consAll (x := 156) (p := (fun v : Nat => ∃ n : Int, Has g f 149 v n)) (Exists.intro (0) p149_156)
    (consAll (x := 135) (p := (fun v : Nat => ∃ n : Int, Has g f 149 v n)) (Exists.intro (-1) p149_135)
    (consAll (x := 177) (p := (fun v : Nat => ∃ n : Int, Has g f 149 v n)) (Exists.intro (0) p149_177)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 149 v n)))))))))))),
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 149 e.1 e.2.1 e.2.2 = g)))⟩
  have g150 : GoodAt f g 150 :=
    ⟨(consAll (x := 149) (p := (fun v : Nat => ∃ n : Int, Has g f 150 v n)) (Exists.intro (0) p150_149)
    (consAll (x := 142) (p := (fun v : Nat => ∃ n : Int, Has g f 150 v n)) (Exists.intro (0) p150_142)
    (consAll (x := 166) (p := (fun v : Nat => ∃ n : Int, Has g f 150 v n)) (Exists.intro (0) p150_166)
    (consAll (x := 86) (p := (fun v : Nat => ∃ n : Int, Has g f 150 v n)) (Exists.intro (0) p150_86)
    (consAll (x := 278) (p := (fun v : Nat => ∃ n : Int, Has g f 150 v n)) (Exists.intro (0) p150_278)
    (consAll (x := 178) (p := (fun v : Nat => ∃ n : Int, Has g f 150 v n)) (Exists.intro (0) p150_178)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 150 v n))))))))),
    (consAll (x := (166,180,178)) (p := (fun e : Nat × Nat × Nat => circuit f 150 e.1 e.2.1 e.2.2 = g)) (makeTurn p150_166 p166_180 p180_178 p178_150 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 150 e.1 e.2.1 e.2.2 = g))))⟩
  have g153 : GoodAt f g 153 :=
    ⟨(consAll (x := 154) (p := (fun v : Nat => ∃ n : Int, Has g f 153 v n)) (Exists.intro (-1) p153_154)
    (consAll (x := 169) (p := (fun v : Nat => ∃ n : Int, Has g f 153 v n)) (Exists.intro (-1) p153_169)
    (consAll (x := 89) (p := (fun v : Nat => ∃ n : Int, Has g f 153 v n)) (Exists.intro (-1) p153_89)
    (consAll (x := 281) (p := (fun v : Nat => ∃ n : Int, Has g f 153 v n)) (Exists.intro (-1) p153_281)
    (consAll (x := 139) (p := (fun v : Nat => ∃ n : Int, Has g f 153 v n)) (Exists.intro (0) p153_139)
    (consAll (x := 209) (p := (fun v : Nat => ∃ n : Int, Has g f 153 v n)) (Exists.intro (0) p153_209)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 153 v n))))))))),
    (consAll (x := (139,147,154)) (p := (fun e : Nat × Nat × Nat => circuit f 153 e.1 e.2.1 e.2.2 = g)) (makeTurn p153_139 p139_147 p147_154 p154_153 rfl)
    (consAll (x := (139,141,169)) (p := (fun e : Nat × Nat × Nat => circuit f 153 e.1 e.2.1 e.2.2 = g)) (makeTurn p153_139 p139_141 p141_169 p169_153 rfl)
    (consAll (x := (209,201,89)) (p := (fun e : Nat × Nat × Nat => circuit f 153 e.1 e.2.1 e.2.2 = g)) (makeTurn p153_209 p209_201 p201_89 p89_153 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 153 e.1 e.2.1 e.2.2 = g))))))⟩
  have g154 : GoodAt f g 154 :=
    ⟨(consAll (x := 153) (p := (fun v : Nat => ∃ n : Int, Has g f 154 v n)) (Exists.intro (1) p154_153)
    (consAll (x := 156) (p := (fun v : Nat => ∃ n : Int, Has g f 154 v n)) (Exists.intro (0) p154_156)
    (consAll (x := 170) (p := (fun v : Nat => ∃ n : Int, Has g f 154 v n)) (Exists.intro (0) p154_170)
    (consAll (x := 90) (p := (fun v : Nat => ∃ n : Int, Has g f 154 v n)) (Exists.intro (0) p154_90)
    (consAll (x := 282) (p := (fun v : Nat => ∃ n : Int, Has g f 154 v n)) (Exists.intro (0) p154_282)
    (consAll (x := 147) (p := (fun v : Nat => ∃ n : Int, Has g f 154 v n)) (Exists.intro (0) p154_147)
    (consAll (x := 210) (p := (fun v : Nat => ∃ n : Int, Has g f 154 v n)) (Exists.intro (0) p154_210)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 154 v n)))))))))),
    (consAll (x := (153,139,147)) (p := (fun e : Nat × Nat × Nat => circuit f 154 e.1 e.2.1 e.2.2 = g)) (makeTurn p154_153 p153_139 p139_147 p147_154 rfl)
    (consAll (x := (210,202,90)) (p := (fun e : Nat × Nat × Nat => circuit f 154 e.1 e.2.1 e.2.2 = g)) (makeTurn p154_210 p210_202 p202_90 p90_154 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 154 e.1 e.2.1 e.2.2 = g)))))⟩
  have g156 : GoodAt f g 156 :=
    ⟨(consAll (x := 154) (p := (fun v : Nat => ∃ n : Int, Has g f 156 v n)) (Exists.intro (0) p156_154)
    (consAll (x := 172) (p := (fun v : Nat => ∃ n : Int, Has g f 156 v n)) (Exists.intro (0) p156_172)
    (consAll (x := 92) (p := (fun v : Nat => ∃ n : Int, Has g f 156 v n)) (Exists.intro (0) p156_92)
    (consAll (x := 284) (p := (fun v : Nat => ∃ n : Int, Has g f 156 v n)) (Exists.intro (0) p156_284)
    (consAll (x := 149) (p := (fun v : Nat => ∃ n : Int, Has g f 156 v n)) (Exists.intro (0) p156_149)
    (consAll (x := 142) (p := (fun v : Nat => ∃ n : Int, Has g f 156 v n)) (Exists.intro (0) p156_142)
    (consAll (x := 184) (p := (fun v : Nat => ∃ n : Int, Has g f 156 v n)) (Exists.intro (0) p156_184)
    (consAll (x := 212) (p := (fun v : Nat => ∃ n : Int, Has g f 156 v n)) (Exists.intro (0) p156_212)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 156 v n))))))))))),
    (consAll (x := (212,204,92)) (p := (fun e : Nat × Nat × Nat => circuit f 156 e.1 e.2.1 e.2.2 = g)) (makeTurn p156_212 p212_204 p204_92 p92_156 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 156 e.1 e.2.1 e.2.2 = g))))⟩
  have g163 : GoodAt f g 163 :=
    ⟨(consAll (x := 165) (p := (fun v : Nat => ∃ n : Int, Has g f 163 v n)) (Exists.intro (1) p163_165)
    (consAll (x := 147) (p := (fun v : Nat => ∃ n : Int, Has g f 163 v n)) (Exists.intro (1) p163_147)
    (consAll (x := 99) (p := (fun v : Nat => ∃ n : Int, Has g f 163 v n)) (Exists.intro (1) p163_99)
    (consAll (x := 291) (p := (fun v : Nat => ∃ n : Int, Has g f 163 v n)) (Exists.intro (0) p163_291)
    (consAll (x := 170) (p := (fun v : Nat => ∃ n : Int, Has g f 163 v n)) (Exists.intro (1) p163_170)
    (consAll (x := 177) (p := (fun v : Nat => ∃ n : Int, Has g f 163 v n)) (Exists.intro (1) p163_177)
    (consAll (x := 135) (p := (fun v : Nat => ∃ n : Int, Has g f 163 v n)) (Exists.intro (0) p163_135)
    (consAll (x := 51) (p := (fun v : Nat => ∃ n : Int, Has g f 163 v n)) (Exists.intro (0) p163_51)
    (consAll (x := 387) (p := (fun v : Nat => ∃ n : Int, Has g f 163 v n)) (Exists.intro (0) p163_387)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 163 v n)))))))))))),
    (consAll (x := (99,43,51)) (p := (fun e : Nat × Nat × Nat => circuit f 163 e.1 e.2.1 e.2.2 = g)) (makeTurn p163_99 p99_43 p43_51 p51_163 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 163 e.1 e.2.1 e.2.2 = g))))⟩
  have g165 : GoodAt f g 165 :=
    ⟨(consAll (x := 166) (p := (fun v : Nat => ∃ n : Int, Has g f 165 v n)) (Exists.intro (0) p165_166)
    (consAll (x := 163) (p := (fun v : Nat => ∃ n : Int, Has g f 165 v n)) (Exists.intro (-1) p165_163)
    (consAll (x := 149) (p := (fun v : Nat => ∃ n : Int, Has g f 165 v n)) (Exists.intro (0) p165_149)
    (consAll (x := 101) (p := (fun v : Nat => ∃ n : Int, Has g f 165 v n)) (Exists.intro (0) p165_101)
    (consAll (x := 293) (p := (fun v : Nat => ∃ n : Int, Has g f 165 v n)) (Exists.intro (0) p165_293)
    (consAll (x := 172) (p := (fun v : Nat => ∃ n : Int, Has g f 165 v n)) (Exists.intro (0) p165_172)
    (consAll (x := 53) (p := (fun v : Nat => ∃ n : Int, Has g f 165 v n)) (Exists.intro (-1) p165_53)
    (consAll (x := 389) (p := (fun v : Nat => ∃ n : Int, Has g f 165 v n)) (Exists.intro (0) p165_389)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 165 v n))))))))))),
    (consAll (x := (166,180,172)) (p := (fun e : Nat × Nat × Nat => circuit f 165 e.1 e.2.1 e.2.2 = g)) (makeTurn p165_166 p166_180 p180_172 p172_165 rfl)
    (consAll (x := (101,45,53)) (p := (fun e : Nat × Nat × Nat => circuit f 165 e.1 e.2.1 e.2.2 = g)) (makeTurn p165_101 p101_45 p45_53 p53_165 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 165 e.1 e.2.1 e.2.2 = g)))))⟩
  have g166 : GoodAt f g 166 :=
    ⟨(consAll (x := 165) (p := (fun v : Nat => ∃ n : Int, Has g f 166 v n)) (Exists.intro (0) p166_165)
    (consAll (x := 150) (p := (fun v : Nat => ∃ n : Int, Has g f 166 v n)) (Exists.intro (0) p166_150)
    (consAll (x := 102) (p := (fun v : Nat => ∃ n : Int, Has g f 166 v n)) (Exists.intro (0) p166_102)
    (consAll (x := 294) (p := (fun v : Nat => ∃ n : Int, Has g f 166 v n)) (Exists.intro (0) p166_294)
    (consAll (x := 180) (p := (fun v : Nat => ∃ n : Int, Has g f 166 v n)) (Exists.intro (1) p166_180)
    (consAll (x := 54) (p := (fun v : Nat => ∃ n : Int, Has g f 166 v n)) (Exists.intro (-1) p166_54)
    (consAll (x := 390) (p := (fun v : Nat => ∃ n : Int, Has g f 166 v n)) (Exists.intro (0) p166_390)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 166 v n)))))))))),
    (consAll (x := (180,172,165)) (p := (fun e : Nat × Nat × Nat => circuit f 166 e.1 e.2.1 e.2.2 = g)) (makeTurn p166_180 p180_172 p172_165 p165_166 rfl)
    (consAll (x := (180,178,150)) (p := (fun e : Nat × Nat × Nat => circuit f 166 e.1 e.2.1 e.2.2 = g)) (makeTurn p166_180 p180_178 p178_150 p150_166 rfl)
    (consAll (x := (102,46,54)) (p := (fun e : Nat × Nat × Nat => circuit f 166 e.1 e.2.1 e.2.2 = g)) (makeTurn p166_102 p102_46 p46_54 p54_166 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 166 e.1 e.2.1 e.2.2 = g))))))⟩
  have g169 : GoodAt f g 169 :=
    ⟨(consAll (x := 170) (p := (fun v : Nat => ∃ n : Int, Has g f 169 v n)) (Exists.intro (0) p169_170)
    (consAll (x := 177) (p := (fun v : Nat => ∃ n : Int, Has g f 169 v n)) (Exists.intro (0) p169_177)
    (consAll (x := 153) (p := (fun v : Nat => ∃ n : Int, Has g f 169 v n)) (Exists.intro (1) p169_153)
    (consAll (x := 105) (p := (fun v : Nat => ∃ n : Int, Has g f 169 v n)) (Exists.intro (0) p169_105)
    (consAll (x := 297) (p := (fun v : Nat => ∃ n : Int, Has g f 169 v n)) (Exists.intro (0) p169_297)
    (consAll (x := 141) (p := (fun v : Nat => ∃ n : Int, Has g f 169 v n)) (Exists.intro (0) p169_141)
    (consAll (x := 225) (p := (fun v : Nat => ∃ n : Int, Has g f 169 v n)) (Exists.intro (0) p169_225)
    (consAll (x := 57) (p := (fun v : Nat => ∃ n : Int, Has g f 169 v n)) (Exists.intro (0) p169_57)
    (consAll (x := 393) (p := (fun v : Nat => ∃ n : Int, Has g f 169 v n)) (Exists.intro (0) p169_393)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 169 v n)))))))))))),
    (consAll (x := (153,139,141)) (p := (fun e : Nat × Nat × Nat => circuit f 169 e.1 e.2.1 e.2.2 = g)) (makeTurn p169_153 p153_139 p139_141 p141_169 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 169 e.1 e.2.1 e.2.2 = g))))⟩
  have g170 : GoodAt f g 170 :=
    ⟨(consAll (x := 169) (p := (fun v : Nat => ∃ n : Int, Has g f 170 v n)) (Exists.intro (0) p170_169)
    (consAll (x := 172) (p := (fun v : Nat => ∃ n : Int, Has g f 170 v n)) (Exists.intro (0) p170_172)
    (consAll (x := 178) (p := (fun v : Nat => ∃ n : Int, Has g f 170 v n)) (Exists.intro (0) p170_178)
    (consAll (x := 154) (p := (fun v : Nat => ∃ n : Int, Has g f 170 v n)) (Exists.intro (0) p170_154)
    (consAll (x := 106) (p := (fun v : Nat => ∃ n : Int, Has g f 170 v n)) (Exists.intro (0) p170_106)
    (consAll (x := 298) (p := (fun v : Nat => ∃ n : Int, Has g f 170 v n)) (Exists.intro (0) p170_298)
    (consAll (x := 163) (p := (fun v : Nat => ∃ n : Int, Has g f 170 v n)) (Exists.intro (-1) p170_163)
    (consAll (x := 184) (p := (fun v : Nat => ∃ n : Int, Has g f 170 v n)) (Exists.intro (0) p170_184)
    (consAll (x := 142) (p := (fun v : Nat => ∃ n : Int, Has g f 170 v n)) (Exists.intro (0) p170_142)
    (consAll (x := 226) (p := (fun v : Nat => ∃ n : Int, Has g f 170 v n)) (Exists.intro (0) p170_226)
    (consAll (x := 58) (p := (fun v : Nat => ∃ n : Int, Has g f 170 v n)) (Exists.intro (0) p170_58)
    (consAll (x := 394) (p := (fun v : Nat => ∃ n : Int, Has g f 170 v n)) (Exists.intro (0) p170_394)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 170 v n))))))))))))))),
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 170 e.1 e.2.1 e.2.2 = g)))⟩
  have g172 : GoodAt f g 172 :=
    ⟨(consAll (x := 170) (p := (fun v : Nat => ∃ n : Int, Has g f 172 v n)) (Exists.intro (0) p172_170)
    (consAll (x := 180) (p := (fun v : Nat => ∃ n : Int, Has g f 172 v n)) (Exists.intro (0) p172_180)
    (consAll (x := 156) (p := (fun v : Nat => ∃ n : Int, Has g f 172 v n)) (Exists.intro (0) p172_156)
    (consAll (x := 108) (p := (fun v : Nat => ∃ n : Int, Has g f 172 v n)) (Exists.intro (0) p172_108)
    (consAll (x := 300) (p := (fun v : Nat => ∃ n : Int, Has g f 172 v n)) (Exists.intro (0) p172_300)
    (consAll (x := 165) (p := (fun v : Nat => ∃ n : Int, Has g f 172 v n)) (Exists.intro (0) p172_165)
    (consAll (x := 228) (p := (fun v : Nat => ∃ n : Int, Has g f 172 v n)) (Exists.intro (0) p172_228)
    (consAll (x := 60) (p := (fun v : Nat => ∃ n : Int, Has g f 172 v n)) (Exists.intro (0) p172_60)
    (consAll (x := 396) (p := (fun v : Nat => ∃ n : Int, Has g f 172 v n)) (Exists.intro (0) p172_396)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 172 v n)))))))))))),
    (consAll (x := (165,166,180)) (p := (fun e : Nat × Nat × Nat => circuit f 172 e.1 e.2.1 e.2.2 = g)) (makeTurn p172_165 p165_166 p166_180 p180_172 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 172 e.1 e.2.1 e.2.2 = g))))⟩
  have g177 : GoodAt f g 177 :=
    ⟨(consAll (x := 178) (p := (fun v : Nat => ∃ n : Int, Has g f 177 v n)) (Exists.intro (0) p177_178)
    (consAll (x := 169) (p := (fun v : Nat => ∃ n : Int, Has g f 177 v n)) (Exists.intro (0) p177_169)
    (consAll (x := 113) (p := (fun v : Nat => ∃ n : Int, Has g f 177 v n)) (Exists.intro (0) p177_113)
    (consAll (x := 305) (p := (fun v : Nat => ∃ n : Int, Has g f 177 v n)) (Exists.intro (0) p177_305)
    (consAll (x := 184) (p := (fun v : Nat => ∃ n : Int, Has g f 177 v n)) (Exists.intro (0) p177_184)
    (consAll (x := 163) (p := (fun v : Nat => ∃ n : Int, Has g f 177 v n)) (Exists.intro (-1) p177_163)
    (consAll (x := 149) (p := (fun v : Nat => ∃ n : Int, Has g f 177 v n)) (Exists.intro (0) p177_149)
    (consAll (x := 401) (p := (fun v : Nat => ∃ n : Int, Has g f 177 v n)) (Exists.intro (0) p177_401)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 177 v n))))))))))),
    (consAll (x := (305,417,401)) (p := (fun e : Nat × Nat × Nat => circuit f 177 e.1 e.2.1 e.2.2 = g)) (makeTurn p177_305 p305_417 p417_401 p401_177 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 177 e.1 e.2.1 e.2.2 = g))))⟩
  have g178 : GoodAt f g 178 :=
    ⟨(consAll (x := 177) (p := (fun v : Nat => ∃ n : Int, Has g f 178 v n)) (Exists.intro (0) p178_177)
    (consAll (x := 180) (p := (fun v : Nat => ∃ n : Int, Has g f 178 v n)) (Exists.intro (0) p178_180)
    (consAll (x := 170) (p := (fun v : Nat => ∃ n : Int, Has g f 178 v n)) (Exists.intro (0) p178_170)
    (consAll (x := 114) (p := (fun v : Nat => ∃ n : Int, Has g f 178 v n)) (Exists.intro (0) p178_114)
    (consAll (x := 306) (p := (fun v : Nat => ∃ n : Int, Has g f 178 v n)) (Exists.intro (0) p178_306)
    (consAll (x := 150) (p := (fun v : Nat => ∃ n : Int, Has g f 178 v n)) (Exists.intro (0) p178_150)
    (consAll (x := 402) (p := (fun v : Nat => ∃ n : Int, Has g f 178 v n)) (Exists.intro (0) p178_402)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 178 v n)))))))))),
    (consAll (x := (150,166,180)) (p := (fun e : Nat × Nat × Nat => circuit f 178 e.1 e.2.1 e.2.2 = g)) (makeTurn p178_150 p150_166 p166_180 p180_178 rfl)
    (consAll (x := (306,418,402)) (p := (fun e : Nat × Nat × Nat => circuit f 178 e.1 e.2.1 e.2.2 = g)) (makeTurn p178_306 p306_418 p418_402 p402_178 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 178 e.1 e.2.1 e.2.2 = g)))))⟩
  have g180 : GoodAt f g 180 :=
    ⟨(consAll (x := 178) (p := (fun v : Nat => ∃ n : Int, Has g f 180 v n)) (Exists.intro (0) p180_178)
    (consAll (x := 172) (p := (fun v : Nat => ∃ n : Int, Has g f 180 v n)) (Exists.intro (0) p180_172)
    (consAll (x := 116) (p := (fun v : Nat => ∃ n : Int, Has g f 180 v n)) (Exists.intro (0) p180_116)
    (consAll (x := 308) (p := (fun v : Nat => ∃ n : Int, Has g f 180 v n)) (Exists.intro (0) p180_308)
    (consAll (x := 166) (p := (fun v : Nat => ∃ n : Int, Has g f 180 v n)) (Exists.intro (-1) p180_166)
    (consAll (x := 404) (p := (fun v : Nat => ∃ n : Int, Has g f 180 v n)) (Exists.intro (0) p180_404)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 180 v n))))))))),
    (consAll (x := (172,165,166)) (p := (fun e : Nat × Nat × Nat => circuit f 180 e.1 e.2.1 e.2.2 = g)) (makeTurn p180_172 p172_165 p165_166 p166_180 rfl)
    (consAll (x := (178,150,166)) (p := (fun e : Nat × Nat × Nat => circuit f 180 e.1 e.2.1 e.2.2 = g)) (makeTurn p180_178 p178_150 p150_166 p166_180 rfl)
    (consAll (x := (308,420,404)) (p := (fun e : Nat × Nat × Nat => circuit f 180 e.1 e.2.1 e.2.2 = g)) (makeTurn p180_308 p308_420 p420_404 p404_180 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 180 e.1 e.2.1 e.2.2 = g))))))⟩
  have g184 : GoodAt f g 184 :=
    ⟨(consAll (x := 120) (p := (fun v : Nat => ∃ n : Int, Has g f 184 v n)) (Exists.intro (0) p184_120)
    (consAll (x := 312) (p := (fun v : Nat => ∃ n : Int, Has g f 184 v n)) (Exists.intro (0) p184_312)
    (consAll (x := 177) (p := (fun v : Nat => ∃ n : Int, Has g f 184 v n)) (Exists.intro (0) p184_177)
    (consAll (x := 170) (p := (fun v : Nat => ∃ n : Int, Has g f 184 v n)) (Exists.intro (0) p184_170)
    (consAll (x := 156) (p := (fun v : Nat => ∃ n : Int, Has g f 184 v n)) (Exists.intro (0) p184_156)
    (consAll (x := 240) (p := (fun v : Nat => ∃ n : Int, Has g f 184 v n)) (Exists.intro (0) p184_240)
    (consAll (x := 408) (p := (fun v : Nat => ∃ n : Int, Has g f 184 v n)) (Exists.intro (0) p184_408)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 184 v n)))))))))),
    (consAll (x := (240,232,120)) (p := (fun e : Nat × Nat × Nat => circuit f 184 e.1 e.2.1 e.2.2 = g)) (makeTurn p184_240 p240_232 p232_120 p120_184 rfl)
    (consAll (x := (312,424,408)) (p := (fun e : Nat × Nat × Nat => circuit f 184 e.1 e.2.1 e.2.2 = g)) (makeTurn p184_312 p312_424 p424_408 p408_184 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 184 e.1 e.2.1 e.2.2 = g)))))⟩
  have g195 : GoodAt f g 195 :=
    ⟨(consAll (x := 197) (p := (fun v : Nat => ∃ n : Int, Has g f 195 v n)) (Exists.intro (0) p195_197)
    (consAll (x := 323) (p := (fun v : Nat => ∃ n : Int, Has g f 195 v n)) (Exists.intro (-1) p195_323)
    (consAll (x := 202) (p := (fun v : Nat => ∃ n : Int, Has g f 195 v n)) (Exists.intro (0) p195_202)
    (consAll (x := 209) (p := (fun v : Nat => ∃ n : Int, Has g f 195 v n)) (Exists.intro (0) p195_209)
    (consAll (x := 139) (p := (fun v : Nat => ∃ n : Int, Has g f 195 v n)) (Exists.intro (0) p195_139)
    (consAll (x := 83) (p := (fun v : Nat => ∃ n : Int, Has g f 195 v n)) (Exists.intro (0) p195_83)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 195 v n))))))))),
    (consAll (x := (197,225,209)) (p := (fun e : Nat × Nat × Nat => circuit f 195 e.1 e.2.1 e.2.2 = g)) (makeTurn p195_197 p197_225 p225_209 p209_195 rfl)
    (consAll (x := (83,99,323)) (p := (fun e : Nat × Nat × Nat => circuit f 195 e.1 e.2.1 e.2.2 = g)) (makeTurn p195_83 p83_99 p99_323 p323_195 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 195 e.1 e.2.1 e.2.2 = g)))))⟩
  have g197 : GoodAt f g 197 :=
    ⟨(consAll (x := 198) (p := (fun v : Nat => ∃ n : Int, Has g f 197 v n)) (Exists.intro (0) p197_198)
    (consAll (x := 195) (p := (fun v : Nat => ∃ n : Int, Has g f 197 v n)) (Exists.intro (0) p197_195)
    (consAll (x := 325) (p := (fun v : Nat => ∃ n : Int, Has g f 197 v n)) (Exists.intro (-1) p197_325)
    (consAll (x := 204) (p := (fun v : Nat => ∃ n : Int, Has g f 197 v n)) (Exists.intro (0) p197_204)
    (consAll (x := 225) (p := (fun v : Nat => ∃ n : Int, Has g f 197 v n)) (Exists.intro (0) p197_225)
    (consAll (x := 141) (p := (fun v : Nat => ∃ n : Int, Has g f 197 v n)) (Exists.intro (0) p197_141)
    (consAll (x := 85) (p := (fun v : Nat => ∃ n : Int, Has g f 197 v n)) (Exists.intro (0) p197_85)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 197 v n)))))))))),
    (consAll (x := (198,212,204)) (p := (fun e : Nat × Nat × Nat => circuit f 197 e.1 e.2.1 e.2.2 = g)) (makeTurn p197_198 p198_212 p212_204 p204_197 rfl)
    (consAll (x := (225,209,195)) (p := (fun e : Nat × Nat × Nat => circuit f 197 e.1 e.2.1 e.2.2 = g)) (makeTurn p197_225 p225_209 p209_195 p195_197 rfl)
    (consAll (x := (85,101,325)) (p := (fun e : Nat × Nat × Nat => circuit f 197 e.1 e.2.1 e.2.2 = g)) (makeTurn p197_85 p85_101 p101_325 p325_197 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 197 e.1 e.2.1 e.2.2 = g))))))⟩
  have g198 : GoodAt f g 198 :=
    ⟨(consAll (x := 197) (p := (fun v : Nat => ∃ n : Int, Has g f 198 v n)) (Exists.intro (0) p198_197)
    (consAll (x := 326) (p := (fun v : Nat => ∃ n : Int, Has g f 198 v n)) (Exists.intro (-1) p198_326)
    (consAll (x := 212) (p := (fun v : Nat => ∃ n : Int, Has g f 198 v n)) (Exists.intro (0) p198_212)
    (consAll (x := 226) (p := (fun v : Nat => ∃ n : Int, Has g f 198 v n)) (Exists.intro (0) p198_226)
    (consAll (x := 142) (p := (fun v : Nat => ∃ n : Int, Has g f 198 v n)) (Exists.intro (0) p198_142)
    (consAll (x := 86) (p := (fun v : Nat => ∃ n : Int, Has g f 198 v n)) (Exists.intro (0) p198_86)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 198 v n))))))))),
    (consAll (x := (212,204,197)) (p := (fun e : Nat × Nat × Nat => circuit f 198 e.1 e.2.1 e.2.2 = g)) (makeTurn p198_212 p212_204 p204_197 p197_198 rfl)
    (consAll (x := (86,102,326)) (p := (fun e : Nat × Nat × Nat => circuit f 198 e.1 e.2.1 e.2.2 = g)) (makeTurn p198_86 p86_102 p102_326 p326_198 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 198 e.1 e.2.1 e.2.2 = g)))))⟩
  have g201 : GoodAt f g 201 :=
    ⟨(consAll (x := 202) (p := (fun v : Nat => ∃ n : Int, Has g f 201 v n)) (Exists.intro (0) p201_202)
    (consAll (x := 209) (p := (fun v : Nat => ∃ n : Int, Has g f 201 v n)) (Exists.intro (0) p201_209)
    (consAll (x := 329) (p := (fun v : Nat => ∃ n : Int, Has g f 201 v n)) (Exists.intro (-1) p201_329)
    (consAll (x := 89) (p := (fun v : Nat => ∃ n : Int, Has g f 201 v n)) (Exists.intro (0) p201_89)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 201 v n))))))),
    (consAll (x := (89,153,209)) (p := (fun e : Nat × Nat × Nat => circuit f 201 e.1 e.2.1 e.2.2 = g)) (makeTurn p201_89 p89_153 p153_209 p209_201 rfl)
    (consAll (x := (89,105,329)) (p := (fun e : Nat × Nat × Nat => circuit f 201 e.1 e.2.1 e.2.2 = g)) (makeTurn p201_89 p89_105 p105_329 p329_201 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 201 e.1 e.2.1 e.2.2 = g)))))⟩
  have g202 : GoodAt f g 202 :=
    ⟨(consAll (x := 201) (p := (fun v : Nat => ∃ n : Int, Has g f 202 v n)) (Exists.intro (0) p202_201)
    (consAll (x := 204) (p := (fun v : Nat => ∃ n : Int, Has g f 202 v n)) (Exists.intro (0) p202_204)
    (consAll (x := 210) (p := (fun v : Nat => ∃ n : Int, Has g f 202 v n)) (Exists.intro (-1) p202_210)
    (consAll (x := 330) (p := (fun v : Nat => ∃ n : Int, Has g f 202 v n)) (Exists.intro (-1) p202_330)
    (consAll (x := 195) (p := (fun v : Nat => ∃ n : Int, Has g f 202 v n)) (Exists.intro (0) p202_195)
    (consAll (x := 216) (p := (fun v : Nat => ∃ n : Int, Has g f 202 v n)) (Exists.intro (0) p202_216)
    (consAll (x := 90) (p := (fun v : Nat => ∃ n : Int, Has g f 202 v n)) (Exists.intro (0) p202_90)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 202 v n)))))))))),
    (consAll (x := (204,232,216)) (p := (fun e : Nat × Nat × Nat => circuit f 202 e.1 e.2.1 e.2.2 = g)) (makeTurn p202_204 p204_232 p232_216 p216_202 rfl)
    (consAll (x := (90,154,210)) (p := (fun e : Nat × Nat × Nat => circuit f 202 e.1 e.2.1 e.2.2 = g)) (makeTurn p202_90 p90_154 p154_210 p210_202 rfl)
    (consAll (x := (90,106,330)) (p := (fun e : Nat × Nat × Nat => circuit f 202 e.1 e.2.1 e.2.2 = g)) (makeTurn p202_90 p90_106 p106_330 p330_202 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 202 e.1 e.2.1 e.2.2 = g))))))⟩
  have g204 : GoodAt f g 204 :=
    ⟨(consAll (x := 202) (p := (fun v : Nat => ∃ n : Int, Has g f 204 v n)) (Exists.intro (0) p204_202)
    (consAll (x := 212) (p := (fun v : Nat => ∃ n : Int, Has g f 204 v n)) (Exists.intro (-1) p204_212)
    (consAll (x := 332) (p := (fun v : Nat => ∃ n : Int, Has g f 204 v n)) (Exists.intro (-1) p204_332)
    (consAll (x := 197) (p := (fun v : Nat => ∃ n : Int, Has g f 204 v n)) (Exists.intro (0) p204_197)
    (consAll (x := 232) (p := (fun v : Nat => ∃ n : Int, Has g f 204 v n)) (Exists.intro (0) p204_232)
    (consAll (x := 92) (p := (fun v : Nat => ∃ n : Int, Has g f 204 v n)) (Exists.intro (0) p204_92)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 204 v n))))))))),
    (consAll (x := (197,198,212)) (p := (fun e : Nat × Nat × Nat => circuit f 204 e.1 e.2.1 e.2.2 = g)) (makeTurn p204_197 p197_198 p198_212 p212_204 rfl)
    (consAll (x := (232,216,202)) (p := (fun e : Nat × Nat × Nat => circuit f 204 e.1 e.2.1 e.2.2 = g)) (makeTurn p204_232 p232_216 p216_202 p202_204 rfl)
    (consAll (x := (92,156,212)) (p := (fun e : Nat × Nat × Nat => circuit f 204 e.1 e.2.1 e.2.2 = g)) (makeTurn p204_92 p92_156 p156_212 p212_204 rfl)
    (consAll (x := (92,108,332)) (p := (fun e : Nat × Nat × Nat => circuit f 204 e.1 e.2.1 e.2.2 = g)) (makeTurn p204_92 p92_108 p108_332 p332_204 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 204 e.1 e.2.1 e.2.2 = g)))))))⟩
  have g209 : GoodAt f g 209 :=
    ⟨(consAll (x := 210) (p := (fun v : Nat => ∃ n : Int, Has g f 209 v n)) (Exists.intro (-1) p209_210)
    (consAll (x := 201) (p := (fun v : Nat => ∃ n : Int, Has g f 209 v n)) (Exists.intro (0) p209_201)
    (consAll (x := 225) (p := (fun v : Nat => ∃ n : Int, Has g f 209 v n)) (Exists.intro (-1) p209_225)
    (consAll (x := 337) (p := (fun v : Nat => ∃ n : Int, Has g f 209 v n)) (Exists.intro (-1) p209_337)
    (consAll (x := 216) (p := (fun v : Nat => ∃ n : Int, Has g f 209 v n)) (Exists.intro (0) p209_216)
    (consAll (x := 195) (p := (fun v : Nat => ∃ n : Int, Has g f 209 v n)) (Exists.intro (0) p209_195)
    (consAll (x := 153) (p := (fun v : Nat => ∃ n : Int, Has g f 209 v n)) (Exists.intro (0) p209_153)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 209 v n)))))))))),
    (consAll (x := (195,197,225)) (p := (fun e : Nat × Nat × Nat => circuit f 209 e.1 e.2.1 e.2.2 = g)) (makeTurn p209_195 p195_197 p197_225 p225_209 rfl)
    (consAll (x := (201,89,153)) (p := (fun e : Nat × Nat × Nat => circuit f 209 e.1 e.2.1 e.2.2 = g)) (makeTurn p209_201 p201_89 p89_153 p153_209 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 209 e.1 e.2.1 e.2.2 = g)))))⟩
  have g210 : GoodAt f g 210 :=
    ⟨(consAll (x := 209) (p := (fun v : Nat => ∃ n : Int, Has g f 210 v n)) (Exists.intro (1) p210_209)
    (consAll (x := 212) (p := (fun v : Nat => ∃ n : Int, Has g f 210 v n)) (Exists.intro (0) p210_212)
    (consAll (x := 202) (p := (fun v : Nat => ∃ n : Int, Has g f 210 v n)) (Exists.intro (1) p210_202)
    (consAll (x := 226) (p := (fun v : Nat => ∃ n : Int, Has g f 210 v n)) (Exists.intro (0) p210_226)
    (consAll (x := 338) (p := (fun v : Nat => ∃ n : Int, Has g f 210 v n)) (Exists.intro (0) p210_338)
    (consAll (x := 154) (p := (fun v : Nat => ∃ n : Int, Has g f 210 v n)) (Exists.intro (0) p210_154)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 210 v n))))))))),
    (consAll (x := (202,90,154)) (p := (fun e : Nat × Nat × Nat => circuit f 210 e.1 e.2.1 e.2.2 = g)) (makeTurn p210_202 p202_90 p90_154 p154_210 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 210 e.1 e.2.1 e.2.2 = g))))⟩
  have g212 : GoodAt f g 212 :=
    ⟨(consAll (x := 210) (p := (fun v : Nat => ∃ n : Int, Has g f 212 v n)) (Exists.intro (0) p212_210)
    (consAll (x := 204) (p := (fun v : Nat => ∃ n : Int, Has g f 212 v n)) (Exists.intro (1) p212_204)
    (consAll (x := 228) (p := (fun v : Nat => ∃ n : Int, Has g f 212 v n)) (Exists.intro (0) p212_228)
    (consAll (x := 340) (p := (fun v : Nat => ∃ n : Int, Has g f 212 v n)) (Exists.intro (0) p212_340)
    (consAll (x := 198) (p := (fun v : Nat => ∃ n : Int, Has g f 212 v n)) (Exists.intro (0) p212_198)
    (consAll (x := 240) (p := (fun v : Nat => ∃ n : Int, Has g f 212 v n)) (Exists.intro (0) p212_240)
    (consAll (x := 156) (p := (fun v : Nat => ∃ n : Int, Has g f 212 v n)) (Exists.intro (0) p212_156)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 212 v n)))))))))),
    (consAll (x := (204,197,198)) (p := (fun e : Nat × Nat × Nat => circuit f 212 e.1 e.2.1 e.2.2 = g)) (makeTurn p212_204 p204_197 p197_198 p198_212 rfl)
    (consAll (x := (204,92,156)) (p := (fun e : Nat × Nat × Nat => circuit f 212 e.1 e.2.1 e.2.2 = g)) (makeTurn p212_204 p204_92 p92_156 p156_212 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 212 e.1 e.2.1 e.2.2 = g)))))⟩
  have g216 : GoodAt f g 216 :=
    ⟨(consAll (x := 232) (p := (fun v : Nat => ∃ n : Int, Has g f 216 v n)) (Exists.intro (-1) p216_232)
    (consAll (x := 344) (p := (fun v : Nat => ∃ n : Int, Has g f 216 v n)) (Exists.intro (-1) p216_344)
    (consAll (x := 209) (p := (fun v : Nat => ∃ n : Int, Has g f 216 v n)) (Exists.intro (0) p216_209)
    (consAll (x := 202) (p := (fun v : Nat => ∃ n : Int, Has g f 216 v n)) (Exists.intro (0) p216_202)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 216 v n))))))),
    (consAll (x := (202,204,232)) (p := (fun e : Nat × Nat × Nat => circuit f 216 e.1 e.2.1 e.2.2 = g)) (makeTurn p216_202 p202_204 p204_232 p232_216 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 216 e.1 e.2.1 e.2.2 = g))))⟩
  have g225 : GoodAt f g 225 :=
    ⟨(consAll (x := 226) (p := (fun v : Nat => ∃ n : Int, Has g f 225 v n)) (Exists.intro (0) p225_226)
    (consAll (x := 209) (p := (fun v : Nat => ∃ n : Int, Has g f 225 v n)) (Exists.intro (1) p225_209)
    (consAll (x := 353) (p := (fun v : Nat => ∃ n : Int, Has g f 225 v n)) (Exists.intro (0) p225_353)
    (consAll (x := 232) (p := (fun v : Nat => ∃ n : Int, Has g f 225 v n)) (Exists.intro (0) p225_232)
    (consAll (x := 197) (p := (fun v : Nat => ∃ n : Int, Has g f 225 v n)) (Exists.intro (0) p225_197)
    (consAll (x := 169) (p := (fun v : Nat => ∃ n : Int, Has g f 225 v n)) (Exists.intro (0) p225_169)
    (consAll (x := 113) (p := (fun v : Nat => ∃ n : Int, Has g f 225 v n)) (Exists.intro (0) p225_113)
    (consAll (x := 449) (p := (fun v : Nat => ∃ n : Int, Has g f 225 v n)) (Exists.intro (0) p225_449)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 225 v n))))))))))),
    (consAll (x := (226,240,232)) (p := (fun e : Nat × Nat × Nat => circuit f 225 e.1 e.2.1 e.2.2 = g)) (makeTurn p225_226 p226_240 p240_232 p232_225 rfl)
    (consAll (x := (209,195,197)) (p := (fun e : Nat × Nat × Nat => circuit f 225 e.1 e.2.1 e.2.2 = g)) (makeTurn p225_209 p209_195 p195_197 p197_225 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 225 e.1 e.2.1 e.2.2 = g)))))⟩
  have g226 : GoodAt f g 226 :=
    ⟨(consAll (x := 225) (p := (fun v : Nat => ∃ n : Int, Has g f 226 v n)) (Exists.intro (0) p226_225)
    (consAll (x := 228) (p := (fun v : Nat => ∃ n : Int, Has g f 226 v n)) (Exists.intro (0) p226_228)
    (consAll (x := 210) (p := (fun v : Nat => ∃ n : Int, Has g f 226 v n)) (Exists.intro (0) p226_210)
    (consAll (x := 354) (p := (fun v : Nat => ∃ n : Int, Has g f 226 v n)) (Exists.intro (0) p226_354)
    (consAll (x := 240) (p := (fun v : Nat => ∃ n : Int, Has g f 226 v n)) (Exists.intro (0) p226_240)
    (consAll (x := 198) (p := (fun v : Nat => ∃ n : Int, Has g f 226 v n)) (Exists.intro (0) p226_198)
    (consAll (x := 170) (p := (fun v : Nat => ∃ n : Int, Has g f 226 v n)) (Exists.intro (0) p226_170)
    (consAll (x := 114) (p := (fun v : Nat => ∃ n : Int, Has g f 226 v n)) (Exists.intro (0) p226_114)
    (consAll (x := 450) (p := (fun v : Nat => ∃ n : Int, Has g f 226 v n)) (Exists.intro (0) p226_450)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 226 v n)))))))))))),
    (consAll (x := (240,232,225)) (p := (fun e : Nat × Nat × Nat => circuit f 226 e.1 e.2.1 e.2.2 = g)) (makeTurn p226_240 p240_232 p232_225 p225_226 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 226 e.1 e.2.1 e.2.2 = g))))⟩
  have g228 : GoodAt f g 228 :=
    ⟨(consAll (x := 226) (p := (fun v : Nat => ∃ n : Int, Has g f 228 v n)) (Exists.intro (0) p228_226)
    (consAll (x := 212) (p := (fun v : Nat => ∃ n : Int, Has g f 228 v n)) (Exists.intro (0) p228_212)
    (consAll (x := 356) (p := (fun v : Nat => ∃ n : Int, Has g f 228 v n)) (Exists.intro (0) p228_356)
    (consAll (x := 172) (p := (fun v : Nat => ∃ n : Int, Has g f 228 v n)) (Exists.intro (0) p228_172)
    (consAll (x := 116) (p := (fun v : Nat => ∃ n : Int, Has g f 228 v n)) (Exists.intro (0) p228_116)
    (consAll (x := 452) (p := (fun v : Nat => ∃ n : Int, Has g f 228 v n)) (Exists.intro (0) p228_452)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 228 v n))))))))),
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 228 e.1 e.2.1 e.2.2 = g)))⟩
  have g232 : GoodAt f g 232 :=
    ⟨(consAll (x := 240) (p := (fun v : Nat => ∃ n : Int, Has g f 232 v n)) (Exists.intro (-1) p232_240)
    (consAll (x := 216) (p := (fun v : Nat => ∃ n : Int, Has g f 232 v n)) (Exists.intro (1) p232_216)
    (consAll (x := 360) (p := (fun v : Nat => ∃ n : Int, Has g f 232 v n)) (Exists.intro (0) p232_360)
    (consAll (x := 225) (p := (fun v : Nat => ∃ n : Int, Has g f 232 v n)) (Exists.intro (0) p232_225)
    (consAll (x := 204) (p := (fun v : Nat => ∃ n : Int, Has g f 232 v n)) (Exists.intro (0) p232_204)
    (consAll (x := 120) (p := (fun v : Nat => ∃ n : Int, Has g f 232 v n)) (Exists.intro (0) p232_120)
    (consAll (x := 456) (p := (fun v : Nat => ∃ n : Int, Has g f 232 v n)) (Exists.intro (0) p232_456)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 232 v n)))))))))),
    (consAll (x := (225,226,240)) (p := (fun e : Nat × Nat × Nat => circuit f 232 e.1 e.2.1 e.2.2 = g)) (makeTurn p232_225 p225_226 p226_240 p240_232 rfl)
    (consAll (x := (216,202,204)) (p := (fun e : Nat × Nat × Nat => circuit f 232 e.1 e.2.1 e.2.2 = g)) (makeTurn p232_216 p216_202 p202_204 p204_232 rfl)
    (consAll (x := (120,184,240)) (p := (fun e : Nat × Nat × Nat => circuit f 232 e.1 e.2.1 e.2.2 = g)) (makeTurn p232_120 p120_184 p184_240 p240_232 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 232 e.1 e.2.1 e.2.2 = g))))))⟩
  have g240 : GoodAt f g 240 :=
    ⟨(consAll (x := 232) (p := (fun v : Nat => ∃ n : Int, Has g f 240 v n)) (Exists.intro (1) p240_232)
    (consAll (x := 368) (p := (fun v : Nat => ∃ n : Int, Has g f 240 v n)) (Exists.intro (0) p240_368)
    (consAll (x := 226) (p := (fun v : Nat => ∃ n : Int, Has g f 240 v n)) (Exists.intro (0) p240_226)
    (consAll (x := 212) (p := (fun v : Nat => ∃ n : Int, Has g f 240 v n)) (Exists.intro (0) p240_212)
    (consAll (x := 184) (p := (fun v : Nat => ∃ n : Int, Has g f 240 v n)) (Exists.intro (0) p240_184)
    (consAll (x := 464) (p := (fun v : Nat => ∃ n : Int, Has g f 240 v n)) (Exists.intro (0) p240_464)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 240 v n))))))))),
    (consAll (x := (232,225,226)) (p := (fun e : Nat × Nat × Nat => circuit f 240 e.1 e.2.1 e.2.2 = g)) (makeTurn p240_232 p232_225 p225_226 p226_240 rfl)
    (consAll (x := (232,120,184)) (p := (fun e : Nat × Nat × Nat => circuit f 240 e.1 e.2.1 e.2.2 = g)) (makeTurn p240_232 p232_120 p120_184 p184_240 rfl)
    (consAll (x := (368,480,464)) (p := (fun e : Nat × Nat × Nat => circuit f 240 e.1 e.2.1 e.2.2 = g)) (makeTurn p240_368 p368_480 p480_464 p464_240 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 240 e.1 e.2.1 e.2.2 = g))))))⟩
  have g263 : GoodAt f g 263 :=
    ⟨(consAll (x := 135) (p := (fun v : Nat => ∃ n : Int, Has g f 263 v n)) (Exists.intro (1) p263_135)
    (consAll (x := 270) (p := (fun v : Nat => ∃ n : Int, Has g f 263 v n)) (Exists.intro (1) p263_270)
    (consAll (x := 277) (p := (fun v : Nat => ∃ n : Int, Has g f 263 v n)) (Exists.intro (2) p263_277)
    (consAll (x := 291) (p := (fun v : Nat => ∃ n : Int, Has g f 263 v n)) (Exists.intro (1) p263_291)
    (consAll (x := 39) (p := (fun v : Nat => ∃ n : Int, Has g f 263 v n)) (Exists.intro (0) p263_39)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 263 v n)))))))),
    (consAll (x := (135,23,39)) (p := (fun e : Nat × Nat × Nat => circuit f 263 e.1 e.2.1 e.2.2 = g)) (makeTurn p263_135 p135_23 p23_39 p39_263 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 263 e.1 e.2.1 e.2.2 = g))))⟩
  have g267 : GoodAt f g 267 :=
    ⟨(consAll (x := 269) (p := (fun v : Nat => ∃ n : Int, Has g f 267 v n)) (Exists.intro (0) p267_269)
    (consAll (x := 275) (p := (fun v : Nat => ∃ n : Int, Has g f 267 v n)) (Exists.intro (0) p267_275)
    (consAll (x := 139) (p := (fun v : Nat => ∃ n : Int, Has g f 267 v n)) (Exists.intro (1) p267_139)
    (consAll (x := 281) (p := (fun v : Nat => ∃ n : Int, Has g f 267 v n)) (Exists.intro (0) p267_281)
    (consAll (x := 323) (p := (fun v : Nat => ∃ n : Int, Has g f 267 v n)) (Exists.intro (0) p267_323)
    (consAll (x := 43) (p := (fun v : Nat => ∃ n : Int, Has g f 267 v n)) (Exists.intro (0) p267_43)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 267 v n))))))))),
    (consAll (x := (275,282,281)) (p := (fun e : Nat × Nat × Nat => circuit f 267 e.1 e.2.1 e.2.2 = g)) (makeTurn p267_275 p275_282 p282_281 p281_267 rfl)
    (consAll (x := (269,297,281)) (p := (fun e : Nat × Nat × Nat => circuit f 267 e.1 e.2.1 e.2.2 = g)) (makeTurn p267_269 p269_297 p297_281 p281_267 rfl)
    (consAll (x := (275,387,323)) (p := (fun e : Nat × Nat × Nat => circuit f 267 e.1 e.2.1 e.2.2 = g)) (makeTurn p267_275 p275_387 p387_323 p323_267 rfl)
    (consAll (x := (139,27,43)) (p := (fun e : Nat × Nat × Nat => circuit f 267 e.1 e.2.1 e.2.2 = g)) (makeTurn p267_139 p139_27 p27_43 p43_267 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 267 e.1 e.2.1 e.2.2 = g)))))))⟩
  have g269 : GoodAt f g 269 :=
    ⟨(consAll (x := 270) (p := (fun v : Nat => ∃ n : Int, Has g f 269 v n)) (Exists.intro (0) p269_270)
    (consAll (x := 267) (p := (fun v : Nat => ∃ n : Int, Has g f 269 v n)) (Exists.intro (0) p269_267)
    (consAll (x := 277) (p := (fun v : Nat => ∃ n : Int, Has g f 269 v n)) (Exists.intro (1) p269_277)
    (consAll (x := 141) (p := (fun v : Nat => ∃ n : Int, Has g f 269 v n)) (Exists.intro (1) p269_141)
    (consAll (x := 297) (p := (fun v : Nat => ∃ n : Int, Has g f 269 v n)) (Exists.intro (1) p269_297)
    (consAll (x := 325) (p := (fun v : Nat => ∃ n : Int, Has g f 269 v n)) (Exists.intro (0) p269_325)
    (consAll (x := 45) (p := (fun v : Nat => ∃ n : Int, Has g f 269 v n)) (Exists.intro (0) p269_45)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 269 v n)))))))))),
    (consAll (x := (297,281,267)) (p := (fun e : Nat × Nat × Nat => circuit f 269 e.1 e.2.1 e.2.2 = g)) (makeTurn p269_297 p297_281 p281_267 p267_269 rfl)
    (consAll (x := (277,389,325)) (p := (fun e : Nat × Nat × Nat => circuit f 269 e.1 e.2.1 e.2.2 = g)) (makeTurn p269_277 p277_389 p389_325 p325_269 rfl)
    (consAll (x := (141,29,45)) (p := (fun e : Nat × Nat × Nat => circuit f 269 e.1 e.2.1 e.2.2 = g)) (makeTurn p269_141 p141_29 p29_45 p45_269 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 269 e.1 e.2.1 e.2.2 = g))))))⟩
  have g270 : GoodAt f g 270 :=
    ⟨(consAll (x := 269) (p := (fun v : Nat => ∃ n : Int, Has g f 270 v n)) (Exists.intro (0) p270_269)
    (consAll (x := 278) (p := (fun v : Nat => ∃ n : Int, Has g f 270 v n)) (Exists.intro (1) p270_278)
    (consAll (x := 142) (p := (fun v : Nat => ∃ n : Int, Has g f 270 v n)) (Exists.intro (1) p270_142)
    (consAll (x := 263) (p := (fun v : Nat => ∃ n : Int, Has g f 270 v n)) (Exists.intro (-1) p270_263)
    (consAll (x := 284) (p := (fun v : Nat => ∃ n : Int, Has g f 270 v n)) (Exists.intro (1) p270_284)
    (consAll (x := 298) (p := (fun v : Nat => ∃ n : Int, Has g f 270 v n)) (Exists.intro (1) p270_298)
    (consAll (x := 326) (p := (fun v : Nat => ∃ n : Int, Has g f 270 v n)) (Exists.intro (0) p270_326)
    (consAll (x := 46) (p := (fun v : Nat => ∃ n : Int, Has g f 270 v n)) (Exists.intro (0) p270_46)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 270 v n))))))))))),
    (consAll (x := (278,390,326)) (p := (fun e : Nat × Nat × Nat => circuit f 270 e.1 e.2.1 e.2.2 = g)) (makeTurn p270_278 p278_390 p390_326 p326_270 rfl)
    (consAll (x := (142,30,46)) (p := (fun e : Nat × Nat × Nat => circuit f 270 e.1 e.2.1 e.2.2 = g)) (makeTurn p270_142 p142_30 p30_46 p46_270 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 270 e.1 e.2.1 e.2.2 = g)))))⟩
  have g275 : GoodAt f g 275 :=
    ⟨(consAll (x := 277) (p := (fun v : Nat => ∃ n : Int, Has g f 275 v n)) (Exists.intro (1) p275_277)
    (consAll (x := 267) (p := (fun v : Nat => ∃ n : Int, Has g f 275 v n)) (Exists.intro (0) p275_267)
    (consAll (x := 291) (p := (fun v : Nat => ∃ n : Int, Has g f 275 v n)) (Exists.intro (0) p275_291)
    (consAll (x := 147) (p := (fun v : Nat => ∃ n : Int, Has g f 275 v n)) (Exists.intro (1) p275_147)
    (consAll (x := 282) (p := (fun v : Nat => ∃ n : Int, Has g f 275 v n)) (Exists.intro (1) p275_282)
    (consAll (x := 387) (p := (fun v : Nat => ∃ n : Int, Has g f 275 v n)) (Exists.intro (0) p275_387)
    (consAll (x := 51) (p := (fun v : Nat => ∃ n : Int, Has g f 275 v n)) (Exists.intro (0) p275_51)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 275 v n)))))))))),
    (consAll (x := (282,281,267)) (p := (fun e : Nat × Nat × Nat => circuit f 275 e.1 e.2.1 e.2.2 = g)) (makeTurn p275_282 p282_281 p281_267 p267_275 rfl)
    (consAll (x := (387,323,267)) (p := (fun e : Nat × Nat × Nat => circuit f 275 e.1 e.2.1 e.2.2 = g)) (makeTurn p275_387 p387_323 p323_267 p267_275 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 275 e.1 e.2.1 e.2.2 = g)))))⟩
  have g277 : GoodAt f g 277 :=
    ⟨(consAll (x := 278) (p := (fun v : Nat => ∃ n : Int, Has g f 277 v n)) (Exists.intro (0) p277_278)
    (consAll (x := 275) (p := (fun v : Nat => ∃ n : Int, Has g f 277 v n)) (Exists.intro (-1) p277_275)
    (consAll (x := 269) (p := (fun v : Nat => ∃ n : Int, Has g f 277 v n)) (Exists.intro (-1) p277_269)
    (consAll (x := 293) (p := (fun v : Nat => ∃ n : Int, Has g f 277 v n)) (Exists.intro (0) p277_293)
    (consAll (x := 149) (p := (fun v : Nat => ∃ n : Int, Has g f 277 v n)) (Exists.intro (0) p277_149)
    (consAll (x := 284) (p := (fun v : Nat => ∃ n : Int, Has g f 277 v n)) (Exists.intro (0) p277_284)
    (consAll (x := 263) (p := (fun v : Nat => ∃ n : Int, Has g f 277 v n)) (Exists.intro (-2) p277_263)
    (consAll (x := 305) (p := (fun v : Nat => ∃ n : Int, Has g f 277 v n)) (Exists.intro (0) p277_305)
    (consAll (x := 389) (p := (fun v : Nat => ∃ n : Int, Has g f 277 v n)) (Exists.intro (0) p277_389)
    (consAll (x := 53) (p := (fun v : Nat => ∃ n : Int, Has g f 277 v n)) (Exists.intro (-1) p277_53)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 277 v n))))))))))))),
    (consAll (x := (389,325,269)) (p := (fun e : Nat × Nat × Nat => circuit f 277 e.1 e.2.1 e.2.2 = g)) (makeTurn p277_389 p389_325 p325_269 p269_277 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 277 e.1 e.2.1 e.2.2 = g))))⟩
  have g278 : GoodAt f g 278 :=
    ⟨(consAll (x := 277) (p := (fun v : Nat => ∃ n : Int, Has g f 278 v n)) (Exists.intro (0) p278_277)
    (consAll (x := 270) (p := (fun v : Nat => ∃ n : Int, Has g f 278 v n)) (Exists.intro (-1) p278_270)
    (consAll (x := 294) (p := (fun v : Nat => ∃ n : Int, Has g f 278 v n)) (Exists.intro (0) p278_294)
    (consAll (x := 150) (p := (fun v : Nat => ∃ n : Int, Has g f 278 v n)) (Exists.intro (0) p278_150)
    (consAll (x := 306) (p := (fun v : Nat => ∃ n : Int, Has g f 278 v n)) (Exists.intro (0) p278_306)
    (consAll (x := 390) (p := (fun v : Nat => ∃ n : Int, Has g f 278 v n)) (Exists.intro (0) p278_390)
    (consAll (x := 54) (p := (fun v : Nat => ∃ n : Int, Has g f 278 v n)) (Exists.intro (-1) p278_54)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 278 v n)))))))))),
    (consAll (x := (294,308,306)) (p := (fun e : Nat × Nat × Nat => circuit f 278 e.1 e.2.1 e.2.2 = g)) (makeTurn p278_294 p294_308 p308_306 p306_278 rfl)
    (consAll (x := (390,326,270)) (p := (fun e : Nat × Nat × Nat => circuit f 278 e.1 e.2.1 e.2.2 = g)) (makeTurn p278_390 p390_326 p326_270 p270_278 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 278 e.1 e.2.1 e.2.2 = g)))))⟩
  have g281 : GoodAt f g 281 :=
    ⟨(consAll (x := 282) (p := (fun v : Nat => ∃ n : Int, Has g f 281 v n)) (Exists.intro (0) p281_282)
    (consAll (x := 297) (p := (fun v : Nat => ∃ n : Int, Has g f 281 v n)) (Exists.intro (0) p281_297)
    (consAll (x := 153) (p := (fun v : Nat => ∃ n : Int, Has g f 281 v n)) (Exists.intro (1) p281_153)
    (consAll (x := 267) (p := (fun v : Nat => ∃ n : Int, Has g f 281 v n)) (Exists.intro (0) p281_267)
    (consAll (x := 337) (p := (fun v : Nat => ∃ n : Int, Has g f 281 v n)) (Exists.intro (0) p281_337)
    (consAll (x := 393) (p := (fun v : Nat => ∃ n : Int, Has g f 281 v n)) (Exists.intro (0) p281_393)
    (consAll (x := 57) (p := (fun v : Nat => ∃ n : Int, Has g f 281 v n)) (Exists.intro (0) p281_57)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 281 v n)))))))))),
    (consAll (x := (267,275,282)) (p := (fun e : Nat × Nat × Nat => circuit f 281 e.1 e.2.1 e.2.2 = g)) (makeTurn p281_267 p267_275 p275_282 p282_281 rfl)
    (consAll (x := (267,269,297)) (p := (fun e : Nat × Nat × Nat => circuit f 281 e.1 e.2.1 e.2.2 = g)) (makeTurn p281_267 p267_269 p269_297 p297_281 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 281 e.1 e.2.1 e.2.2 = g)))))⟩
  have g282 : GoodAt f g 282 :=
    ⟨(consAll (x := 281) (p := (fun v : Nat => ∃ n : Int, Has g f 282 v n)) (Exists.intro (0) p282_281)
    (consAll (x := 284) (p := (fun v : Nat => ∃ n : Int, Has g f 282 v n)) (Exists.intro (0) p282_284)
    (consAll (x := 298) (p := (fun v : Nat => ∃ n : Int, Has g f 282 v n)) (Exists.intro (0) p282_298)
    (consAll (x := 154) (p := (fun v : Nat => ∃ n : Int, Has g f 282 v n)) (Exists.intro (0) p282_154)
    (consAll (x := 275) (p := (fun v : Nat => ∃ n : Int, Has g f 282 v n)) (Exists.intro (-1) p282_275)
    (consAll (x := 338) (p := (fun v : Nat => ∃ n : Int, Has g f 282 v n)) (Exists.intro (0) p282_338)
    (consAll (x := 394) (p := (fun v : Nat => ∃ n : Int, Has g f 282 v n)) (Exists.intro (0) p282_394)
    (consAll (x := 58) (p := (fun v : Nat => ∃ n : Int, Has g f 282 v n)) (Exists.intro (0) p282_58)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 282 v n))))))))))),
    (consAll (x := (281,267,275)) (p := (fun e : Nat × Nat × Nat => circuit f 282 e.1 e.2.1 e.2.2 = g)) (makeTurn p282_281 p281_267 p267_275 p275_282 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 282 e.1 e.2.1 e.2.2 = g))))⟩
  have g284 : GoodAt f g 284 :=
    ⟨(consAll (x := 282) (p := (fun v : Nat => ∃ n : Int, Has g f 284 v n)) (Exists.intro (0) p284_282)
    (consAll (x := 300) (p := (fun v : Nat => ∃ n : Int, Has g f 284 v n)) (Exists.intro (0) p284_300)
    (consAll (x := 156) (p := (fun v : Nat => ∃ n : Int, Has g f 284 v n)) (Exists.intro (0) p284_156)
    (consAll (x := 277) (p := (fun v : Nat => ∃ n : Int, Has g f 284 v n)) (Exists.intro (0) p284_277)
    (consAll (x := 270) (p := (fun v : Nat => ∃ n : Int, Has g f 284 v n)) (Exists.intro (-1) p284_270)
    (consAll (x := 312) (p := (fun v : Nat => ∃ n : Int, Has g f 284 v n)) (Exists.intro (0) p284_312)
    (consAll (x := 340) (p := (fun v : Nat => ∃ n : Int, Has g f 284 v n)) (Exists.intro (0) p284_340)
    (consAll (x := 396) (p := (fun v : Nat => ∃ n : Int, Has g f 284 v n)) (Exists.intro (0) p284_396)
    (consAll (x := 60) (p := (fun v : Nat => ∃ n : Int, Has g f 284 v n)) (Exists.intro (0) p284_60)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 284 v n)))))))))))),
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 284 e.1 e.2.1 e.2.2 = g)))⟩
  have g291 : GoodAt f g 291 :=
    ⟨(consAll (x := 293) (p := (fun v : Nat => ∃ n : Int, Has g f 291 v n)) (Exists.intro (1) p291_293)
    (consAll (x := 275) (p := (fun v : Nat => ∃ n : Int, Has g f 291 v n)) (Exists.intro (0) p291_275)
    (consAll (x := 163) (p := (fun v : Nat => ∃ n : Int, Has g f 291 v n)) (Exists.intro (0) p291_163)
    (consAll (x := 298) (p := (fun v : Nat => ∃ n : Int, Has g f 291 v n)) (Exists.intro (1) p291_298)
    (consAll (x := 305) (p := (fun v : Nat => ∃ n : Int, Has g f 291 v n)) (Exists.intro (1) p291_305)
    (consAll (x := 263) (p := (fun v : Nat => ∃ n : Int, Has g f 291 v n)) (Exists.intro (-1) p291_263)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 291 v n))))))))),
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 291 e.1 e.2.1 e.2.2 = g)))⟩
  have g293 : GoodAt f g 293 :=
    ⟨(consAll (x := 294) (p := (fun v : Nat => ∃ n : Int, Has g f 293 v n)) (Exists.intro (0) p293_294)
    (consAll (x := 291) (p := (fun v : Nat => ∃ n : Int, Has g f 293 v n)) (Exists.intro (-1) p293_291)
    (consAll (x := 277) (p := (fun v : Nat => ∃ n : Int, Has g f 293 v n)) (Exists.intro (0) p293_277)
    (consAll (x := 165) (p := (fun v : Nat => ∃ n : Int, Has g f 293 v n)) (Exists.intro (0) p293_165)
    (consAll (x := 300) (p := (fun v : Nat => ∃ n : Int, Has g f 293 v n)) (Exists.intro (0) p293_300)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 293 v n)))))))),
    (consAll (x := (294,308,300)) (p := (fun e : Nat × Nat × Nat => circuit f 293 e.1 e.2.1 e.2.2 = g)) (makeTurn p293_294 p294_308 p308_300 p300_293 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 293 e.1 e.2.1 e.2.2 = g))))⟩
  have g294 : GoodAt f g 294 :=
    ⟨(consAll (x := 293) (p := (fun v : Nat => ∃ n : Int, Has g f 294 v n)) (Exists.intro (0) p294_293)
    (consAll (x := 278) (p := (fun v : Nat => ∃ n : Int, Has g f 294 v n)) (Exists.intro (0) p294_278)
    (consAll (x := 166) (p := (fun v : Nat => ∃ n : Int, Has g f 294 v n)) (Exists.intro (0) p294_166)
    (consAll (x := 308) (p := (fun v : Nat => ∃ n : Int, Has g f 294 v n)) (Exists.intro (1) p294_308)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 294 v n))))))),
    (consAll (x := (308,300,293)) (p := (fun e : Nat × Nat × Nat => circuit f 294 e.1 e.2.1 e.2.2 = g)) (makeTurn p294_308 p308_300 p300_293 p293_294 rfl)
    (consAll (x := (308,306,278)) (p := (fun e : Nat × Nat × Nat => circuit f 294 e.1 e.2.1 e.2.2 = g)) (makeTurn p294_308 p308_306 p306_278 p278_294 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 294 e.1 e.2.1 e.2.2 = g)))))⟩
  have g297 : GoodAt f g 297 :=
    ⟨(consAll (x := 298) (p := (fun v : Nat => ∃ n : Int, Has g f 297 v n)) (Exists.intro (0) p297_298)
    (consAll (x := 305) (p := (fun v : Nat => ∃ n : Int, Has g f 297 v n)) (Exists.intro (0) p297_305)
    (consAll (x := 281) (p := (fun v : Nat => ∃ n : Int, Has g f 297 v n)) (Exists.intro (0) p297_281)
    (consAll (x := 169) (p := (fun v : Nat => ∃ n : Int, Has g f 297 v n)) (Exists.intro (0) p297_169)
    (consAll (x := 269) (p := (fun v : Nat => ∃ n : Int, Has g f 297 v n)) (Exists.intro (-1) p297_269)
    (consAll (x := 353) (p := (fun v : Nat => ∃ n : Int, Has g f 297 v n)) (Exists.intro (0) p297_353)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 297 v n))))))))),
    (consAll (x := (281,267,269)) (p := (fun e : Nat × Nat × Nat => circuit f 297 e.1 e.2.1 e.2.2 = g)) (makeTurn p297_281 p281_267 p267_269 p269_297 rfl)
    (consAll (x := (305,417,353)) (p := (fun e : Nat × Nat × Nat => circuit f 297 e.1 e.2.1 e.2.2 = g)) (makeTurn p297_305 p305_417 p417_353 p353_297 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 297 e.1 e.2.1 e.2.2 = g)))))⟩
  have g298 : GoodAt f g 298 :=
    ⟨(consAll (x := 297) (p := (fun v : Nat => ∃ n : Int, Has g f 298 v n)) (Exists.intro (0) p298_297)
    (consAll (x := 300) (p := (fun v : Nat => ∃ n : Int, Has g f 298 v n)) (Exists.intro (0) p298_300)
    (consAll (x := 306) (p := (fun v : Nat => ∃ n : Int, Has g f 298 v n)) (Exists.intro (0) p298_306)
    (consAll (x := 282) (p := (fun v : Nat => ∃ n : Int, Has g f 298 v n)) (Exists.intro (0) p298_282)
    (consAll (x := 170) (p := (fun v : Nat => ∃ n : Int, Has g f 298 v n)) (Exists.intro (0) p298_170)
    (consAll (x := 291) (p := (fun v : Nat => ∃ n : Int, Has g f 298 v n)) (Exists.intro (-1) p298_291)
    (consAll (x := 312) (p := (fun v : Nat => ∃ n : Int, Has g f 298 v n)) (Exists.intro (0) p298_312)
    (consAll (x := 270) (p := (fun v : Nat => ∃ n : Int, Has g f 298 v n)) (Exists.intro (-1) p298_270)
    (consAll (x := 354) (p := (fun v : Nat => ∃ n : Int, Has g f 298 v n)) (Exists.intro (0) p298_354)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 298 v n)))))))))))),
    (consAll (x := (306,418,354)) (p := (fun e : Nat × Nat × Nat => circuit f 298 e.1 e.2.1 e.2.2 = g)) (makeTurn p298_306 p306_418 p418_354 p354_298 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 298 e.1 e.2.1 e.2.2 = g))))⟩
  have g300 : GoodAt f g 300 :=
    ⟨(consAll (x := 298) (p := (fun v : Nat => ∃ n : Int, Has g f 300 v n)) (Exists.intro (0) p300_298)
    (consAll (x := 308) (p := (fun v : Nat => ∃ n : Int, Has g f 300 v n)) (Exists.intro (0) p300_308)
    (consAll (x := 284) (p := (fun v : Nat => ∃ n : Int, Has g f 300 v n)) (Exists.intro (0) p300_284)
    (consAll (x := 172) (p := (fun v : Nat => ∃ n : Int, Has g f 300 v n)) (Exists.intro (0) p300_172)
    (consAll (x := 293) (p := (fun v : Nat => ∃ n : Int, Has g f 300 v n)) (Exists.intro (0) p300_293)
    (consAll (x := 356) (p := (fun v : Nat => ∃ n : Int, Has g f 300 v n)) (Exists.intro (0) p300_356)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 300 v n))))))))),
    (consAll (x := (293,294,308)) (p := (fun e : Nat × Nat × Nat => circuit f 300 e.1 e.2.1 e.2.2 = g)) (makeTurn p300_293 p293_294 p294_308 p308_300 rfl)
    (consAll (x := (308,420,356)) (p := (fun e : Nat × Nat × Nat => circuit f 300 e.1 e.2.1 e.2.2 = g)) (makeTurn p300_308 p308_420 p420_356 p356_300 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 300 e.1 e.2.1 e.2.2 = g)))))⟩
  have g305 : GoodAt f g 305 :=
    ⟨(consAll (x := 306) (p := (fun v : Nat => ∃ n : Int, Has g f 305 v n)) (Exists.intro (0) p305_306)
    (consAll (x := 297) (p := (fun v : Nat => ∃ n : Int, Has g f 305 v n)) (Exists.intro (0) p305_297)
    (consAll (x := 177) (p := (fun v : Nat => ∃ n : Int, Has g f 305 v n)) (Exists.intro (0) p305_177)
    (consAll (x := 312) (p := (fun v : Nat => ∃ n : Int, Has g f 305 v n)) (Exists.intro (0) p305_312)
    (consAll (x := 291) (p := (fun v : Nat => ∃ n : Int, Has g f 305 v n)) (Exists.intro (-1) p305_291)
    (consAll (x := 277) (p := (fun v : Nat => ∃ n : Int, Has g f 305 v n)) (Exists.intro (0) p305_277)
    (consAll (x := 417) (p := (fun v : Nat => ∃ n : Int, Has g f 305 v n)) (Exists.intro (1) p305_417)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 305 v n)))))))))),
    (consAll (x := (417,353,297)) (p := (fun e : Nat × Nat × Nat => circuit f 305 e.1 e.2.1 e.2.2 = g)) (makeTurn p305_417 p417_353 p353_297 p297_305 rfl)
    (consAll (x := (417,401,177)) (p := (fun e : Nat × Nat × Nat => circuit f 305 e.1 e.2.1 e.2.2 = g)) (makeTurn p305_417 p417_401 p401_177 p177_305 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 305 e.1 e.2.1 e.2.2 = g)))))⟩
  have g306 : GoodAt f g 306 :=
    ⟨(consAll (x := 305) (p := (fun v : Nat => ∃ n : Int, Has g f 306 v n)) (Exists.intro (0) p306_305)
    (consAll (x := 308) (p := (fun v : Nat => ∃ n : Int, Has g f 306 v n)) (Exists.intro (0) p306_308)
    (consAll (x := 298) (p := (fun v : Nat => ∃ n : Int, Has g f 306 v n)) (Exists.intro (0) p306_298)
    (consAll (x := 178) (p := (fun v : Nat => ∃ n : Int, Has g f 306 v n)) (Exists.intro (0) p306_178)
    (consAll (x := 278) (p := (fun v : Nat => ∃ n : Int, Has g f 306 v n)) (Exists.intro (0) p306_278)
    (consAll (x := 418) (p := (fun v : Nat => ∃ n : Int, Has g f 306 v n)) (Exists.intro (1) p306_418)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 306 v n))))))))),
    (consAll (x := (278,294,308)) (p := (fun e : Nat × Nat × Nat => circuit f 306 e.1 e.2.1 e.2.2 = g)) (makeTurn p306_278 p278_294 p294_308 p308_306 rfl)
    (consAll (x := (418,354,298)) (p := (fun e : Nat × Nat × Nat => circuit f 306 e.1 e.2.1 e.2.2 = g)) (makeTurn p306_418 p418_354 p354_298 p298_306 rfl)
    (consAll (x := (418,402,178)) (p := (fun e : Nat × Nat × Nat => circuit f 306 e.1 e.2.1 e.2.2 = g)) (makeTurn p306_418 p418_402 p402_178 p178_306 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 306 e.1 e.2.1 e.2.2 = g))))))⟩
  have g308 : GoodAt f g 308 :=
    ⟨(consAll (x := 306) (p := (fun v : Nat => ∃ n : Int, Has g f 308 v n)) (Exists.intro (0) p308_306)
    (consAll (x := 300) (p := (fun v : Nat => ∃ n : Int, Has g f 308 v n)) (Exists.intro (0) p308_300)
    (consAll (x := 180) (p := (fun v : Nat => ∃ n : Int, Has g f 308 v n)) (Exists.intro (0) p308_180)
    (consAll (x := 294) (p := (fun v : Nat => ∃ n : Int, Has g f 308 v n)) (Exists.intro (-1) p308_294)
    (consAll (x := 420) (p := (fun v : Nat => ∃ n : Int, Has g f 308 v n)) (Exists.intro (1) p308_420)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 308 v n)))))))),
    (consAll (x := (300,293,294)) (p := (fun e : Nat × Nat × Nat => circuit f 308 e.1 e.2.1 e.2.2 = g)) (makeTurn p308_300 p300_293 p293_294 p294_308 rfl)
    (consAll (x := (306,278,294)) (p := (fun e : Nat × Nat × Nat => circuit f 308 e.1 e.2.1 e.2.2 = g)) (makeTurn p308_306 p306_278 p278_294 p294_308 rfl)
    (consAll (x := (420,356,300)) (p := (fun e : Nat × Nat × Nat => circuit f 308 e.1 e.2.1 e.2.2 = g)) (makeTurn p308_420 p420_356 p356_300 p300_308 rfl)
    (consAll (x := (420,404,180)) (p := (fun e : Nat × Nat × Nat => circuit f 308 e.1 e.2.1 e.2.2 = g)) (makeTurn p308_420 p420_404 p404_180 p180_308 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 308 e.1 e.2.1 e.2.2 = g)))))))⟩
  have g312 : GoodAt f g 312 :=
    ⟨(consAll (x := 184) (p := (fun v : Nat => ∃ n : Int, Has g f 312 v n)) (Exists.intro (0) p312_184)
    (consAll (x := 305) (p := (fun v : Nat => ∃ n : Int, Has g f 312 v n)) (Exists.intro (0) p312_305)
    (consAll (x := 298) (p := (fun v : Nat => ∃ n : Int, Has g f 312 v n)) (Exists.intro (0) p312_298)
    (consAll (x := 284) (p := (fun v : Nat => ∃ n : Int, Has g f 312 v n)) (Exists.intro (0) p312_284)
    (consAll (x := 368) (p := (fun v : Nat => ∃ n : Int, Has g f 312 v n)) (Exists.intro (0) p312_368)
    (consAll (x := 424) (p := (fun v : Nat => ∃ n : Int, Has g f 312 v n)) (Exists.intro (0) p312_424)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 312 v n))))))))),
    (consAll (x := (424,408,184)) (p := (fun e : Nat × Nat × Nat => circuit f 312 e.1 e.2.1 e.2.2 = g)) (makeTurn p312_424 p424_408 p408_184 p184_312 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 312 e.1 e.2.1 e.2.2 = g))))⟩
  have g323 : GoodAt f g 323 :=
    ⟨(consAll (x := 325) (p := (fun v : Nat => ∃ n : Int, Has g f 323 v n)) (Exists.intro (0) p323_325)
    (consAll (x := 387) (p := (fun v : Nat => ∃ n : Int, Has g f 323 v n)) (Exists.intro (-1) p323_387)
    (consAll (x := 195) (p := (fun v : Nat => ∃ n : Int, Has g f 323 v n)) (Exists.intro (1) p323_195)
    (consAll (x := 330) (p := (fun v : Nat => ∃ n : Int, Has g f 323 v n)) (Exists.intro (0) p323_330)
    (consAll (x := 337) (p := (fun v : Nat => ∃ n : Int, Has g f 323 v n)) (Exists.intro (0) p323_337)
    (consAll (x := 267) (p := (fun v : Nat => ∃ n : Int, Has g f 323 v n)) (Exists.intro (0) p323_267)
    (consAll (x := 99) (p := (fun v : Nat => ∃ n : Int, Has g f 323 v n)) (Exists.intro (0) p323_99)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 323 v n)))))))))),
    (consAll (x := (325,353,337)) (p := (fun e : Nat × Nat × Nat => circuit f 323 e.1 e.2.1 e.2.2 = g)) (makeTurn p323_325 p325_353 p353_337 p337_323 rfl)
    (consAll (x := (267,275,387)) (p := (fun e : Nat × Nat × Nat => circuit f 323 e.1 e.2.1 e.2.2 = g)) (makeTurn p323_267 p267_275 p275_387 p387_323 rfl)
    (consAll (x := (195,83,99)) (p := (fun e : Nat × Nat × Nat => circuit f 323 e.1 e.2.1 e.2.2 = g)) (makeTurn p323_195 p195_83 p83_99 p99_323 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 323 e.1 e.2.1 e.2.2 = g))))))⟩
  have g325 : GoodAt f g 325 :=
    ⟨(consAll (x := 326) (p := (fun v : Nat => ∃ n : Int, Has g f 325 v n)) (Exists.intro (0) p325_326)
    (consAll (x := 323) (p := (fun v : Nat => ∃ n : Int, Has g f 325 v n)) (Exists.intro (0) p325_323)
    (consAll (x := 389) (p := (fun v : Nat => ∃ n : Int, Has g f 325 v n)) (Exists.intro (0) p325_389)
    (consAll (x := 197) (p := (fun v : Nat => ∃ n : Int, Has g f 325 v n)) (Exists.intro (1) p325_197)
    (consAll (x := 332) (p := (fun v : Nat => ∃ n : Int, Has g f 325 v n)) (Exists.intro (0) p325_332)
    (consAll (x := 353) (p := (fun v : Nat => ∃ n : Int, Has g f 325 v n)) (Exists.intro (1) p325_353)
    (consAll (x := 269) (p := (fun v : Nat => ∃ n : Int, Has g f 325 v n)) (Exists.intro (0) p325_269)
    (consAll (x := 101) (p := (fun v : Nat => ∃ n : Int, Has g f 325 v n)) (Exists.intro (0) p325_101)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 325 v n))))))))))),
    (consAll (x := (326,340,332)) (p := (fun e : Nat × Nat × Nat => circuit f 325 e.1 e.2.1 e.2.2 = g)) (makeTurn p325_326 p326_340 p340_332 p332_325 rfl)
    (consAll (x := (353,337,323)) (p := (fun e : Nat × Nat × Nat => circuit f 325 e.1 e.2.1 e.2.2 = g)) (makeTurn p325_353 p353_337 p337_323 p323_325 rfl)
    (consAll (x := (269,277,389)) (p := (fun e : Nat × Nat × Nat => circuit f 325 e.1 e.2.1 e.2.2 = g)) (makeTurn p325_269 p269_277 p277_389 p389_325 rfl)
    (consAll (x := (197,85,101)) (p := (fun e : Nat × Nat × Nat => circuit f 325 e.1 e.2.1 e.2.2 = g)) (makeTurn p325_197 p197_85 p85_101 p101_325 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 325 e.1 e.2.1 e.2.2 = g)))))))⟩
  have g326 : GoodAt f g 326 :=
    ⟨(consAll (x := 325) (p := (fun v : Nat => ∃ n : Int, Has g f 326 v n)) (Exists.intro (0) p326_325)
    (consAll (x := 390) (p := (fun v : Nat => ∃ n : Int, Has g f 326 v n)) (Exists.intro (0) p326_390)
    (consAll (x := 198) (p := (fun v : Nat => ∃ n : Int, Has g f 326 v n)) (Exists.intro (1) p326_198)
    (consAll (x := 340) (p := (fun v : Nat => ∃ n : Int, Has g f 326 v n)) (Exists.intro (1) p326_340)
    (consAll (x := 354) (p := (fun v : Nat => ∃ n : Int, Has g f 326 v n)) (Exists.intro (1) p326_354)
    (consAll (x := 270) (p := (fun v : Nat => ∃ n : Int, Has g f 326 v n)) (Exists.intro (0) p326_270)
    (consAll (x := 102) (p := (fun v : Nat => ∃ n : Int, Has g f 326 v n)) (Exists.intro (0) p326_102)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 326 v n)))))))))),
    (consAll (x := (340,332,325)) (p := (fun e : Nat × Nat × Nat => circuit f 326 e.1 e.2.1 e.2.2 = g)) (makeTurn p326_340 p340_332 p332_325 p325_326 rfl)
    (consAll (x := (270,278,390)) (p := (fun e : Nat × Nat × Nat => circuit f 326 e.1 e.2.1 e.2.2 = g)) (makeTurn p326_270 p270_278 p278_390 p390_326 rfl)
    (consAll (x := (198,86,102)) (p := (fun e : Nat × Nat × Nat => circuit f 326 e.1 e.2.1 e.2.2 = g)) (makeTurn p326_198 p198_86 p86_102 p102_326 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 326 e.1 e.2.1 e.2.2 = g))))))⟩
  have g329 : GoodAt f g 329 :=
    ⟨(consAll (x := 330) (p := (fun v : Nat => ∃ n : Int, Has g f 329 v n)) (Exists.intro (0) p329_330)
    (consAll (x := 337) (p := (fun v : Nat => ∃ n : Int, Has g f 329 v n)) (Exists.intro (0) p329_337)
    (consAll (x := 393) (p := (fun v : Nat => ∃ n : Int, Has g f 329 v n)) (Exists.intro (0) p329_393)
    (consAll (x := 201) (p := (fun v : Nat => ∃ n : Int, Has g f 329 v n)) (Exists.intro (1) p329_201)
    (consAll (x := 105) (p := (fun v : Nat => ∃ n : Int, Has g f 329 v n)) (Exists.intro (0) p329_105)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 329 v n)))))))),
    (consAll (x := (201,89,105)) (p := (fun e : Nat × Nat × Nat => circuit f 329 e.1 e.2.1 e.2.2 = g)) (makeTurn p329_201 p201_89 p89_105 p105_329 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 329 e.1 e.2.1 e.2.2 = g))))⟩
  have g330 : GoodAt f g 330 :=
    ⟨(consAll (x := 329) (p := (fun v : Nat => ∃ n : Int, Has g f 330 v n)) (Exists.intro (0) p330_329)
    (consAll (x := 332) (p := (fun v : Nat => ∃ n : Int, Has g f 330 v n)) (Exists.intro (0) p330_332)
    (consAll (x := 338) (p := (fun v : Nat => ∃ n : Int, Has g f 330 v n)) (Exists.intro (0) p330_338)
    (consAll (x := 394) (p := (fun v : Nat => ∃ n : Int, Has g f 330 v n)) (Exists.intro (0) p330_394)
    (consAll (x := 202) (p := (fun v : Nat => ∃ n : Int, Has g f 330 v n)) (Exists.intro (1) p330_202)
    (consAll (x := 323) (p := (fun v : Nat => ∃ n : Int, Has g f 330 v n)) (Exists.intro (0) p330_323)
    (consAll (x := 344) (p := (fun v : Nat => ∃ n : Int, Has g f 330 v n)) (Exists.intro (0) p330_344)
    (consAll (x := 106) (p := (fun v : Nat => ∃ n : Int, Has g f 330 v n)) (Exists.intro (0) p330_106)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 330 v n))))))))))),
    (consAll (x := (332,360,344)) (p := (fun e : Nat × Nat × Nat => circuit f 330 e.1 e.2.1 e.2.2 = g)) (makeTurn p330_332 p332_360 p360_344 p344_330 rfl)
    (consAll (x := (202,90,106)) (p := (fun e : Nat × Nat × Nat => circuit f 330 e.1 e.2.1 e.2.2 = g)) (makeTurn p330_202 p202_90 p90_106 p106_330 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 330 e.1 e.2.1 e.2.2 = g)))))⟩
  have g332 : GoodAt f g 332 :=
    ⟨(consAll (x := 330) (p := (fun v : Nat => ∃ n : Int, Has g f 332 v n)) (Exists.intro (0) p332_330)
    (consAll (x := 340) (p := (fun v : Nat => ∃ n : Int, Has g f 332 v n)) (Exists.intro (0) p332_340)
    (consAll (x := 396) (p := (fun v : Nat => ∃ n : Int, Has g f 332 v n)) (Exists.intro (0) p332_396)
    (consAll (x := 204) (p := (fun v : Nat => ∃ n : Int, Has g f 332 v n)) (Exists.intro (1) p332_204)
    (consAll (x := 325) (p := (fun v : Nat => ∃ n : Int, Has g f 332 v n)) (Exists.intro (0) p332_325)
    (consAll (x := 360) (p := (fun v : Nat => ∃ n : Int, Has g f 332 v n)) (Exists.intro (1) p332_360)
    (consAll (x := 108) (p := (fun v : Nat => ∃ n : Int, Has g f 332 v n)) (Exists.intro (0) p332_108)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 332 v n)))))))))),
    (consAll (x := (325,326,340)) (p := (fun e : Nat × Nat × Nat => circuit f 332 e.1 e.2.1 e.2.2 = g)) (makeTurn p332_325 p325_326 p326_340 p340_332 rfl)
    (consAll (x := (360,344,330)) (p := (fun e : Nat × Nat × Nat => circuit f 332 e.1 e.2.1 e.2.2 = g)) (makeTurn p332_360 p360_344 p344_330 p330_332 rfl)
    (consAll (x := (204,92,108)) (p := (fun e : Nat × Nat × Nat => circuit f 332 e.1 e.2.1 e.2.2 = g)) (makeTurn p332_204 p204_92 p92_108 p108_332 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 332 e.1 e.2.1 e.2.2 = g))))))⟩
  have g337 : GoodAt f g 337 :=
    ⟨(consAll (x := 338) (p := (fun v : Nat => ∃ n : Int, Has g f 337 v n)) (Exists.intro (0) p337_338)
    (consAll (x := 329) (p := (fun v : Nat => ∃ n : Int, Has g f 337 v n)) (Exists.intro (0) p337_329)
    (consAll (x := 353) (p := (fun v : Nat => ∃ n : Int, Has g f 337 v n)) (Exists.intro (0) p337_353)
    (consAll (x := 401) (p := (fun v : Nat => ∃ n : Int, Has g f 337 v n)) (Exists.intro (0) p337_401)
    (consAll (x := 209) (p := (fun v : Nat => ∃ n : Int, Has g f 337 v n)) (Exists.intro (1) p337_209)
    (consAll (x := 344) (p := (fun v : Nat => ∃ n : Int, Has g f 337 v n)) (Exists.intro (0) p337_344)
    (consAll (x := 323) (p := (fun v : Nat => ∃ n : Int, Has g f 337 v n)) (Exists.intro (0) p337_323)
    (consAll (x := 281) (p := (fun v : Nat => ∃ n : Int, Has g f 337 v n)) (Exists.intro (0) p337_281)
    (consAll (x := 449) (p := (fun v : Nat => ∃ n : Int, Has g f 337 v n)) (Exists.intro (0) p337_449)
    (consAll (x := 113) (p := (fun v : Nat => ∃ n : Int, Has g f 337 v n)) (Exists.intro (0) p337_113)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 337 v n))))))))))))),
    (consAll (x := (323,325,353)) (p := (fun e : Nat × Nat × Nat => circuit f 337 e.1 e.2.1 e.2.2 = g)) (makeTurn p337_323 p323_325 p325_353 p353_337 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 337 e.1 e.2.1 e.2.2 = g))))⟩
  have g338 : GoodAt f g 338 :=
    ⟨(consAll (x := 337) (p := (fun v : Nat => ∃ n : Int, Has g f 338 v n)) (Exists.intro (0) p338_337)
    (consAll (x := 340) (p := (fun v : Nat => ∃ n : Int, Has g f 338 v n)) (Exists.intro (0) p338_340)
    (consAll (x := 330) (p := (fun v : Nat => ∃ n : Int, Has g f 338 v n)) (Exists.intro (0) p338_330)
    (consAll (x := 354) (p := (fun v : Nat => ∃ n : Int, Has g f 338 v n)) (Exists.intro (0) p338_354)
    (consAll (x := 402) (p := (fun v : Nat => ∃ n : Int, Has g f 338 v n)) (Exists.intro (0) p338_402)
    (consAll (x := 210) (p := (fun v : Nat => ∃ n : Int, Has g f 338 v n)) (Exists.intro (0) p338_210)
    (consAll (x := 282) (p := (fun v : Nat => ∃ n : Int, Has g f 338 v n)) (Exists.intro (0) p338_282)
    (consAll (x := 450) (p := (fun v : Nat => ∃ n : Int, Has g f 338 v n)) (Exists.intro (0) p338_450)
    (consAll (x := 114) (p := (fun v : Nat => ∃ n : Int, Has g f 338 v n)) (Exists.intro (0) p338_114)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 338 v n)))))))))))),
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 338 e.1 e.2.1 e.2.2 = g)))⟩
  have g340 : GoodAt f g 340 :=
    ⟨(consAll (x := 338) (p := (fun v : Nat => ∃ n : Int, Has g f 340 v n)) (Exists.intro (0) p340_338)
    (consAll (x := 332) (p := (fun v : Nat => ∃ n : Int, Has g f 340 v n)) (Exists.intro (0) p340_332)
    (consAll (x := 356) (p := (fun v : Nat => ∃ n : Int, Has g f 340 v n)) (Exists.intro (0) p340_356)
    (consAll (x := 404) (p := (fun v : Nat => ∃ n : Int, Has g f 340 v n)) (Exists.intro (0) p340_404)
    (consAll (x := 212) (p := (fun v : Nat => ∃ n : Int, Has g f 340 v n)) (Exists.intro (0) p340_212)
    (consAll (x := 326) (p := (fun v : Nat => ∃ n : Int, Has g f 340 v n)) (Exists.intro (-1) p340_326)
    (consAll (x := 368) (p := (fun v : Nat => ∃ n : Int, Has g f 340 v n)) (Exists.intro (0) p340_368)
    (consAll (x := 284) (p := (fun v : Nat => ∃ n : Int, Has g f 340 v n)) (Exists.intro (0) p340_284)
    (consAll (x := 452) (p := (fun v : Nat => ∃ n : Int, Has g f 340 v n)) (Exists.intro (0) p340_452)
    (consAll (x := 116) (p := (fun v : Nat => ∃ n : Int, Has g f 340 v n)) (Exists.intro (0) p340_116)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 340 v n))))))))))))),
    (consAll (x := (332,325,326)) (p := (fun e : Nat × Nat × Nat => circuit f 340 e.1 e.2.1 e.2.2 = g)) (makeTurn p340_332 p332_325 p325_326 p326_340 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 340 e.1 e.2.1 e.2.2 = g))))⟩
  have g344 : GoodAt f g 344 :=
    ⟨(consAll (x := 360) (p := (fun v : Nat => ∃ n : Int, Has g f 344 v n)) (Exists.intro (0) p344_360)
    (consAll (x := 408) (p := (fun v : Nat => ∃ n : Int, Has g f 344 v n)) (Exists.intro (0) p344_408)
    (consAll (x := 216) (p := (fun v : Nat => ∃ n : Int, Has g f 344 v n)) (Exists.intro (1) p344_216)
    (consAll (x := 337) (p := (fun v : Nat => ∃ n : Int, Has g f 344 v n)) (Exists.intro (0) p344_337)
    (consAll (x := 330) (p := (fun v : Nat => ∃ n : Int, Has g f 344 v n)) (Exists.intro (0) p344_330)
    (consAll (x := 456) (p := (fun v : Nat => ∃ n : Int, Has g f 344 v n)) (Exists.intro (0) p344_456)
    (consAll (x := 120) (p := (fun v : Nat => ∃ n : Int, Has g f 344 v n)) (Exists.intro (0) p344_120)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 344 v n)))))))))),
    (consAll (x := (330,332,360)) (p := (fun e : Nat × Nat × Nat => circuit f 344 e.1 e.2.1 e.2.2 = g)) (makeTurn p344_330 p330_332 p332_360 p360_344 rfl)
    (consAll (x := (408,464,456)) (p := (fun e : Nat × Nat × Nat => circuit f 344 e.1 e.2.1 e.2.2 = g)) (makeTurn p344_408 p408_464 p464_456 p456_344 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 344 e.1 e.2.1 e.2.2 = g)))))⟩
  have g353 : GoodAt f g 353 :=
    ⟨(consAll (x := 354) (p := (fun v : Nat => ∃ n : Int, Has g f 353 v n)) (Exists.intro (0) p353_354)
    (consAll (x := 337) (p := (fun v : Nat => ∃ n : Int, Has g f 353 v n)) (Exists.intro (0) p353_337)
    (consAll (x := 417) (p := (fun v : Nat => ∃ n : Int, Has g f 353 v n)) (Exists.intro (0) p353_417)
    (consAll (x := 225) (p := (fun v : Nat => ∃ n : Int, Has g f 353 v n)) (Exists.intro (0) p353_225)
    (consAll (x := 360) (p := (fun v : Nat => ∃ n : Int, Has g f 353 v n)) (Exists.intro (0) p353_360)
    (consAll (x := 325) (p := (fun v : Nat => ∃ n : Int, Has g f 353 v n)) (Exists.intro (-1) p353_325)
    (consAll (x := 297) (p := (fun v : Nat => ∃ n : Int, Has g f 353 v n)) (Exists.intro (0) p353_297)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 353 v n)))))))))),
    (consAll (x := (354,368,360)) (p := (fun e : Nat × Nat × Nat => circuit f 353 e.1 e.2.1 e.2.2 = g)) (makeTurn p353_354 p354_368 p368_360 p360_353 rfl)
    (consAll (x := (337,323,325)) (p := (fun e : Nat × Nat × Nat => circuit f 353 e.1 e.2.1 e.2.2 = g)) (makeTurn p353_337 p337_323 p323_325 p325_353 rfl)
    (consAll (x := (297,305,417)) (p := (fun e : Nat × Nat × Nat => circuit f 353 e.1 e.2.1 e.2.2 = g)) (makeTurn p353_297 p297_305 p305_417 p417_353 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 353 e.1 e.2.1 e.2.2 = g))))))⟩
  have g354 : GoodAt f g 354 :=
    ⟨(consAll (x := 353) (p := (fun v : Nat => ∃ n : Int, Has g f 354 v n)) (Exists.intro (0) p354_353)
    (consAll (x := 356) (p := (fun v : Nat => ∃ n : Int, Has g f 354 v n)) (Exists.intro (0) p354_356)
    (consAll (x := 338) (p := (fun v : Nat => ∃ n : Int, Has g f 354 v n)) (Exists.intro (0) p354_338)
    (consAll (x := 418) (p := (fun v : Nat => ∃ n : Int, Has g f 354 v n)) (Exists.intro (0) p354_418)
    (consAll (x := 226) (p := (fun v : Nat => ∃ n : Int, Has g f 354 v n)) (Exists.intro (0) p354_226)
    (consAll (x := 368) (p := (fun v : Nat => ∃ n : Int, Has g f 354 v n)) (Exists.intro (0) p354_368)
    (consAll (x := 326) (p := (fun v : Nat => ∃ n : Int, Has g f 354 v n)) (Exists.intro (-1) p354_326)
    (consAll (x := 298) (p := (fun v : Nat => ∃ n : Int, Has g f 354 v n)) (Exists.intro (0) p354_298)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 354 v n))))))))))),
    (consAll (x := (368,360,353)) (p := (fun e : Nat × Nat × Nat => circuit f 354 e.1 e.2.1 e.2.2 = g)) (makeTurn p354_368 p368_360 p360_353 p353_354 rfl)
    (consAll (x := (298,306,418)) (p := (fun e : Nat × Nat × Nat => circuit f 354 e.1 e.2.1 e.2.2 = g)) (makeTurn p354_298 p298_306 p306_418 p418_354 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 354 e.1 e.2.1 e.2.2 = g)))))⟩
  have g356 : GoodAt f g 356 :=
    ⟨(consAll (x := 354) (p := (fun v : Nat => ∃ n : Int, Has g f 356 v n)) (Exists.intro (0) p356_354)
    (consAll (x := 340) (p := (fun v : Nat => ∃ n : Int, Has g f 356 v n)) (Exists.intro (0) p356_340)
    (consAll (x := 420) (p := (fun v : Nat => ∃ n : Int, Has g f 356 v n)) (Exists.intro (0) p356_420)
    (consAll (x := 228) (p := (fun v : Nat => ∃ n : Int, Has g f 356 v n)) (Exists.intro (0) p356_228)
    (consAll (x := 300) (p := (fun v : Nat => ∃ n : Int, Has g f 356 v n)) (Exists.intro (0) p356_300)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 356 v n)))))))),
    (consAll (x := (300,308,420)) (p := (fun e : Nat × Nat × Nat => circuit f 356 e.1 e.2.1 e.2.2 = g)) (makeTurn p356_300 p300_308 p308_420 p420_356 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 356 e.1 e.2.1 e.2.2 = g))))⟩
  have g360 : GoodAt f g 360 :=
    ⟨(consAll (x := 368) (p := (fun v : Nat => ∃ n : Int, Has g f 360 v n)) (Exists.intro (-1) p360_368)
    (consAll (x := 344) (p := (fun v : Nat => ∃ n : Int, Has g f 360 v n)) (Exists.intro (0) p360_344)
    (consAll (x := 424) (p := (fun v : Nat => ∃ n : Int, Has g f 360 v n)) (Exists.intro (-1) p360_424)
    (consAll (x := 232) (p := (fun v : Nat => ∃ n : Int, Has g f 360 v n)) (Exists.intro (0) p360_232)
    (consAll (x := 353) (p := (fun v : Nat => ∃ n : Int, Has g f 360 v n)) (Exists.intro (0) p360_353)
    (consAll (x := 332) (p := (fun v : Nat => ∃ n : Int, Has g f 360 v n)) (Exists.intro (-1) p360_332)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 360 v n))))))))),
    (consAll (x := (353,354,368)) (p := (fun e : Nat × Nat × Nat => circuit f 360 e.1 e.2.1 e.2.2 = g)) (makeTurn p360_353 p353_354 p354_368 p368_360 rfl)
    (consAll (x := (344,330,332)) (p := (fun e : Nat × Nat × Nat => circuit f 360 e.1 e.2.1 e.2.2 = g)) (makeTurn p360_344 p344_330 p330_332 p332_360 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 360 e.1 e.2.1 e.2.2 = g)))))⟩
  have g368 : GoodAt f g 368 :=
    ⟨(consAll (x := 360) (p := (fun v : Nat => ∃ n : Int, Has g f 368 v n)) (Exists.intro (1) p368_360)
    (consAll (x := 432) (p := (fun v : Nat => ∃ n : Int, Has g f 368 v n)) (Exists.intro (0) p368_432)
    (consAll (x := 240) (p := (fun v : Nat => ∃ n : Int, Has g f 368 v n)) (Exists.intro (0) p368_240)
    (consAll (x := 354) (p := (fun v : Nat => ∃ n : Int, Has g f 368 v n)) (Exists.intro (0) p368_354)
    (consAll (x := 340) (p := (fun v : Nat => ∃ n : Int, Has g f 368 v n)) (Exists.intro (0) p368_340)
    (consAll (x := 312) (p := (fun v : Nat => ∃ n : Int, Has g f 368 v n)) (Exists.intro (0) p368_312)
    (consAll (x := 480) (p := (fun v : Nat => ∃ n : Int, Has g f 368 v n)) (Exists.intro (0) p368_480)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 368 v n)))))))))),
    (consAll (x := (360,353,354)) (p := (fun e : Nat × Nat × Nat => circuit f 368 e.1 e.2.1 e.2.2 = g)) (makeTurn p368_360 p360_353 p353_354 p354_368 rfl)
    (consAll (x := (480,464,240)) (p := (fun e : Nat × Nat × Nat => circuit f 368 e.1 e.2.1 e.2.2 = g)) (makeTurn p368_480 p480_464 p464_240 p240_368 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 368 e.1 e.2.1 e.2.2 = g)))))⟩
  have g387 : GoodAt f g 387 :=
    ⟨(consAll (x := 389) (p := (fun v : Nat => ∃ n : Int, Has g f 387 v n)) (Exists.intro (1) p387_389)
    (consAll (x := 323) (p := (fun v : Nat => ∃ n : Int, Has g f 387 v n)) (Exists.intro (1) p387_323)
    (consAll (x := 394) (p := (fun v : Nat => ∃ n : Int, Has g f 387 v n)) (Exists.intro (1) p387_394)
    (consAll (x := 401) (p := (fun v : Nat => ∃ n : Int, Has g f 387 v n)) (Exists.intro (1) p387_401)
    (consAll (x := 275) (p := (fun v : Nat => ∃ n : Int, Has g f 387 v n)) (Exists.intro (0) p387_275)
    (consAll (x := 163) (p := (fun v : Nat => ∃ n : Int, Has g f 387 v n)) (Exists.intro (0) p387_163)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 387 v n))))))))),
    (consAll (x := (389,417,401)) (p := (fun e : Nat × Nat × Nat => circuit f 387 e.1 e.2.1 e.2.2 = g)) (makeTurn p387_389 p389_417 p417_401 p401_387 rfl)
    (consAll (x := (323,267,275)) (p := (fun e : Nat × Nat × Nat => circuit f 387 e.1 e.2.1 e.2.2 = g)) (makeTurn p387_323 p323_267 p267_275 p275_387 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 387 e.1 e.2.1 e.2.2 = g)))))⟩
  have g389 : GoodAt f g 389 :=
    ⟨(consAll (x := 390) (p := (fun v : Nat => ∃ n : Int, Has g f 389 v n)) (Exists.intro (0) p389_390)
    (consAll (x := 387) (p := (fun v : Nat => ∃ n : Int, Has g f 389 v n)) (Exists.intro (-1) p389_387)
    (consAll (x := 325) (p := (fun v : Nat => ∃ n : Int, Has g f 389 v n)) (Exists.intro (0) p389_325)
    (consAll (x := 396) (p := (fun v : Nat => ∃ n : Int, Has g f 389 v n)) (Exists.intro (0) p389_396)
    (consAll (x := 417) (p := (fun v : Nat => ∃ n : Int, Has g f 389 v n)) (Exists.intro (1) p389_417)
    (consAll (x := 277) (p := (fun v : Nat => ∃ n : Int, Has g f 389 v n)) (Exists.intro (0) p389_277)
    (consAll (x := 165) (p := (fun v : Nat => ∃ n : Int, Has g f 389 v n)) (Exists.intro (0) p389_165)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 389 v n)))))))))),
    (consAll (x := (390,404,396)) (p := (fun e : Nat × Nat × Nat => circuit f 389 e.1 e.2.1 e.2.2 = g)) (makeTurn p389_390 p390_404 p404_396 p396_389 rfl)
    (consAll (x := (417,401,387)) (p := (fun e : Nat × Nat × Nat => circuit f 389 e.1 e.2.1 e.2.2 = g)) (makeTurn p389_417 p417_401 p401_387 p387_389 rfl)
    (consAll (x := (325,269,277)) (p := (fun e : Nat × Nat × Nat => circuit f 389 e.1 e.2.1 e.2.2 = g)) (makeTurn p389_325 p325_269 p269_277 p277_389 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 389 e.1 e.2.1 e.2.2 = g))))))⟩
  have g390 : GoodAt f g 390 :=
    ⟨(consAll (x := 389) (p := (fun v : Nat => ∃ n : Int, Has g f 390 v n)) (Exists.intro (0) p390_389)
    (consAll (x := 326) (p := (fun v : Nat => ∃ n : Int, Has g f 390 v n)) (Exists.intro (0) p390_326)
    (consAll (x := 404) (p := (fun v : Nat => ∃ n : Int, Has g f 390 v n)) (Exists.intro (1) p390_404)
    (consAll (x := 418) (p := (fun v : Nat => ∃ n : Int, Has g f 390 v n)) (Exists.intro (1) p390_418)
    (consAll (x := 278) (p := (fun v : Nat => ∃ n : Int, Has g f 390 v n)) (Exists.intro (0) p390_278)
    (consAll (x := 166) (p := (fun v : Nat => ∃ n : Int, Has g f 390 v n)) (Exists.intro (0) p390_166)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 390 v n))))))))),
    (consAll (x := (404,396,389)) (p := (fun e : Nat × Nat × Nat => circuit f 390 e.1 e.2.1 e.2.2 = g)) (makeTurn p390_404 p404_396 p396_389 p389_390 rfl)
    (consAll (x := (326,270,278)) (p := (fun e : Nat × Nat × Nat => circuit f 390 e.1 e.2.1 e.2.2 = g)) (makeTurn p390_326 p326_270 p270_278 p278_390 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 390 e.1 e.2.1 e.2.2 = g)))))⟩
  have g393 : GoodAt f g 393 :=
    ⟨(consAll (x := 394) (p := (fun v : Nat => ∃ n : Int, Has g f 393 v n)) (Exists.intro (0) p393_394)
    (consAll (x := 401) (p := (fun v : Nat => ∃ n : Int, Has g f 393 v n)) (Exists.intro (0) p393_401)
    (consAll (x := 329) (p := (fun v : Nat => ∃ n : Int, Has g f 393 v n)) (Exists.intro (0) p393_329)
    (consAll (x := 449) (p := (fun v : Nat => ∃ n : Int, Has g f 393 v n)) (Exists.intro (0) p393_449)
    (consAll (x := 281) (p := (fun v : Nat => ∃ n : Int, Has g f 393 v n)) (Exists.intro (0) p393_281)
    (consAll (x := 169) (p := (fun v : Nat => ∃ n : Int, Has g f 393 v n)) (Exists.intro (0) p393_169)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 393 v n))))))))),
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 393 e.1 e.2.1 e.2.2 = g)))⟩
  have g394 : GoodAt f g 394 :=
    ⟨(consAll (x := 393) (p := (fun v : Nat => ∃ n : Int, Has g f 394 v n)) (Exists.intro (0) p394_393)
    (consAll (x := 396) (p := (fun v : Nat => ∃ n : Int, Has g f 394 v n)) (Exists.intro (0) p394_396)
    (consAll (x := 402) (p := (fun v : Nat => ∃ n : Int, Has g f 394 v n)) (Exists.intro (0) p394_402)
    (consAll (x := 330) (p := (fun v : Nat => ∃ n : Int, Has g f 394 v n)) (Exists.intro (0) p394_330)
    (consAll (x := 387) (p := (fun v : Nat => ∃ n : Int, Has g f 394 v n)) (Exists.intro (-1) p394_387)
    (consAll (x := 408) (p := (fun v : Nat => ∃ n : Int, Has g f 394 v n)) (Exists.intro (0) p394_408)
    (consAll (x := 450) (p := (fun v : Nat => ∃ n : Int, Has g f 394 v n)) (Exists.intro (0) p394_450)
    (consAll (x := 282) (p := (fun v : Nat => ∃ n : Int, Has g f 394 v n)) (Exists.intro (0) p394_282)
    (consAll (x := 170) (p := (fun v : Nat => ∃ n : Int, Has g f 394 v n)) (Exists.intro (0) p394_170)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 394 v n)))))))))))),
    (consAll (x := (396,424,408)) (p := (fun e : Nat × Nat × Nat => circuit f 394 e.1 e.2.1 e.2.2 = g)) (makeTurn p394_396 p396_424 p424_408 p408_394 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 394 e.1 e.2.1 e.2.2 = g))))⟩
  have g396 : GoodAt f g 396 :=
    ⟨(consAll (x := 394) (p := (fun v : Nat => ∃ n : Int, Has g f 396 v n)) (Exists.intro (0) p396_394)
    (consAll (x := 404) (p := (fun v : Nat => ∃ n : Int, Has g f 396 v n)) (Exists.intro (0) p396_404)
    (consAll (x := 332) (p := (fun v : Nat => ∃ n : Int, Has g f 396 v n)) (Exists.intro (0) p396_332)
    (consAll (x := 389) (p := (fun v : Nat => ∃ n : Int, Has g f 396 v n)) (Exists.intro (0) p396_389)
    (consAll (x := 424) (p := (fun v : Nat => ∃ n : Int, Has g f 396 v n)) (Exists.intro (0) p396_424)
    (consAll (x := 452) (p := (fun v : Nat => ∃ n : Int, Has g f 396 v n)) (Exists.intro (0) p396_452)
    (consAll (x := 284) (p := (fun v : Nat => ∃ n : Int, Has g f 396 v n)) (Exists.intro (0) p396_284)
    (consAll (x := 172) (p := (fun v : Nat => ∃ n : Int, Has g f 396 v n)) (Exists.intro (0) p396_172)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 396 v n))))))))))),
    (consAll (x := (389,390,404)) (p := (fun e : Nat × Nat × Nat => circuit f 396 e.1 e.2.1 e.2.2 = g)) (makeTurn p396_389 p389_390 p390_404 p404_396 rfl)
    (consAll (x := (424,408,394)) (p := (fun e : Nat × Nat × Nat => circuit f 396 e.1 e.2.1 e.2.2 = g)) (makeTurn p396_424 p424_408 p408_394 p394_396 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 396 e.1 e.2.1 e.2.2 = g)))))⟩
  have g401 : GoodAt f g 401 :=
    ⟨(consAll (x := 402) (p := (fun v : Nat => ∃ n : Int, Has g f 401 v n)) (Exists.intro (0) p401_402)
    (consAll (x := 393) (p := (fun v : Nat => ∃ n : Int, Has g f 401 v n)) (Exists.intro (0) p401_393)
    (consAll (x := 417) (p := (fun v : Nat => ∃ n : Int, Has g f 401 v n)) (Exists.intro (0) p401_417)
    (consAll (x := 337) (p := (fun v : Nat => ∃ n : Int, Has g f 401 v n)) (Exists.intro (0) p401_337)
    (consAll (x := 408) (p := (fun v : Nat => ∃ n : Int, Has g f 401 v n)) (Exists.intro (0) p401_408)
    (consAll (x := 387) (p := (fun v : Nat => ∃ n : Int, Has g f 401 v n)) (Exists.intro (-1) p401_387)
    (consAll (x := 177) (p := (fun v : Nat => ∃ n : Int, Has g f 401 v n)) (Exists.intro (0) p401_177)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 401 v n)))))))))),
    (consAll (x := (387,389,417)) (p := (fun e : Nat × Nat × Nat => circuit f 401 e.1 e.2.1 e.2.2 = g)) (makeTurn p401_387 p387_389 p389_417 p417_401 rfl)
    (consAll (x := (177,305,417)) (p := (fun e : Nat × Nat × Nat => circuit f 401 e.1 e.2.1 e.2.2 = g)) (makeTurn p401_177 p177_305 p305_417 p417_401 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 401 e.1 e.2.1 e.2.2 = g)))))⟩
  have g402 : GoodAt f g 402 :=
    ⟨(consAll (x := 401) (p := (fun v : Nat => ∃ n : Int, Has g f 402 v n)) (Exists.intro (0) p402_401)
    (consAll (x := 404) (p := (fun v : Nat => ∃ n : Int, Has g f 402 v n)) (Exists.intro (0) p402_404)
    (consAll (x := 394) (p := (fun v : Nat => ∃ n : Int, Has g f 402 v n)) (Exists.intro (0) p402_394)
    (consAll (x := 418) (p := (fun v : Nat => ∃ n : Int, Has g f 402 v n)) (Exists.intro (0) p402_418)
    (consAll (x := 338) (p := (fun v : Nat => ∃ n : Int, Has g f 402 v n)) (Exists.intro (0) p402_338)
    (consAll (x := 178) (p := (fun v : Nat => ∃ n : Int, Has g f 402 v n)) (Exists.intro (0) p402_178)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 402 v n))))))))),
    (consAll (x := (178,306,418)) (p := (fun e : Nat × Nat × Nat => circuit f 402 e.1 e.2.1 e.2.2 = g)) (makeTurn p402_178 p178_306 p306_418 p418_402 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 402 e.1 e.2.1 e.2.2 = g))))⟩
  have g404 : GoodAt f g 404 :=
    ⟨(consAll (x := 402) (p := (fun v : Nat => ∃ n : Int, Has g f 404 v n)) (Exists.intro (0) p404_402)
    (consAll (x := 396) (p := (fun v : Nat => ∃ n : Int, Has g f 404 v n)) (Exists.intro (0) p404_396)
    (consAll (x := 420) (p := (fun v : Nat => ∃ n : Int, Has g f 404 v n)) (Exists.intro (0) p404_420)
    (consAll (x := 340) (p := (fun v : Nat => ∃ n : Int, Has g f 404 v n)) (Exists.intro (0) p404_340)
    (consAll (x := 390) (p := (fun v : Nat => ∃ n : Int, Has g f 404 v n)) (Exists.intro (-1) p404_390)
    (consAll (x := 432) (p := (fun v : Nat => ∃ n : Int, Has g f 404 v n)) (Exists.intro (0) p404_432)
    (consAll (x := 180) (p := (fun v : Nat => ∃ n : Int, Has g f 404 v n)) (Exists.intro (0) p404_180)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 404 v n)))))))))),
    (consAll (x := (396,389,390)) (p := (fun e : Nat × Nat × Nat => circuit f 404 e.1 e.2.1 e.2.2 = g)) (makeTurn p404_396 p396_389 p389_390 p390_404 rfl)
    (consAll (x := (180,308,420)) (p := (fun e : Nat × Nat × Nat => circuit f 404 e.1 e.2.1 e.2.2 = g)) (makeTurn p404_180 p180_308 p308_420 p420_404 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 404 e.1 e.2.1 e.2.2 = g)))))⟩
  have g408 : GoodAt f g 408 :=
    ⟨(consAll (x := 424) (p := (fun v : Nat => ∃ n : Int, Has g f 408 v n)) (Exists.intro (-1) p408_424)
    (consAll (x := 344) (p := (fun v : Nat => ∃ n : Int, Has g f 408 v n)) (Exists.intro (0) p408_344)
    (consAll (x := 401) (p := (fun v : Nat => ∃ n : Int, Has g f 408 v n)) (Exists.intro (0) p408_401)
    (consAll (x := 394) (p := (fun v : Nat => ∃ n : Int, Has g f 408 v n)) (Exists.intro (0) p408_394)
    (consAll (x := 464) (p := (fun v : Nat => ∃ n : Int, Has g f 408 v n)) (Exists.intro (0) p408_464)
    (consAll (x := 184) (p := (fun v : Nat => ∃ n : Int, Has g f 408 v n)) (Exists.intro (0) p408_184)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 408 v n))))))))),
    (consAll (x := (394,396,424)) (p := (fun e : Nat × Nat × Nat => circuit f 408 e.1 e.2.1 e.2.2 = g)) (makeTurn p408_394 p394_396 p396_424 p424_408 rfl)
    (consAll (x := (464,456,344)) (p := (fun e : Nat × Nat × Nat => circuit f 408 e.1 e.2.1 e.2.2 = g)) (makeTurn p408_464 p464_456 p456_344 p344_408 rfl)
    (consAll (x := (184,312,424)) (p := (fun e : Nat × Nat × Nat => circuit f 408 e.1 e.2.1 e.2.2 = g)) (makeTurn p408_184 p184_312 p312_424 p424_408 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 408 e.1 e.2.1 e.2.2 = g))))))⟩
  have g417 : GoodAt f g 417 :=
    ⟨(consAll (x := 418) (p := (fun v : Nat => ∃ n : Int, Has g f 417 v n)) (Exists.intro (0) p417_418)
    (consAll (x := 401) (p := (fun v : Nat => ∃ n : Int, Has g f 417 v n)) (Exists.intro (0) p417_401)
    (consAll (x := 353) (p := (fun v : Nat => ∃ n : Int, Has g f 417 v n)) (Exists.intro (0) p417_353)
    (consAll (x := 424) (p := (fun v : Nat => ∃ n : Int, Has g f 417 v n)) (Exists.intro (-1) p417_424)
    (consAll (x := 389) (p := (fun v : Nat => ∃ n : Int, Has g f 417 v n)) (Exists.intro (-1) p417_389)
    (consAll (x := 305) (p := (fun v : Nat => ∃ n : Int, Has g f 417 v n)) (Exists.intro (-1) p417_305)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 417 v n))))))))),
    (consAll (x := (418,432,424)) (p := (fun e : Nat × Nat × Nat => circuit f 417 e.1 e.2.1 e.2.2 = g)) (makeTurn p417_418 p418_432 p432_424 p424_417 rfl)
    (consAll (x := (401,387,389)) (p := (fun e : Nat × Nat × Nat => circuit f 417 e.1 e.2.1 e.2.2 = g)) (makeTurn p417_401 p401_387 p387_389 p389_417 rfl)
    (consAll (x := (353,297,305)) (p := (fun e : Nat × Nat × Nat => circuit f 417 e.1 e.2.1 e.2.2 = g)) (makeTurn p417_353 p353_297 p297_305 p305_417 rfl)
    (consAll (x := (401,177,305)) (p := (fun e : Nat × Nat × Nat => circuit f 417 e.1 e.2.1 e.2.2 = g)) (makeTurn p417_401 p401_177 p177_305 p305_417 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 417 e.1 e.2.1 e.2.2 = g)))))))⟩
  have g418 : GoodAt f g 418 :=
    ⟨(consAll (x := 417) (p := (fun v : Nat => ∃ n : Int, Has g f 418 v n)) (Exists.intro (0) p418_417)
    (consAll (x := 420) (p := (fun v : Nat => ∃ n : Int, Has g f 418 v n)) (Exists.intro (0) p418_420)
    (consAll (x := 402) (p := (fun v : Nat => ∃ n : Int, Has g f 418 v n)) (Exists.intro (0) p418_402)
    (consAll (x := 354) (p := (fun v : Nat => ∃ n : Int, Has g f 418 v n)) (Exists.intro (0) p418_354)
    (consAll (x := 432) (p := (fun v : Nat => ∃ n : Int, Has g f 418 v n)) (Exists.intro (0) p418_432)
    (consAll (x := 390) (p := (fun v : Nat => ∃ n : Int, Has g f 418 v n)) (Exists.intro (-1) p418_390)
    (consAll (x := 306) (p := (fun v : Nat => ∃ n : Int, Has g f 418 v n)) (Exists.intro (-1) p418_306)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 418 v n)))))))))),
    (consAll (x := (432,424,417)) (p := (fun e : Nat × Nat × Nat => circuit f 418 e.1 e.2.1 e.2.2 = g)) (makeTurn p418_432 p432_424 p424_417 p417_418 rfl)
    (consAll (x := (354,298,306)) (p := (fun e : Nat × Nat × Nat => circuit f 418 e.1 e.2.1 e.2.2 = g)) (makeTurn p418_354 p354_298 p298_306 p306_418 rfl)
    (consAll (x := (402,178,306)) (p := (fun e : Nat × Nat × Nat => circuit f 418 e.1 e.2.1 e.2.2 = g)) (makeTurn p418_402 p402_178 p178_306 p306_418 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 418 e.1 e.2.1 e.2.2 = g))))))⟩
  have g420 : GoodAt f g 420 :=
    ⟨(consAll (x := 418) (p := (fun v : Nat => ∃ n : Int, Has g f 420 v n)) (Exists.intro (0) p420_418)
    (consAll (x := 404) (p := (fun v : Nat => ∃ n : Int, Has g f 420 v n)) (Exists.intro (0) p420_404)
    (consAll (x := 356) (p := (fun v : Nat => ∃ n : Int, Has g f 420 v n)) (Exists.intro (0) p420_356)
    (consAll (x := 308) (p := (fun v : Nat => ∃ n : Int, Has g f 420 v n)) (Exists.intro (-1) p420_308)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 420 v n))))))),
    (consAll (x := (356,300,308)) (p := (fun e : Nat × Nat × Nat => circuit f 420 e.1 e.2.1 e.2.2 = g)) (makeTurn p420_356 p356_300 p300_308 p308_420 rfl)
    (consAll (x := (404,180,308)) (p := (fun e : Nat × Nat × Nat => circuit f 420 e.1 e.2.1 e.2.2 = g)) (makeTurn p420_404 p404_180 p180_308 p308_420 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 420 e.1 e.2.1 e.2.2 = g)))))⟩
  have g424 : GoodAt f g 424 :=
    ⟨(consAll (x := 432) (p := (fun v : Nat => ∃ n : Int, Has g f 424 v n)) (Exists.intro (0) p424_432)
    (consAll (x := 408) (p := (fun v : Nat => ∃ n : Int, Has g f 424 v n)) (Exists.intro (1) p424_408)
    (consAll (x := 360) (p := (fun v : Nat => ∃ n : Int, Has g f 424 v n)) (Exists.intro (1) p424_360)
    (consAll (x := 417) (p := (fun v : Nat => ∃ n : Int, Has g f 424 v n)) (Exists.intro (1) p424_417)
    (consAll (x := 396) (p := (fun v : Nat => ∃ n : Int, Has g f 424 v n)) (Exists.intro (0) p424_396)
    (consAll (x := 480) (p := (fun v : Nat => ∃ n : Int, Has g f 424 v n)) (Exists.intro (0) p424_480)
    (consAll (x := 312) (p := (fun v : Nat => ∃ n : Int, Has g f 424 v n)) (Exists.intro (0) p424_312)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 424 v n)))))))))),
    (consAll (x := (417,418,432)) (p := (fun e : Nat × Nat × Nat => circuit f 424 e.1 e.2.1 e.2.2 = g)) (makeTurn p424_417 p417_418 p418_432 p432_424 rfl)
    (consAll (x := (408,394,396)) (p := (fun e : Nat × Nat × Nat => circuit f 424 e.1 e.2.1 e.2.2 = g)) (makeTurn p424_408 p408_394 p394_396 p396_424 rfl)
    (consAll (x := (408,184,312)) (p := (fun e : Nat × Nat × Nat => circuit f 424 e.1 e.2.1 e.2.2 = g)) (makeTurn p424_408 p408_184 p184_312 p312_424 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 424 e.1 e.2.1 e.2.2 = g))))))⟩
  have g432 : GoodAt f g 432 :=
    ⟨(consAll (x := 424) (p := (fun v : Nat => ∃ n : Int, Has g f 432 v n)) (Exists.intro (0) p432_424)
    (consAll (x := 368) (p := (fun v : Nat => ∃ n : Int, Has g f 432 v n)) (Exists.intro (0) p432_368)
    (consAll (x := 418) (p := (fun v : Nat => ∃ n : Int, Has g f 432 v n)) (Exists.intro (0) p432_418)
    (consAll (x := 404) (p := (fun v : Nat => ∃ n : Int, Has g f 432 v n)) (Exists.intro (0) p432_404)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 432 v n))))))),
    (consAll (x := (424,417,418)) (p := (fun e : Nat × Nat × Nat => circuit f 432 e.1 e.2.1 e.2.2 = g)) (makeTurn p432_424 p424_417 p417_418 p418_432 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 432 e.1 e.2.1 e.2.2 = g))))⟩
  have g449 : GoodAt f g 449 :=
    ⟨(consAll (x := 450) (p := (fun v : Nat => ∃ n : Int, Has g f 449 v n)) (Exists.intro (0) p449_450)
    (consAll (x := 456) (p := (fun v : Nat => ∃ n : Int, Has g f 449 v n)) (Exists.intro (0) p449_456)
    (consAll (x := 393) (p := (fun v : Nat => ∃ n : Int, Has g f 449 v n)) (Exists.intro (0) p449_393)
    (consAll (x := 337) (p := (fun v : Nat => ∃ n : Int, Has g f 449 v n)) (Exists.intro (0) p449_337)
    (consAll (x := 225) (p := (fun v : Nat => ∃ n : Int, Has g f 449 v n)) (Exists.intro (0) p449_225)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 449 v n)))))))),
    (consAll (x := (450,464,456)) (p := (fun e : Nat × Nat × Nat => circuit f 449 e.1 e.2.1 e.2.2 = g)) (makeTurn p449_450 p450_464 p464_456 p456_449 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 449 e.1 e.2.1 e.2.2 = g))))⟩
  have g450 : GoodAt f g 450 :=
    ⟨(consAll (x := 449) (p := (fun v : Nat => ∃ n : Int, Has g f 450 v n)) (Exists.intro (0) p450_449)
    (consAll (x := 452) (p := (fun v : Nat => ∃ n : Int, Has g f 450 v n)) (Exists.intro (0) p450_452)
    (consAll (x := 464) (p := (fun v : Nat => ∃ n : Int, Has g f 450 v n)) (Exists.intro (0) p450_464)
    (consAll (x := 394) (p := (fun v : Nat => ∃ n : Int, Has g f 450 v n)) (Exists.intro (0) p450_394)
    (consAll (x := 338) (p := (fun v : Nat => ∃ n : Int, Has g f 450 v n)) (Exists.intro (0) p450_338)
    (consAll (x := 226) (p := (fun v : Nat => ∃ n : Int, Has g f 450 v n)) (Exists.intro (0) p450_226)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 450 v n))))))))),
    (consAll (x := (464,456,449)) (p := (fun e : Nat × Nat × Nat => circuit f 450 e.1 e.2.1 e.2.2 = g)) (makeTurn p450_464 p464_456 p456_449 p449_450 rfl)
    (consAll (x := (452,480,464)) (p := (fun e : Nat × Nat × Nat => circuit f 450 e.1 e.2.1 e.2.2 = g)) (makeTurn p450_452 p452_480 p480_464 p464_450 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 450 e.1 e.2.1 e.2.2 = g)))))⟩
  have g452 : GoodAt f g 452 :=
    ⟨(consAll (x := 450) (p := (fun v : Nat => ∃ n : Int, Has g f 452 v n)) (Exists.intro (0) p452_450)
    (consAll (x := 480) (p := (fun v : Nat => ∃ n : Int, Has g f 452 v n)) (Exists.intro (0) p452_480)
    (consAll (x := 396) (p := (fun v : Nat => ∃ n : Int, Has g f 452 v n)) (Exists.intro (0) p452_396)
    (consAll (x := 340) (p := (fun v : Nat => ∃ n : Int, Has g f 452 v n)) (Exists.intro (0) p452_340)
    (consAll (x := 228) (p := (fun v : Nat => ∃ n : Int, Has g f 452 v n)) (Exists.intro (0) p452_228)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 452 v n)))))))),
    (consAll (x := (480,464,450)) (p := (fun e : Nat × Nat × Nat => circuit f 452 e.1 e.2.1 e.2.2 = g)) (makeTurn p452_480 p480_464 p464_450 p450_452 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 452 e.1 e.2.1 e.2.2 = g))))⟩
  have g456 : GoodAt f g 456 :=
    ⟨(consAll (x := 464) (p := (fun v : Nat => ∃ n : Int, Has g f 456 v n)) (Exists.intro (-1) p456_464)
    (consAll (x := 449) (p := (fun v : Nat => ∃ n : Int, Has g f 456 v n)) (Exists.intro (0) p456_449)
    (consAll (x := 344) (p := (fun v : Nat => ∃ n : Int, Has g f 456 v n)) (Exists.intro (0) p456_344)
    (consAll (x := 232) (p := (fun v : Nat => ∃ n : Int, Has g f 456 v n)) (Exists.intro (0) p456_232)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 456 v n))))))),
    (consAll (x := (449,450,464)) (p := (fun e : Nat × Nat × Nat => circuit f 456 e.1 e.2.1 e.2.2 = g)) (makeTurn p456_449 p449_450 p450_464 p464_456 rfl)
    (consAll (x := (344,408,464)) (p := (fun e : Nat × Nat × Nat => circuit f 456 e.1 e.2.1 e.2.2 = g)) (makeTurn p456_344 p344_408 p408_464 p464_456 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 456 e.1 e.2.1 e.2.2 = g)))))⟩
  have g464 : GoodAt f g 464 :=
    ⟨(consAll (x := 456) (p := (fun v : Nat => ∃ n : Int, Has g f 464 v n)) (Exists.intro (1) p464_456)
    (consAll (x := 480) (p := (fun v : Nat => ∃ n : Int, Has g f 464 v n)) (Exists.intro (-1) p464_480)
    (consAll (x := 450) (p := (fun v : Nat => ∃ n : Int, Has g f 464 v n)) (Exists.intro (0) p464_450)
    (consAll (x := 408) (p := (fun v : Nat => ∃ n : Int, Has g f 464 v n)) (Exists.intro (0) p464_408)
    (consAll (x := 240) (p := (fun v : Nat => ∃ n : Int, Has g f 464 v n)) (Exists.intro (0) p464_240)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 464 v n)))))))),
    (consAll (x := (456,449,450)) (p := (fun e : Nat × Nat × Nat => circuit f 464 e.1 e.2.1 e.2.2 = g)) (makeTurn p464_456 p456_449 p449_450 p450_464 rfl)
    (consAll (x := (450,452,480)) (p := (fun e : Nat × Nat × Nat => circuit f 464 e.1 e.2.1 e.2.2 = g)) (makeTurn p464_450 p450_452 p452_480 p480_464 rfl)
    (consAll (x := (456,344,408)) (p := (fun e : Nat × Nat × Nat => circuit f 464 e.1 e.2.1 e.2.2 = g)) (makeTurn p464_456 p456_344 p344_408 p408_464 rfl)
    (consAll (x := (240,368,480)) (p := (fun e : Nat × Nat × Nat => circuit f 464 e.1 e.2.1 e.2.2 = g)) (makeTurn p464_240 p240_368 p368_480 p480_464 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 464 e.1 e.2.1 e.2.2 = g)))))))⟩
  have g480 : GoodAt f g 480 :=
    ⟨(consAll (x := 464) (p := (fun v : Nat => ∃ n : Int, Has g f 480 v n)) (Exists.intro (1) p480_464)
    (consAll (x := 452) (p := (fun v : Nat => ∃ n : Int, Has g f 480 v n)) (Exists.intro (0) p480_452)
    (consAll (x := 424) (p := (fun v : Nat => ∃ n : Int, Has g f 480 v n)) (Exists.intro (0) p480_424)
    (consAll (x := 368) (p := (fun v : Nat => ∃ n : Int, Has g f 480 v n)) (Exists.intro (0) p480_368)
    (nilAll (p := (fun v : Nat => ∃ n : Int, Has g f 480 v n))))))),
    (consAll (x := (464,450,452)) (p := (fun e : Nat × Nat × Nat => circuit f 480 e.1 e.2.1 e.2.2 = g)) (makeTurn p480_464 p464_450 p450_452 p452_480 rfl)
    (consAll (x := (464,240,368)) (p := (fun e : Nat × Nat × Nat => circuit f 480 e.1 e.2.1 e.2.2 = g)) (makeTurn p480_464 p464_240 p240_368 p368_480 rfl)
    (nilAll (p := (fun e : Nat × Nat × Nat => circuit f 480 e.1 e.2.1 e.2.2 = g)))))⟩
  exact ⟨g, (consAll (x := 15) (p := (GoodAt f g)) g15
    (consAll (x := 23) (p := (GoodAt f g)) g23
    (consAll (x := 27) (p := (GoodAt f g)) g27
    (consAll (x := 29) (p := (GoodAt f g)) g29
    (consAll (x := 30) (p := (GoodAt f g)) g30
    (consAll (x := 39) (p := (GoodAt f g)) g39
    (consAll (x := 43) (p := (GoodAt f g)) g43
    (consAll (x := 45) (p := (GoodAt f g)) g45
    (consAll (x := 46) (p := (GoodAt f g)) g46
    (consAll (x := 51) (p := (GoodAt f g)) g51
    (consAll (x := 53) (p := (GoodAt f g)) g53
    (consAll (x := 54) (p := (GoodAt f g)) g54
    (consAll (x := 57) (p := (GoodAt f g)) g57
    (consAll (x := 58) (p := (GoodAt f g)) g58
    (consAll (x := 60) (p := (GoodAt f g)) g60
    (consAll (x := 71) (p := (GoodAt f g)) g71
    (consAll (x := 75) (p := (GoodAt f g)) g75
    (consAll (x := 77) (p := (GoodAt f g)) g77
    (consAll (x := 78) (p := (GoodAt f g)) g78
    (consAll (x := 83) (p := (GoodAt f g)) g83
    (consAll (x := 85) (p := (GoodAt f g)) g85
    (consAll (x := 86) (p := (GoodAt f g)) g86
    (consAll (x := 89) (p := (GoodAt f g)) g89
    (consAll (x := 90) (p := (GoodAt f g)) g90
    (consAll (x := 92) (p := (GoodAt f g)) g92
    (consAll (x := 99) (p := (GoodAt f g)) g99
    (consAll (x := 101) (p := (GoodAt f g)) g101
    (consAll (x := 102) (p := (GoodAt f g)) g102
    (consAll (x := 105) (p := (GoodAt f g)) g105
    (consAll (x := 106) (p := (GoodAt f g)) g106
    (consAll (x := 108) (p := (GoodAt f g)) g108
    (consAll (x := 113) (p := (GoodAt f g)) g113
    (consAll (x := 114) (p := (GoodAt f g)) g114
    (consAll (x := 116) (p := (GoodAt f g)) g116
    (consAll (x := 120) (p := (GoodAt f g)) g120
    (consAll (x := 135) (p := (GoodAt f g)) g135
    (consAll (x := 139) (p := (GoodAt f g)) g139
    (consAll (x := 141) (p := (GoodAt f g)) g141
    (consAll (x := 142) (p := (GoodAt f g)) g142
    (consAll (x := 147) (p := (GoodAt f g)) g147
    (consAll (x := 149) (p := (GoodAt f g)) g149
    (consAll (x := 150) (p := (GoodAt f g)) g150
    (consAll (x := 153) (p := (GoodAt f g)) g153
    (consAll (x := 154) (p := (GoodAt f g)) g154
    (consAll (x := 156) (p := (GoodAt f g)) g156
    (consAll (x := 163) (p := (GoodAt f g)) g163
    (consAll (x := 165) (p := (GoodAt f g)) g165
    (consAll (x := 166) (p := (GoodAt f g)) g166
    (consAll (x := 169) (p := (GoodAt f g)) g169
    (consAll (x := 170) (p := (GoodAt f g)) g170
    (consAll (x := 172) (p := (GoodAt f g)) g172
    (consAll (x := 177) (p := (GoodAt f g)) g177
    (consAll (x := 178) (p := (GoodAt f g)) g178
    (consAll (x := 180) (p := (GoodAt f g)) g180
    (consAll (x := 184) (p := (GoodAt f g)) g184
    (consAll (x := 195) (p := (GoodAt f g)) g195
    (consAll (x := 197) (p := (GoodAt f g)) g197
    (consAll (x := 198) (p := (GoodAt f g)) g198
    (consAll (x := 201) (p := (GoodAt f g)) g201
    (consAll (x := 202) (p := (GoodAt f g)) g202
    (consAll (x := 204) (p := (GoodAt f g)) g204
    (consAll (x := 209) (p := (GoodAt f g)) g209
    (consAll (x := 210) (p := (GoodAt f g)) g210
    (consAll (x := 212) (p := (GoodAt f g)) g212
    (consAll (x := 216) (p := (GoodAt f g)) g216
    (consAll (x := 225) (p := (GoodAt f g)) g225
    (consAll (x := 226) (p := (GoodAt f g)) g226
    (consAll (x := 228) (p := (GoodAt f g)) g228
    (consAll (x := 232) (p := (GoodAt f g)) g232
    (consAll (x := 240) (p := (GoodAt f g)) g240
    (consAll (x := 263) (p := (GoodAt f g)) g263
    (consAll (x := 267) (p := (GoodAt f g)) g267
    (consAll (x := 269) (p := (GoodAt f g)) g269
    (consAll (x := 270) (p := (GoodAt f g)) g270
    (consAll (x := 275) (p := (GoodAt f g)) g275
    (consAll (x := 277) (p := (GoodAt f g)) g277
    (consAll (x := 278) (p := (GoodAt f g)) g278
    (consAll (x := 281) (p := (GoodAt f g)) g281
    (consAll (x := 282) (p := (GoodAt f g)) g282
    (consAll (x := 284) (p := (GoodAt f g)) g284
    (consAll (x := 291) (p := (GoodAt f g)) g291
    (consAll (x := 293) (p := (GoodAt f g)) g293
    (consAll (x := 294) (p := (GoodAt f g)) g294
    (consAll (x := 297) (p := (GoodAt f g)) g297
    (consAll (x := 298) (p := (GoodAt f g)) g298
    (consAll (x := 300) (p := (GoodAt f g)) g300
    (consAll (x := 305) (p := (GoodAt f g)) g305
    (consAll (x := 306) (p := (GoodAt f g)) g306
    (consAll (x := 308) (p := (GoodAt f g)) g308
    (consAll (x := 312) (p := (GoodAt f g)) g312
    (consAll (x := 323) (p := (GoodAt f g)) g323
    (consAll (x := 325) (p := (GoodAt f g)) g325
    (consAll (x := 326) (p := (GoodAt f g)) g326
    (consAll (x := 329) (p := (GoodAt f g)) g329
    (consAll (x := 330) (p := (GoodAt f g)) g330
    (consAll (x := 332) (p := (GoodAt f g)) g332
    (consAll (x := 337) (p := (GoodAt f g)) g337
    (consAll (x := 338) (p := (GoodAt f g)) g338
    (consAll (x := 340) (p := (GoodAt f g)) g340
    (consAll (x := 344) (p := (GoodAt f g)) g344
    (consAll (x := 353) (p := (GoodAt f g)) g353
    (consAll (x := 354) (p := (GoodAt f g)) g354
    (consAll (x := 356) (p := (GoodAt f g)) g356
    (consAll (x := 360) (p := (GoodAt f g)) g360
    (consAll (x := 368) (p := (GoodAt f g)) g368
    (consAll (x := 387) (p := (GoodAt f g)) g387
    (consAll (x := 389) (p := (GoodAt f g)) g389
    (consAll (x := 390) (p := (GoodAt f g)) g390
    (consAll (x := 393) (p := (GoodAt f g)) g393
    (consAll (x := 394) (p := (GoodAt f g)) g394
    (consAll (x := 396) (p := (GoodAt f g)) g396
    (consAll (x := 401) (p := (GoodAt f g)) g401
    (consAll (x := 402) (p := (GoodAt f g)) g402
    (consAll (x := 404) (p := (GoodAt f g)) g404
    (consAll (x := 408) (p := (GoodAt f g)) g408
    (consAll (x := 417) (p := (GoodAt f g)) g417
    (consAll (x := 418) (p := (GoodAt f g)) g418
    (consAll (x := 420) (p := (GoodAt f g)) g420
    (consAll (x := 424) (p := (GoodAt f g)) g424
    (consAll (x := 432) (p := (GoodAt f g)) g432
    (consAll (x := 449) (p := (GoodAt f g)) g449
    (consAll (x := 450) (p := (GoodAt f g)) g450
    (consAll (x := 452) (p := (GoodAt f g)) g452
    (consAll (x := 456) (p := (GoodAt f g)) g456
    (consAll (x := 464) (p := (GoodAt f g)) g464
    (consAll (x := 480) (p := (GoodAt f g)) g480
    (nilAll (p := (GoodAt f g)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
#print axioms patch4
end Window
