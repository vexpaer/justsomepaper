module

public import C1ReciprocalSigns

@[expose] public section

namespace KiteDynamics.C1ReciprocalCert

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart03Chunk00 : Cover (17391/64000) (27931/102400) :=
  (Cover.join (b := (278783/1024000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨15111586029/10000000000,755888233/500000000⟩ (by decide +kernel))
    (Cover.join (b := (558093/2048000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨3777124107/2500000000,944474127/625000000⟩ (by decide +kernel))
    (Cover.leaf ⟨15105406639/10000000000,15108496431/10000000000⟩ (by decide +kernel))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart03Chunk01 : Cover (27931/102400) (70091/256000) :=
  (Cover.join (b := (279837/1024000)) (by norm_num) (by norm_num)
    (Cover.join (b := (559147/2048000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨7551158333/5000000000,7552703321/5000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨15099226513/10000000000,15102316669/10000000000⟩ (by decide +kernel)))
    (Cover.join (b := (560201/2048000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨15096136183/10000000000,3774806629/2500000000⟩ (by decide +kernel))
    (Cover.leaf ⟨188663071/125000000,7548068093/5000000000⟩ (by decide +kernel))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart03Chunk02 : Cover (70091/256000) (280891/1024000) :=
  (Cover.join (b := (112251/409600)) (by norm_num) (by norm_num)
    (Cover.join (b := (1121983/4096000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨3772875091/2500000000,15093045683/10000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨15089955007/10000000000,15091500367/10000000000⟩ (by decide +kernel)))
    (Cover.join (b := (1123037/4096000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨1886051201/1250000000,1508995501/1000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨15086864167/10000000000,15088409611/10000000000⟩ (by decide +kernel))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart03Chunk03 : Cover (280891/1024000) (140709/512000) :=
  (Cover.join (b := (562309/2048000)) (by norm_num) (by norm_num)
    (Cover.join (b := (1124091/4096000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨7542659343/5000000000,1508686417/1000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨3016754633/2000000000,15085318689/10000000000⟩ (by decide +kernel)))
    (Cover.leaf ⟨15080682003/10000000000,942735823/625000000⟩ (by decide +kernel)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart03Chunk04 : Cover (140709/512000) (35309/128000) :=
  (Cover.join (b := (56389/204800)) (by norm_num) (by norm_num)
    (Cover.join (b := (563363/2048000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨3015518137/2000000000,7540341003/5000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨7537249607/5000000000,471174709/312500000⟩ (by decide +kernel)))
    (Cover.join (b := (564417/2048000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨7535703797/5000000000,15074499217/10000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨3767078957/2500000000,15071407597/10000000000⟩ (by decide +kernel))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem reciprocalPart03 : Cover (17391/64000) (35309/128000) :=
  (Cover.join (b := (70091/256000)) (by norm_num) (by norm_num)
    (Cover.join (b := (27931/102400)) (by norm_num) (by norm_num)
    reciprocalPart03Chunk00
    reciprocalPart03Chunk01)
    (Cover.join (b := (140709/512000)) (by norm_num) (by norm_num)
    (Cover.join (b := (280891/1024000)) (by norm_num) (by norm_num)
    reciprocalPart03Chunk02
    reciprocalPart03Chunk03)
    reciprocalPart03Chunk04))

end KiteDynamics.C1ReciprocalCert
