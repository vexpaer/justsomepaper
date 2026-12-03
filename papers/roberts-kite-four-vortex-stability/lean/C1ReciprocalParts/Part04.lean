module

public import C1ReciprocalSigns

@[expose] public section

namespace KiteDynamics.C1ReciprocalCert

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart04Chunk00 : Cover (35309/128000) (141763/512000) :=
  (Cover.join (b := (282999/1024000)) (by norm_num) (by norm_num)
    (Cover.join (b := (565471/2048000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨188315299/125000000,15068315831/10000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨15062131873/10000000000,15065223923/10000000000⟩ (by decide +kernel)))
    (Cover.join (b := (22661/81920)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨1505903969/1000000000,3765532969/2500000000⟩ (by decide +kernel))
    (Cover.leaf ⟨940996711/625000000,15059039693/10000000000⟩ (by decide +kernel))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart04Chunk01 : Cover (141763/512000) (14229/51200) :=
  (Cover.join (b := (284053/1024000)) (by norm_num) (by norm_num)
    (Cover.join (b := (567579/2048000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨3763213733/2500000000,15055947379/10000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨15049762363/10000000000,3010570987/2000000000⟩ (by decide +kernel)))
    (Cover.join (b := (568633/2048000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨15046669673/10000000000,7524881183/5000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨15043576863/10000000000,3761667419/2500000000⟩ (by decide +kernel))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart04Chunk02 : Cover (14229/51200) (142817/512000) :=
  (Cover.join (b := (285107/1024000)) (by norm_num) (by norm_num)
    (Cover.join (b := (569687/2048000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨15040483939/10000000000,7521788433/5000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨15037390903/10000000000,7520241971/5000000000⟩ (by decide +kernel)))
    (Cover.join (b := (570741/2048000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨7517148879/5000000000,7518695453/5000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨3757801127/2500000000,15034297761/10000000000⟩ (by decide +kernel))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart04Chunk03 : Cover (142817/512000) (8959/32000) :=
  (Cover.join (b := (286161/1024000)) (by norm_num) (by norm_num)
    (Cover.join (b := (114359/409600)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨15028111157/10000000000,15031204511/10000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨15025017707/10000000000,375702779/250000000⟩ (by decide +kernel)))
    (Cover.join (b := (572849/2048000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨7510962081/5000000000,1502501771/1000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨7509415263/5000000000,3004384833/2000000000⟩ (by decide +kernel))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem reciprocalPart04 : Cover (35309/128000) (8959/32000) :=
  (Cover.join (b := (14229/51200)) (by norm_num) (by norm_num)
    (Cover.join (b := (141763/512000)) (by norm_num) (by norm_num)
    reciprocalPart04Chunk00
    reciprocalPart04Chunk01)
    (Cover.join (b := (142817/512000)) (by norm_num) (by norm_num)
    reciprocalPart04Chunk02
    reciprocalPart04Chunk03))

end KiteDynamics.C1ReciprocalCert
