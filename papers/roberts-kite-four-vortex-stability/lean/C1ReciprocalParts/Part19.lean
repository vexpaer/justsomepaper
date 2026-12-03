module

public import C1ReciprocalSigns

@[expose] public section

namespace KiteDynamics.C1ReciprocalCert

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart19Chunk00 : Cover (33201/64000) (531743/1024000) :=
  (Cover.join (b := (1062959/2048000)) (by norm_num) (by norm_num)
    (Cover.join (b := (2125391/4096000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨3103000201/2500000000,6206580689/5000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨3102710137/2500000000,12412000807/10000000000⟩ (by decide +kernel)))
    (Cover.join (b := (425289/819200)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨387802519/312500000,12410840551/10000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨1551065123/1250000000,12409680611/10000000000⟩ (by decide +kernel))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart19Chunk01 : Cover (531743/1024000) (53227/102400) :=
  (Cover.join (b := (1064013/2048000)) (by norm_num) (by norm_num)
    (Cover.join (b := (2127499/4096000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨3101840419/2500000000,12408520987/10000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨2481240537/2000000000,12407361679/10000000000⟩ (by decide +kernel)))
    (Cover.join (b := (2128553/4096000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨12405044009/10000000000,193846917/156250000⟩ (by decide +kernel))
    (Cover.leaf ⟨12403885649/10000000000,3101261003/2500000000⟩ (by decide +kernel))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart19Chunk02 : Cover (53227/102400) (532797/1024000) :=
  (Cover.join (b := (1065067/2048000)) (by norm_num) (by norm_num)
    (Cover.join (b := (2129607/4096000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨2480545521/2000000000,3100971413/2500000000⟩ (by decide +kernel))
    (Cover.leaf ⟨6200784939/5000000000,1550340951/1250000000⟩ (by decide +kernel)))
    (Cover.join (b := (2130661/4096000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨6200206233/5000000000,12401569881/10000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨12399255371/10000000000,12400412469/10000000000⟩ (by decide +kernel))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart19Chunk03 : Cover (532797/1024000) (133331/256000) :=
  (Cover.join (b := (1066121/2048000)) (by norm_num) (by norm_num)
    (Cover.join (b := (426343/819200)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨387440581/312500000,6199627687/5000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨12396942129/10000000000,2479619719/2000000000⟩ (by decide +kernel)))
    (Cover.join (b := (2132769/4096000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨6197892991/5000000000,3099235533/2500000000⟩ (by decide +kernel))
    (Cover.leaf ⟨1549328769/1250000000,2479157197/2000000000⟩ (by decide +kernel))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem reciprocalPart19 : Cover (33201/64000) (133331/256000) :=
  (Cover.join (b := (53227/102400)) (by norm_num) (by norm_num)
    (Cover.join (b := (531743/1024000)) (by norm_num) (by norm_num)
    reciprocalPart19Chunk00
    reciprocalPart19Chunk01)
    (Cover.join (b := (532797/1024000)) (by norm_num) (by norm_num)
    reciprocalPart19Chunk02
    reciprocalPart19Chunk03))

end KiteDynamics.C1ReciprocalCert
