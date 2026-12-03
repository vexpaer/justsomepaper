module

public import C1ReciprocalSigns

@[expose] public section

namespace KiteDynamics.C1ReciprocalCert

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart15Chunk00 : Cover (1581/3200) (127007/256000) :=
  (Cover.join (b := (253487/512000)) (by norm_num) (by norm_num)
    (Cover.join (b := (506447/1024000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨12636933217/10000000000,6320907133/5000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨12632057133/10000000000,631846661/500000000⟩ (by decide +kernel)))
    (Cover.join (b := (507501/1024000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨6313593007/5000000000,789503571/625000000⟩ (by decide +kernel))
    (Cover.leaf ⟨6311159931/5000000000,12627186017/10000000000⟩ (by decide +kernel))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart15Chunk01 : Cover (127007/256000) (63767/128000) :=
  (Cover.join (b := (254541/512000)) (by norm_num) (by norm_num)
    (Cover.join (b := (101711/204800)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨12617458681/10000000000,2524463973/2000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨1576575309/1250000000,3154364671/2500000000⟩ (by decide +kernel)))
    (Cover.join (b := (509609/1024000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨6303875619/5000000000,504504099/400000000⟩ (by decide +kernel))
    (Cover.leaf ⟨6301452491/5000000000,12607751241/10000000000⟩ (by decide +kernel))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart15Chunk02 : Cover (63767/128000) (128061/256000) :=
  (Cover.join (b := (51119/102400)) (by norm_num) (by norm_num)
    (Cover.join (b := (510663/1024000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨12598063707/10000000000,2520580997/2000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨6296613707/5000000000,1259806371/1000000000⟩ (by decide +kernel)))
    (Cover.join (b := (511717/1024000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨6294198053/5000000000,12593227417/10000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨2516713957/2000000000,12588396109/10000000000⟩ (by decide +kernel))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart15Chunk03 : Cover (128061/256000) (32147/64000) :=
  (Cover.join (b := (256649/512000)) (by norm_num) (by norm_num)
    (Cover.join (b := (512771/1024000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨6289374227/5000000000,3145892447/2500000000⟩ (by decide +kernel))
    (Cover.leaf ⟨2514786423/2000000000,12578748457/10000000000⟩ (by decide +kernel)))
    (Cover.join (b := (20553/40960)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨1256912077/1000000000,6286966059/5000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨6282157211/5000000000,12569120773/10000000000⟩ (by decide +kernel))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem reciprocalPart15 : Cover (1581/3200) (32147/64000) :=
  (Cover.join (b := (63767/128000)) (by norm_num) (by norm_num)
    (Cover.join (b := (127007/256000)) (by norm_num) (by norm_num)
    reciprocalPart15Chunk00
    reciprocalPart15Chunk01)
    (Cover.join (b := (128061/256000)) (by norm_num) (by norm_num)
    reciprocalPart15Chunk02
    reciprocalPart15Chunk03))

end KiteDynamics.C1ReciprocalCert
