module

public import C1ReciprocalSigns

@[expose] public section

namespace KiteDynamics.C1ReciprocalCert

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart25Chunk00 : Cover (539121/1024000) (862699/1638400) :=
  (Cover.join (b := (8626463/16384000)) (by norm_num) (by norm_num)
    (Cover.join (b := (17252399/32768000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨3085986051/2500000000,6172043461/5000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨12343801493/10000000000,12343944207/10000000000⟩ (by decide +kernel)))
    (Cover.join (b := (17253453/32768000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨3085914697/2500000000,1542975187/1250000000⟩ (by decide +kernel))
    (Cover.leaf ⟨12343516087/10000000000,12343658791/10000000000⟩ (by decide +kernel))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart25Chunk01 : Cover (862699/1638400) (8627517/16384000) :=
  (Cover.join (b := (17254507/32768000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨771460837/625000000,1234351609/1000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨6171615351/5000000000,2468674679/2000000000⟩ (by decide +kernel)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart25Chunk02 : Cover (8627517/16384000) (2157011/4096000) :=
  (Cover.join (b := (17255561/32768000)) (by norm_num) (by norm_num)
    (Cover.join (b := (6902119/13107200)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨6171579679/5000000000,2468646141/2000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨771443001/625000000,12343159361/10000000000⟩ (by decide +kernel)))
    (Cover.join (b := (34511649/65536000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨493720667/400000000,12343088019/10000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨2468589067/2000000000,6171508339/5000000000⟩ (by decide +kernel))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart25Chunk03 : Cover (2157011/4096000) (8628571/16384000) :=
  (Cover.join (b := (3451323/6553600)) (by norm_num) (by norm_num)
    (Cover.join (b := (34512703/65536000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨12342873997/10000000000,6171472669/5000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨617140133/500000000,6171437/5000000⟩ (by decide +kernel)))
    (Cover.join (b := (34513757/65536000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨3085682831/2500000000,12342802663/10000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨12342659989/10000000000,12342731327/10000000000⟩ (by decide +kernel))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart25Chunk04 : Cover (8628571/16384000) (4314549/8192000) :=
  (Cover.join (b := (17257669/32768000)) (by norm_num) (by norm_num)
    (Cover.join (b := (34514811/65536000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨771411791/625000000,1542832499/1250000000⟩ (by decide +kernel))
    (Cover.leaf ⟨12342517323/10000000000,12342588659/10000000000⟩ (by decide +kernel)))
    (Cover.join (b := (6903173/13107200)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨1542805749/1250000000,6171258663/5000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨12342374663/10000000000,2468489199/2000000000⟩ (by decide +kernel))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart25Chunk05 : Cover (4314549/8192000) (69037/131072) :=
  (Cover.join (b := (17258723/32768000)) (by norm_num) (by norm_num)
    (Cover.join (b := (34516919/65536000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨6171151667/5000000000,6171187333/5000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨12342232007/10000000000,12342303337/10000000000⟩ (by decide +kernel)))
    (Cover.join (b := (34517973/65536000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨12342160681/10000000000,1234223201/1000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨3085522339/2500000000,3085540171/2500000000⟩ (by decide +kernel))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart25Chunk06 : Cover (69037/131072) (1078769/2048000) :=
  (Cover.join (b := (17259777/32768000)) (by norm_num) (by norm_num)
    (Cover.join (b := (34519027/65536000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨771376127/625000000,12342089359/10000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨1234194671/1000000000,2468403607/2000000000⟩ (by decide +kernel)))
    (Cover.join (b := (34520081/65536000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨12341875389/10000000000,12341946713/10000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨12341804069/10000000000,192841803/156250000⟩ (by decide +kernel))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem reciprocalPart25 : Cover (539121/1024000) (1078769/2048000) :=
  (Cover.join (b := (2157011/4096000)) (by norm_num) (by norm_num)
    (Cover.join (b := (862699/1638400)) (by norm_num) (by norm_num)
    reciprocalPart25Chunk00
    (Cover.join (b := (8627517/16384000)) (by norm_num) (by norm_num)
    reciprocalPart25Chunk01
    reciprocalPart25Chunk02))
    (Cover.join (b := (4314549/8192000)) (by norm_num) (by norm_num)
    (Cover.join (b := (8628571/16384000)) (by norm_num) (by norm_num)
    reciprocalPart25Chunk03
    reciprocalPart25Chunk04)
    (Cover.join (b := (69037/131072)) (by norm_num) (by norm_num)
    reciprocalPart25Chunk05
    reciprocalPart25Chunk06)))

end KiteDynamics.C1ReciprocalCert
