module

public import C1ReciprocalSigns

@[expose] public section

namespace KiteDynamics.C1ReciprocalCert

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart17Chunk00 : Cover (16337/32000) (261919/512000) :=
  (Cover.join (b := (523311/1024000)) (by norm_num) (by norm_num)
    (Cover.join (b := (209219/409600)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨3121433231/2500000000,6244047051/5000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨12483373007/10000000000,12485732927/10000000000⟩ (by decide +kernel)))
    (Cover.join (b := (1047149/2048000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨12481014349/10000000000,1248337301/1000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨3119664237/2500000000,780063397/625000000⟩ (by decide +kernel))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart17Chunk01 : Cover (261919/512000) (131223/256000) :=
  (Cover.join (b := (104873/204800)) (by norm_num) (by norm_num)
    (Cover.join (b := (1048203/2048000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨6238150403/5000000000,12478656951/10000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨6236972961/5000000000,12476300809/10000000000⟩ (by decide +kernel)))
    (Cover.join (b := (1049257/2048000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨12471592297/10000000000,498957837/400000000⟩ (by decide +kernel))
    (Cover.leaf ⟨12469239931/10000000000,124715923/100000000⟩ (by decide +kernel))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart17Chunk02 : Cover (131223/256000) (262973/512000) :=
  (Cover.join (b := (525419/1024000)) (by norm_num) (by norm_num)
    (Cover.join (b := (1050311/2048000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨498675553/400000000,6234619967/5000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨6232269489/5000000000,3116722207/2500000000⟩ (by decide +kernel)))
    (Cover.join (b := (210273/409600)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨1246219039/1000000000,12464538981/10000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨12459843063/10000000000,12462190393/10000000000⟩ (by decide +kernel))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart17Chunk03 : Cover (262973/512000) (527/1024) :=
  (Cover.join (b := (526473/1024000)) (by norm_num) (by norm_num)
    (Cover.join (b := (1052419/2048000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨3114374249/2500000000,6229921533/5000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨3113788047/2500000000,12457496999/10000000000⟩ (by decide +kernel)))
    (Cover.join (b := (1053473/2048000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨6226404321/5000000000,12455152191/10000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨2490093271/2000000000,2490561729/2000000000⟩ (by decide +kernel))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem reciprocalPart17 : Cover (16337/32000) (527/1024) :=
  (Cover.join (b := (131223/256000)) (by norm_num) (by norm_num)
    (Cover.join (b := (261919/512000)) (by norm_num) (by norm_num)
    reciprocalPart17Chunk00
    reciprocalPart17Chunk01)
    (Cover.join (b := (262973/512000)) (by norm_num) (by norm_num)
    reciprocalPart17Chunk02
    reciprocalPart17Chunk03))

end KiteDynamics.C1ReciprocalCert
