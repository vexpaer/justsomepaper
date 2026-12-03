module

public import C1ReciprocalSigns

@[expose] public section

namespace KiteDynamics.C1ReciprocalCert

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart01Chunk00 : Cover (527/4000) (527/3200) :=
  (Cover.join (b := (4743/32000)) (by norm_num) (by norm_num)
    (Cover.join (b := (8959/64000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨8289788021/5000000000,3331044237/2000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨3300235509/2000000000,3315915209/2000000000⟩ (by decide +kernel)))
    (Cover.join (b := (10013/64000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨16420223273/10000000000,4125294387/2500000000⟩ (by decide +kernel))
    (Cover.leaf ⟨3267381327/2000000000,4105055819/2500000000⟩ (by decide +kernel))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart01Chunk01 : Cover (527/3200) (1581/8000) :=
  (Cover.join (b := (5797/32000)) (by norm_num) (by norm_num)
    (Cover.join (b := (11067/64000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨3250283313/2000000000,8168453319/5000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨16163937251/10000000000,2031427071/1250000000⟩ (by decide +kernel)))
    (Cover.join (b := (12121/64000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨8037323953/5000000000,8081968627/5000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨15983722567/10000000000,16074647909/10000000000⟩ (by decide +kernel))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart01Chunk02 : Cover (1581/8000) (6851/32000) :=
  (Cover.join (b := (527/2560)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨1986416241/1250000000,1598372257/1000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨15797633207/10000000000,15891329931/10000000000⟩ (by decide +kernel)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart01Chunk03 : Cover (6851/32000) (3689/16000) :=
  (Cover.join (b := (14229/64000)) (by norm_num) (by norm_num)
    (Cover.join (b := (27931/128000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨15750345297/10000000000,1579763321/1000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨15702790037/10000000000,157503453/100000000⟩ (by decide +kernel)))
    (Cover.join (b := (5797/25600)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨15654986247/10000000000,392569751/250000000⟩ (by decide +kernel))
    (Cover.leaf ⟨15606952387/10000000000,12523989/8000000⟩ (by decide +kernel))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart01Chunk04 : Cover (3689/16000) (1581/6400) :=
  (Cover.join (b := (15283/64000)) (by norm_num) (by norm_num)
    (Cover.join (b := (30039/128000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨15558706559/10000000000,1560695239/1000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨15510266507/10000000000,7779353281/5000000000⟩ (by decide +kernel)))
    (Cover.join (b := (31093/128000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨3092329923/2000000000,1551026651/1000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨3082574581/2000000000,7730824809/5000000000⟩ (by decide +kernel))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart01Chunk05 : Cover (1581/6400) (16337/64000) :=
  (Cover.join (b := (32147/128000)) (by norm_num) (by norm_num)
    (Cover.join (b := (63767/256000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨15388429841/10000000000,3853218227/2500000000⟩ (by decide +kernel))
    (Cover.leaf ⟨3840988261/2500000000,3847107461/2500000000⟩ (by decide +kernel)))
    (Cover.join (b := (64821/256000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨766972227/500000000,15363953047/10000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨3062981267/2000000000,15339444543/10000000000⟩ (by decide +kernel))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart01Chunk06 : Cover (16337/64000) (33201/128000) :=
  (Cover.join (b := (527/2048)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨15290340411/10000000000,7657453169/5000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨1908218591/1250000000,7645170207/5000000000⟩ (by decide +kernel)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart01Chunk07 : Cover (33201/128000) (527/2000) :=
  (Cover.join (b := (66929/256000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨1905141653/1250000000,15265748731/10000000000⟩ (by decide +kernel))
    (Cover.join (b := (26877/102400)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨15228817139/10000000000,15241133227/10000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨7608247907/5000000000,7614408571/5000000000⟩ (by decide +kernel))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem reciprocalPart01 : Cover (527/4000) (527/2000) :=
  (Cover.join (b := (1581/8000)) (by norm_num) (by norm_num)
    (Cover.join (b := (527/3200)) (by norm_num) (by norm_num)
    reciprocalPart01Chunk00
    reciprocalPart01Chunk01)
    (Cover.join (b := (3689/16000)) (by norm_num) (by norm_num)
    (Cover.join (b := (6851/32000)) (by norm_num) (by norm_num)
    reciprocalPart01Chunk02
    reciprocalPart01Chunk03)
    (Cover.join (b := (1581/6400)) (by norm_num) (by norm_num)
    reciprocalPart01Chunk04
    (Cover.join (b := (16337/64000)) (by norm_num) (by norm_num)
    reciprocalPart01Chunk05
    (Cover.join (b := (33201/128000)) (by norm_num) (by norm_num)
    reciprocalPart01Chunk06
    reciprocalPart01Chunk07)))))

end KiteDynamics.C1ReciprocalCert
