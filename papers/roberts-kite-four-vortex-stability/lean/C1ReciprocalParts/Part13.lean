module

public import C1ReciprocalSigns

@[expose] public section

namespace KiteDynamics.C1ReciprocalCert

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart13Chunk00 : Cover (3689/8000) (59551/128000) :=
  (Cover.join (b := (4743/10240)) (by norm_num) (by norm_num)
    (Cover.join (b := (236623/512000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨1295399827/1000000000,12964376801/10000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨2588727731/2000000000,12953998273/10000000000⟩ (by decide +kernel)))
    (Cover.join (b := (237677/512000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨12933297991/10000000000,6471819329/5000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨3230744079/2500000000,6466648997/5000000000⟩ (by decide +kernel))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart13Chunk01 : Cover (59551/128000) (30039/64000) :=
  (Cover.join (b := (119629/256000)) (by norm_num) (by norm_num)
    (Cover.join (b := (238731/512000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨3228168417/2500000000,12922976319/10000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨12902390083/10000000000,12912673671/10000000000⟩ (by decide +kernel)))
    (Cover.join (b := (47957/102400)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨12892125597/10000000000,6451195043/5000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨6440940123/5000000000,16115157/12500000⟩ (by decide +kernel))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart13Chunk02 : Cover (30039/64000) (12121/25600) :=
  (Cover.join (b := (120683/256000)) (by norm_num) (by norm_num)
    (Cover.join (b := (240839/512000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨804478379/625000000,12881880249/10000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨6430723543/5000000000,12871654067/10000000000⟩ (by decide +kernel)))
    (Cover.join (b := (241893/512000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨2570251869/2000000000,12861447089/10000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨6420545437/5000000000,3212814837/2500000000⟩ (by decide +kernel))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart13Chunk03 : Cover (12121/25600) (15283/32000) :=
  (Cover.join (b := (121737/256000)) (by norm_num) (by norm_num)
    (Cover.join (b := (242947/512000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨6415470853/5000000000,12841090877/10000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨6410405937/5000000000,12830941709/10000000000⟩ (by decide +kernel)))
    (Cover.join (b := (244001/512000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨12810701407/10000000000,12820811877/10000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨6400305169/5000000000,1281070141/1000000000⟩ (by decide +kernel))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem reciprocalPart13 : Cover (3689/8000) (15283/32000) :=
  (Cover.join (b := (30039/64000)) (by norm_num) (by norm_num)
    (Cover.join (b := (59551/128000)) (by norm_num) (by norm_num)
    reciprocalPart13Chunk00
    reciprocalPart13Chunk01)
    (Cover.join (b := (12121/25600)) (by norm_num) (by norm_num)
    reciprocalPart13Chunk02
    reciprocalPart13Chunk03))

end KiteDynamics.C1ReciprocalCert
