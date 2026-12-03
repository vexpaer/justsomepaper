module

public import C1ReciprocalSigns

@[expose] public section

namespace KiteDynamics.C1ReciprocalCert

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart02Chunk00 : Cover (527/2000) (6851/25600) :=
  (Cover.join (b := (67983/256000)) (by norm_num) (by norm_num)
    (Cover.join (b := (135439/512000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨15204169487/10000000000,15216495817/10000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨1898979799/1250000000,1520416949/1000000000⟩ (by decide +kernel)))
    (Cover.join (b := (136493/512000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨7589751381/5000000000,3038367679/2000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨15167162829/10000000000,3035900553/2000000000⟩ (by decide +kernel))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart02Chunk01 : Cover (6851/25600) (69037/256000) :=
  (Cover.join (b := (137547/512000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨1894352353/1250000000,947947677/625000000⟩ (by decide +kernel))
    (Cover.join (b := (275621/1024000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨7574322683/5000000000,15154818827/10000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨605698839/400000000,15148645369/10000000000⟩ (by decide +kernel))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart02Chunk02 : Cover (69037/256000) (17391/64000) :=
  (Cover.join (b := (138601/512000)) (by norm_num) (by norm_num)
    (Cover.join (b := (11067/40960)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨15136295681/10000000000,7571235489/5000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨15130119511/10000000000,3784073921/2500000000⟩ (by decide +kernel)))
    (Cover.join (b := (277729/1024000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨15123942493/10000000000,7565059757/5000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨15117764657/10000000000,472623203/312500000⟩ (by decide +kernel))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem reciprocalPart02 : Cover (527/2000) (17391/64000) :=
  (Cover.join (b := (6851/25600)) (by norm_num) (by norm_num)
    reciprocalPart02Chunk00
    (Cover.join (b := (69037/256000)) (by norm_num) (by norm_num)
    reciprocalPart02Chunk01
    reciprocalPart02Chunk02))

end KiteDynamics.C1ReciprocalCert
