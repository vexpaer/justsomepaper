module

public import C1ReciprocalSigns

@[expose] public section

namespace KiteDynamics.C1ReciprocalCert

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart08Chunk00 : Cover (10013/32000) (40579/128000) :=
  (Cover.join (b := (80631/256000)) (by norm_num) (by norm_num)
    (Cover.join (b := (32147/102400)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨14610908443/10000000000,14623223889/10000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨7299298959/5000000000,7305454223/5000000000⟩ (by decide +kernel)))
    (Cover.join (b := (161789/512000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨7293146241/5000000000,14598597921/10000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨910874519/625000000,2917258497/2000000000⟩ (by decide +kernel))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart08Chunk01 : Cover (40579/128000) (20553/64000) :=
  (Cover.join (b := (16337/51200)) (by norm_num) (by norm_num)
    (Cover.join (b := (162843/512000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨14561697551/10000000000,14573992307/10000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨14549408391/10000000000,7280848777/5000000000⟩ (by decide +kernel)))
    (Cover.join (b := (163897/512000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨3634281247/2500000000,7274704197/5000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨14524847507/10000000000,14537124991/10000000000⟩ (by decide +kernel))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart08Chunk02 : Cover (20553/64000) (41633/128000) :=
  (Cover.join (b := (82739/256000)) (by norm_num) (by norm_num)
    (Cover.join (b := (164951/512000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨1451257611/1000000000,1452484751/1000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨181253887/125000000,14512576113/10000000000⟩ (by decide +kernel)))
    (Cover.join (b := (33201/102400)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨14488052217/10000000000,14500310963/10000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨361895001/250000000,724402611/500000000⟩ (by decide +kernel))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart08Chunk03 : Cover (41633/128000) (527/1600) :=
  (Cover.join (b := (83793/256000)) (by norm_num) (by norm_num)
    (Cover.join (b := (167059/512000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨14463554587/10000000000,14475800043/10000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨903207251/625000000,1446355459/1000000000⟩ (by decide +kernel)))
    (Cover.join (b := (168113/512000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨7219542241/5000000000,14451316019/10000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨14426860139/10000000000,2887816897/2000000000⟩ (by decide +kernel))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem reciprocalPart08 : Cover (10013/32000) (527/1600) :=
  (Cover.join (b := (20553/64000)) (by norm_num) (by norm_num)
    (Cover.join (b := (40579/128000)) (by norm_num) (by norm_num)
    reciprocalPart08Chunk00
    reciprocalPart08Chunk01)
    (Cover.join (b := (41633/128000)) (by norm_num) (by norm_num)
    reciprocalPart08Chunk02
    reciprocalPart08Chunk03))

end KiteDynamics.C1ReciprocalCert
