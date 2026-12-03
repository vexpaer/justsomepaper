module

public import C1ReciprocalSigns

@[expose] public section

namespace KiteDynamics.C1ReciprocalCert

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart21Chunk00 : Cover (66929/128000) (1071391/2048000) :=
  (Cover.join (b := (428451/819200)) (by norm_num) (by norm_num)
    (Cover.join (b := (4283983/8192000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨2475120923/2000000000,3094044971/2500000000⟩ (by decide +kernel))
    (Cover.leaf ⟨12375029429/10000000000,6187802309/5000000000⟩ (by decide +kernel)))
    (Cover.join (b := (4285037/8192000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨12374454321/10000000000,1546878679/1250000000⟩ (by decide +kernel))
    (Cover.leaf ⟨12373879293/10000000000,3093613581/2500000000⟩ (by decide +kernel))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart21Chunk01 : Cover (1071391/2048000) (535959/1024000) :=
  (Cover.join (b := (2143309/4096000)) (by norm_num) (by norm_num)
    (Cover.join (b := (4286091/8192000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨1546663043/1250000000,24167733/19531250⟩ (by decide +kernel))
    (Cover.leaf ⟨6186364737/5000000000,12373304347/10000000000⟩ (by decide +kernel)))
    (Cover.join (b := (857429/1638400)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨12372154683/10000000000,12372729477/10000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨12371579971/10000000000,6186077343/5000000000⟩ (by decide +kernel))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart21Chunk02 : Cover (535959/1024000) (214489/409600) :=
  (Cover.join (b := (2144363/4096000)) (by norm_num) (by norm_num)
    (Cover.join (b := (4288199/8192000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨12371005339/10000000000,6185789987/5000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨2474086157/2000000000,6185502671/5000000000⟩ (by decide +kernel)))
    (Cover.join (b := (4289253/8192000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨12369856311/10000000000,3092607697/2500000000⟩ (by decide +kernel))
    (Cover.leaf ⟨3092320479/2500000000,6184928157/5000000000⟩ (by decide +kernel))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart21Chunk03 : Cover (214489/409600) (268243/512000) :=
  (Cover.join (b := (2145417/4096000)) (by norm_num) (by norm_num)
    (Cover.join (b := (4290307/8192000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨30921769/25000000,12369281919/10000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨12368133363/10000000000,12368707603/10000000000⟩ (by decide +kernel)))
    (Cover.join (b := (4291361/8192000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨2473511841/2000000000,6184066683/5000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨12366985127/10000000000,1545944901/1250000000⟩ (by decide +kernel))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem reciprocalPart21 : Cover (66929/128000) (268243/512000) :=
  (Cover.join (b := (535959/1024000)) (by norm_num) (by norm_num)
    (Cover.join (b := (1071391/2048000)) (by norm_num) (by norm_num)
    reciprocalPart21Chunk00
    reciprocalPart21Chunk01)
    (Cover.join (b := (214489/409600)) (by norm_num) (by norm_num)
    reciprocalPart21Chunk02
    reciprocalPart21Chunk03))

end KiteDynamics.C1ReciprocalCert
