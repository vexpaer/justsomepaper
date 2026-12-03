module

public import C1ReciprocalSigns

@[expose] public section

namespace KiteDynamics.C1ReciprocalCert

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart20Chunk00 : Cover (133331/256000) (533851/1024000) :=
  (Cover.join (b := (42687/81920)) (by norm_num) (by norm_num)
    (Cover.join (b := (2133823/4096000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨12393474637/10000000000,2478926031/2000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨12392319439/10000000000,154918433/125000000⟩ (by decide +kernel)))
    (Cover.join (b := (2134877/4096000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨12391164557/10000000000,6196159721/5000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨1548751249/1250000000,154889557/125000000⟩ (by decide +kernel))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart20Chunk01 : Cover (533851/1024000) (267189/512000) :=
  (Cover.join (b := (1068229/2048000)) (by norm_num) (by norm_num)
    (Cover.join (b := (2135931/4096000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨6194427871/5000000000,2478001999/2000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨12387701809/10000000000,2477771149/2000000000⟩ (by decide +kernel)))
    (Cover.join (b := (427397/819200)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨12386548193/10000000000,3096925453/2500000000⟩ (by decide +kernel))
    (Cover.leaf ⟨3096348723/2500000000,3096637049/2500000000⟩ (by decide +kernel))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart20Chunk02 : Cover (267189/512000) (1069283/2048000) :=
  (Cover.join (b := (2138039/4096000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨12384241909/10000000000,2477078979/2000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨12383089241/10000000000,1548030239/1250000000⟩ (by decide +kernel)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart20Chunk03 : Cover (1069283/2048000) (106981/204800) :=
  (Cover.join (b := (2139093/4096000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨1238193689/1000000000,3095772311/2500000000⟩ (by decide +kernel))
    (Cover.join (b := (4278713/8192000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨12381360833/10000000000,12381936893/10000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨2476156971/2000000000,3095340209/2500000000⟩ (by decide +kernel))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart20Chunk04 : Cover (106981/204800) (1070337/2048000) :=
  (Cover.join (b := (2140147/4096000)) (by norm_num) (by norm_num)
    (Cover.join (b := (4279767/8192000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨12380208957/10000000000,6190392429/5000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨12379633137/10000000000,38688153/31250000⟩ (by decide +kernel)))
    (Cover.join (b := (4280821/8192000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨12379057397/10000000000,618981657/500000000⟩ (by decide +kernel))
    (Cover.leaf ⟨2475696347/2000000000,61895287/50000000⟩ (by decide +kernel))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart20Chunk05 : Cover (1070337/2048000) (66929/128000) :=
  (Cover.join (b := (2141201/4096000)) (by norm_num) (by norm_num)
    (Cover.join (b := (34255/65536)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨12377906153/10000000000,6189240869/5000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨247546613/200000000,3094476539/2500000000⟩ (by decide +kernel)))
    (Cover.join (b := (4282929/8192000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨6188377613/5000000000,12377330653/10000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨12376179881/10000000000,12376755229/10000000000⟩ (by decide +kernel))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem reciprocalPart20 : Cover (133331/256000) (66929/128000) :=
  (Cover.join (b := (267189/512000)) (by norm_num) (by norm_num)
    (Cover.join (b := (533851/1024000)) (by norm_num) (by norm_num)
    reciprocalPart20Chunk00
    reciprocalPart20Chunk01)
    (Cover.join (b := (106981/204800)) (by norm_num) (by norm_num)
    (Cover.join (b := (1069283/2048000)) (by norm_num) (by norm_num)
    reciprocalPart20Chunk02
    reciprocalPart20Chunk03)
    (Cover.join (b := (1070337/2048000)) (by norm_num) (by norm_num)
    reciprocalPart20Chunk04
    reciprocalPart20Chunk05)))

end KiteDynamics.C1ReciprocalCert
