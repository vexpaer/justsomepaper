module

public import C1ReciprocalSigns

@[expose] public section

namespace KiteDynamics.C1ReciprocalCert

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart26Chunk00 : Cover (1078769/2048000) (8630679/16384000) :=
  (Cover.join (b := (17260831/32768000)) (by norm_num) (by norm_num)
    (Cover.join (b := (6904227/13107200)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨49366931/40000000,1542725509/1250000000⟩ (by decide +kernel))
    (Cover.leaf ⟨12341661433/10000000000,12341732753/10000000000⟩ (by decide +kernel)))
    (Cover.join (b := (34522189/65536000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨12341590117/10000000000,3085415359/2500000000⟩ (by decide +kernel))
    (Cover.leaf ⟨6170759401/5000000000,308539753/250000000⟩ (by decide +kernel))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart26Chunk01 : Cover (8630679/16384000) (4315603/8192000) :=
  (Cover.join (b := (3452377/6553600)) (by norm_num) (by norm_num)
    (Cover.join (b := (34523243/65536000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨192835117/156250000,2468303761/2000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨771336011/625000000,12341447491/10000000000⟩ (by decide +kernel)))
    (Cover.join (b := (34524297/65536000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨2468260973/2000000000,12341376179/10000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨2468246711/2000000000,3085326217/2500000000⟩ (by decide +kernel))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart26Chunk02 : Cover (4315603/8192000) (8631733/16384000) :=
  (Cover.join (b := (17262939/32768000)) (by norm_num) (by norm_num)
    (Cover.join (b := (34525351/65536000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨6170581123/5000000000,6170616779/5000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨6170545469/5000000000,12341162249/10000000000⟩ (by decide +kernel)))
    (Cover.join (b := (6905281/13107200)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨771313727/625000000,12341090941/10000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨12340948327/10000000000,2468203927/2000000000⟩ (by decide +kernel))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart26Chunk03 : Cover (8631733/16384000) (431613/819200) :=
  (Cover.join (b := (17263993/32768000)) (by norm_num) (by norm_num)
    (Cover.join (b := (34527459/65536000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨12340877023/10000000000,1234094833/1000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨12340805721/10000000000,6170438513/5000000000⟩ (by decide +kernel)))
    (Cover.join (b := (34528513/65536000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨617036721/500000000,3085201431/2500000000⟩ (by decide +kernel))
    (Cover.leaf ⟨154258289/125000000,12340734423/10000000000⟩ (by decide +kernel))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem reciprocalPart26 : Cover (1078769/2048000) (431613/819200) :=
  (Cover.join (b := (4315603/8192000)) (by norm_num) (by norm_num)
    (Cover.join (b := (8630679/16384000)) (by norm_num) (by norm_num)
    reciprocalPart26Chunk00
    reciprocalPart26Chunk01)
    (Cover.join (b := (8631733/16384000)) (by norm_num) (by norm_num)
    reciprocalPart26Chunk02
    reciprocalPart26Chunk03))

end KiteDynamics.C1ReciprocalCert
