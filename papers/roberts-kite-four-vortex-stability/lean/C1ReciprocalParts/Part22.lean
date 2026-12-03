module

public import C1ReciprocalSigns

@[expose] public section

namespace KiteDynamics.C1ReciprocalCert

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart22Chunk00 : Cover (268243/512000) (1073499/2048000) :=
  (Cover.join (b := (2146471/4096000)) (by norm_num) (by norm_num)
    (Cover.join (b := (858483/1638400)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨12366411127/10000000000,1236698513/1000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨12365837207/10000000000,1236641113/1000000000⟩ (by decide +kernel)))
    (Cover.join (b := (4293469/8192000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨6182631683/5000000000,1236583721/1000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨3091172401/2500000000,12365263369/10000000000⟩ (by decide +kernel))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart22Chunk01 : Cover (1073499/2048000) (537013/1024000) :=
  (Cover.join (b := (85901/163840)) (by norm_num) (by norm_num)
    (Cover.join (b := (4294523/8192000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨12364115921/10000000000,12364689607/10000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨6181771159/5000000000,3091028981/2500000000⟩ (by decide +kernel)))
    (Cover.join (b := (4295577/8192000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨6181484397/5000000000,12363542321/10000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨3090598837/2500000000,12362968797/10000000000⟩ (by decide +kernel))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart22Chunk02 : Cover (537013/1024000) (1074553/2048000) :=
  (Cover.join (b := (2148579/4096000)) (by norm_num) (by norm_num)
    (Cover.join (b := (4296631/8192000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨6180910991/5000000000,12362395351/10000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨1545156087/1250000000,2472364397/2000000000⟩ (by decide +kernel)))
    (Cover.join (b := (859537/1638400)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨386271109/312500000,12361248699/10000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨12360102359/10000000000,12360675491/10000000000⟩ (by decide +kernel))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart22Chunk03 : Cover (1074553/2048000) (2149633/4096000) :=
  (Cover.join (b := (4298739/8192000)) (by norm_num) (by norm_num)
    (Cover.join (b := (8596951/16384000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨494392633/400000000,6180051181/5000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨1235952931/1000000000,3089953957/2500000000⟩ (by decide +kernel)))
    (Cover.join (b := (1719601/3276800)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨2471848563/2000000000,12359529313/10000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨617947817/500000000,6179621409/5000000000⟩ (by decide +kernel))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart22Chunk04 : Cover (2149633/4096000) (26877/51200) :=
  (Cover.join (b := (4299793/8192000)) (by norm_num) (by norm_num)
    (Cover.join (b := (8599059/16384000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨2471733977/2000000000,12358956343/10000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨12358383449/10000000000,193104217/156250000⟩ (by decide +kernel)))
    (Cover.join (b := (8600113/16384000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨12358097033/10000000000,3089595863/2500000000⟩ (by decide +kernel))
    (Cover.leaf ⟨12357810637/10000000000,3089524259/2500000000⟩ (by decide +kernel))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem reciprocalPart22 : Cover (268243/512000) (26877/51200) :=
  (Cover.join (b := (537013/1024000)) (by norm_num) (by norm_num)
    (Cover.join (b := (1073499/2048000)) (by norm_num) (by norm_num)
    reciprocalPart22Chunk00
    reciprocalPart22Chunk01)
    (Cover.join (b := (1074553/2048000)) (by norm_num) (by norm_num)
    reciprocalPart22Chunk02
    (Cover.join (b := (2149633/4096000)) (by norm_num) (by norm_num)
    reciprocalPart22Chunk03
    reciprocalPart22Chunk04)))

end KiteDynamics.C1ReciprocalCert
