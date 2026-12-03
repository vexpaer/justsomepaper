module

public import C1ReciprocalSigns

@[expose] public section

namespace KiteDynamics.C1ReciprocalCert

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart00Chunk00 : Cover (0) (527/8000) :=
  (Cover.join (b := (527/16000)) (by norm_num) (by norm_num)
    (Cover.join (b := (527/32000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨17308224559/10000000000,17320508077/10000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨8636193337/5000000000,8654112281/5000000000⟩ (by decide +kernel)))
    (Cover.join (b := (1581/32000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨17214584789/10000000000,17272386677/10000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨17136479791/10000000000,2151823099/1250000000⟩ (by decide +kernel))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart00Chunk01 : Cover (527/8000) (1581/16000) :=
  (Cover.join (b := (527/6400)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨2129971863/1250000000,8568239897/5000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨2115773821/1250000000,17039774907/10000000000⟩ (by decide +kernel)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart00Chunk02 : Cover (1581/16000) (527/4000) :=
  (Cover.join (b := (3689/32000)) (by norm_num) (by norm_num)
    (Cover.join (b := (6851/64000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨16863605437/10000000000,16926190571/10000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨4199360567/2500000000,52698767/31250000⟩ (by decide +kernel)))
    (Cover.join (b := (1581/12800)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨16727911547/10000000000,16797442271/10000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨8327610591/5000000000,334558231/200000000⟩ (by decide +kernel))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem reciprocalPart00 : Cover (0) (527/4000) :=
  (Cover.join (b := (527/8000)) (by norm_num) (by norm_num)
    reciprocalPart00Chunk00
    (Cover.join (b := (1581/16000)) (by norm_num) (by norm_num)
    reciprocalPart00Chunk01
    reciprocalPart00Chunk02))

end KiteDynamics.C1ReciprocalCert
