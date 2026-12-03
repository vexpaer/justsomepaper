module

public import C1ReciprocalSigns

@[expose] public section

namespace KiteDynamics.C1ReciprocalCert

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart06Chunk00 : Cover (3689/12800) (74307/256000) :=
  (Cover.join (b := (148087/512000)) (by norm_num) (by norm_num)
    (Cover.join (b := (295647/1024000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨372840397/250000000,14919805503/10000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨3726856587/2500000000,14913615883/10000000000⟩ (by decide +kernel)))
    (Cover.join (b := (296701/1024000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨1490123693/1000000000,14907426351/10000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨297900953/200000000,14901236933/10000000000⟩ (by decide +kernel))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart06Chunk01 : Cover (74307/256000) (37417/128000) :=
  (Cover.join (b := (149141/512000)) (by norm_num) (by norm_num)
    (Cover.join (b := (59551/204800)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨2977771707/2000000000,14895047653/10000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨14882669607/10000000000,7444429269/5000000000⟩ (by decide +kernel)))
    (Cover.join (b := (298809/1024000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨7438240447/5000000000,1488266961/1000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨14870292419/10000000000,14876480897/10000000000⟩ (by decide +kernel))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart06Chunk02 : Cover (37417/128000) (75361/256000) :=
  (Cover.join (b := (30039/102400)) (by norm_num) (by norm_num)
    (Cover.join (b := (299863/1024000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨14864104207/10000000000,7435146211/5000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨3714479071/2500000000,1486410421/1000000000⟩ (by decide +kernel)))
    (Cover.join (b := (300917/1024000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨464116521/312500000,14857916287/10000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨7422770699/5000000000,594069147/400000000⟩ (by decide +kernel))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart06Chunk03 : Cover (75361/256000) (4743/16000) :=
  (Cover.join (b := (151249/512000)) (by norm_num) (by norm_num)
    (Cover.join (b := (301971/1024000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨2967870897/2000000000,14845541401/10000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨14833167957/10000000000,1854919311/1250000000⟩ (by decide +kernel)))
    (Cover.join (b := (12121/40960)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨185337273/125000000,370829199/250000000⟩ (by decide +kernel))
    (Cover.leaf ⟨3705199039/2500000000,14826981843/10000000000⟩ (by decide +kernel))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem reciprocalPart06 : Cover (3689/12800) (4743/16000) :=
  (Cover.join (b := (37417/128000)) (by norm_num) (by norm_num)
    (Cover.join (b := (74307/256000)) (by norm_num) (by norm_num)
    reciprocalPart06Chunk00
    reciprocalPart06Chunk01)
    (Cover.join (b := (75361/256000)) (by norm_num) (by norm_num)
    reciprocalPart06Chunk02
    reciprocalPart06Chunk03))

end KiteDynamics.C1ReciprocalCert
