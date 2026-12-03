module

public import C1ReciprocalSigns

@[expose] public section

namespace KiteDynamics.C1ReciprocalCert

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart16Chunk00 : Cover (32147/64000) (25823/51200) :=
  (Cover.join (b := (257703/512000)) (by norm_num) (by norm_num)
    (Cover.join (b := (514879/1024000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨784969567/625000000,502572577/400000000⟩ (by decide +kernel))
    (Cover.leaf ⟨3138679181/2500000000,502380523/400000000⟩ (by decide +kernel)))
    (Cover.join (b := (515933/1024000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨6274962689/5000000000,12554716727/10000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨6272569519/5000000000,12549925381/10000000000⟩ (by decide +kernel))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart16Chunk01 : Cover (25823/51200) (64821/128000) :=
  (Cover.join (b := (258757/512000)) (by norm_num) (by norm_num)
    (Cover.join (b := (516987/1024000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨2508071541/2000000000,12545139041/10000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨6267790691/5000000000,3135089427/2500000000⟩ (by decide +kernel)))
    (Cover.join (b := (518041/1024000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨1253081007/1000000000,2507116277/2000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨12526043771/10000000000,12530810073/10000000000⟩ (by decide +kernel))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart16Chunk02 : Cover (64821/128000) (259811/512000) :=
  (Cover.join (b := (103819/204800)) (by norm_num) (by norm_num)
    (Cover.join (b := (1037663/2048000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨12523662503/10000000000,6263021887/5000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨1565160311/1250000000,6261831253/5000000000⟩ (by decide +kernel)))
    (Cover.join (b := (1038717/2048000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨782431483/625000000,12521282491/10000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨6258263111/5000000000,12518903731/10000000000⟩ (by decide +kernel))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart16Chunk03 : Cover (259811/512000) (130169/256000) :=
  (Cover.join (b := (520149/1024000)) (by norm_num) (by norm_num)
    (Cover.join (b := (1039771/2048000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨3128537493/2500000000,500661049/400000000⟩ (by decide +kernel))
    (Cover.leaf ⟨48874121/39062500,500565999/400000000⟩ (by decide +kernel)))
    (Cover.join (b := (41633/81920)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨3127350309/2500000000,12511774979/10000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨12507028751/10000000000,12509401239/10000000000⟩ (by decide +kernel))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart16Chunk04 : Cover (130169/256000) (52173/102400) :=
  (Cover.join (b := (521203/1024000)) (by norm_num) (by norm_num)
    (Cover.join (b := (1041879/2048000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨6252328761/5000000000,6253514377/5000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨12502287549/10000000000,500186301/400000000⟩ (by decide +kernel)))
    (Cover.join (b := (1042933/2048000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨781244927/625000000,195348243/156250000⟩ (by decide +kernel))
    (Cover.leaf ⟨12497551371/10000000000,2499983767/2000000000⟩ (by decide +kernel))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart16Chunk05 : Cover (52173/102400) (16337/32000) :=
  (Cover.join (b := (522257/1024000)) (by norm_num) (by norm_num)
    (Cover.join (b := (1043987/2048000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨780949073/625000000,6248775687/5000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨12492820221/10000000000,12495185171/10000000000⟩ (by decide +kernel)))
    (Cover.join (b := (1045041/2048000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨12490456531/10000000000,48800079/39062500⟩ (by decide +kernel))
    (Cover.leaf ⟨12488094099/10000000000,6245228267/5000000000⟩ (by decide +kernel))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem reciprocalPart16 : Cover (32147/64000) (16337/32000) :=
  (Cover.join (b := (64821/128000)) (by norm_num) (by norm_num)
    (Cover.join (b := (25823/51200)) (by norm_num) (by norm_num)
    reciprocalPart16Chunk00
    reciprocalPart16Chunk01)
    (Cover.join (b := (130169/256000)) (by norm_num) (by norm_num)
    (Cover.join (b := (259811/512000)) (by norm_num) (by norm_num)
    reciprocalPart16Chunk02
    reciprocalPart16Chunk03)
    (Cover.join (b := (52173/102400)) (by norm_num) (by norm_num)
    reciprocalPart16Chunk04
    reciprocalPart16Chunk05)))

end KiteDynamics.C1ReciprocalCert
