module

public import C1ReciprocalSigns

@[expose] public section

namespace KiteDynamics.C1ReciprocalCert

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart18Chunk00 : Cover (527/1024) (264027/512000) :=
  (Cover.join (b := (527527/1024000)) (by norm_num) (by norm_num)
    (Cover.join (b := (1054527/2048000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨1244812533/1000000000,6225233179/5000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨6222892783/5000000000,12448125333/10000000000⟩ (by decide +kernel)))
    (Cover.join (b := (1055581/2048000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨12443447063/10000000000,12445785569/10000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨12441109821/10000000000,6221723533/5000000000⟩ (by decide +kernel))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart18Chunk01 : Cover (264027/512000) (132277/256000) :=
  (Cover.join (b := (528581/1024000)) (by norm_num) (by norm_num)
    (Cover.join (b := (211327/409600)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨12438773841/10000000000,194392341/156250000⟩ (by decide +kernel))
    (Cover.leaf ⟨12436439123/10000000000,3109693461/2500000000⟩ (by decide +kernel)))
    (Cover.join (b := (1057689/2048000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨6217052833/5000000000,6218219563/5000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨388492921/312500000,12434105669/10000000000⟩ (by decide +kernel))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart18Chunk02 : Cover (132277/256000) (105927/204800) :=
  (Cover.join (b := (1058743/2048000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨621472127/500000000,497270939/400000000⟩ (by decide +kernel))
    (Cover.join (b := (2118013/4096000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨3107069387/2500000000,12429442543/10000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨12427112871/10000000000,12428277551/10000000000⟩ (by decide +kernel))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart18Chunk03 : Cover (105927/204800) (265081/512000) :=
  (Cover.join (b := (1059797/2048000)) (by norm_num) (by norm_num)
    (Cover.join (b := (2119067/4096000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨12425948509/10000000000,6213556437/5000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨776549029/625000000,388310891/312500000⟩ (by decide +kernel)))
    (Cover.join (b := (2120121/4096000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨6211810367/5000000000,12424784467/10000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨310561433/250000000,12423620737/10000000000⟩ (by decide +kernel))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart18Chunk04 : Cover (265081/512000) (530689/1024000) :=
  (Cover.join (b := (1060851/2048000)) (by norm_num) (by norm_num)
    (Cover.join (b := (84847/163840)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨12421294221/10000000000,12422457323/10000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨12420131439/10000000000,776330889/625000000⟩ (by decide +kernel)))
    (Cover.join (b := (2122229/4096000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨3104742243/2500000000,6210065721/5000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨12417806821/10000000000,496758759/400000000⟩ (by decide +kernel))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem reciprocalPart18Chunk05 : Cover (530689/1024000) (33201/64000) :=
  (Cover.join (b := (212381/409600)) (by norm_num) (by norm_num)
    (Cover.join (b := (2123283/4096000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨6208322493/5000000000,1552225853/1250000000⟩ (by decide +kernel))
    (Cover.leaf ⟨6207741733/5000000000,12416644989/10000000000⟩ (by decide +kernel)))
    (Cover.join (b := (2124337/4096000)) (by norm_num) (by norm_num)
    (Cover.leaf ⟨12414322263/10000000000,12415483469/10000000000⟩ (by decide +kernel))
    (Cover.leaf ⟨99305291/80000000,6207161133/5000000000⟩ (by decide +kernel))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem reciprocalPart18 : Cover (527/1024) (33201/64000) :=
  (Cover.join (b := (132277/256000)) (by norm_num) (by norm_num)
    (Cover.join (b := (264027/512000)) (by norm_num) (by norm_num)
    reciprocalPart18Chunk00
    reciprocalPart18Chunk01)
    (Cover.join (b := (265081/512000)) (by norm_num) (by norm_num)
    (Cover.join (b := (105927/204800)) (by norm_num) (by norm_num)
    reciprocalPart18Chunk02
    reciprocalPart18Chunk03)
    (Cover.join (b := (530689/1024000)) (by norm_num) (by norm_num)
    reciprocalPart18Chunk04
    reciprocalPart18Chunk05)))

end KiteDynamics.C1ReciprocalCert
