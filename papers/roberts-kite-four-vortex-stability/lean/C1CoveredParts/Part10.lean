module

public import C1GlobalCore

@[expose] public section

namespace KiteDynamics

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

private theorem c1Leaf120 : C1Cover (38981/32000) (124773/102400) :=
  C1Cover.leaf ⟨(733705754176148079/400000000000000000),(4588922342758308667/2500000000000000000)⟩ (by decide +kernel)

private theorem c1Leaf121 : C1Cover (124773/102400) (312017/256000) :=
  C1Cover.leaf ⟨(9177844685516617333/5000000000000000000),(9184371024373355889/5000000000000000000)⟩ (by decide +kernel)

private theorem c1Leaf122 : C1Cover (312017/256000) (624203/512000) :=
  C1Cover.leaf ⟨(574023189023334743/312500000000000000),(18381801908486096863/10000000000000000000)⟩ (by decide +kernel)

private theorem c1Leaf123 : C1Cover (624203/512000) (156093/128000) :=
  C1Cover.leaf ⟨(18381801908486096861/10000000000000000000),(919743448560422009/500000000000000000)⟩ (by decide +kernel)

private theorem c1Leaf124 : C1Cover (156093/128000) (624541/512000) :=
  C1Cover.leaf ⟨(9197434485604220089/5000000000000000000),(18407943257886066861/10000000000000000000)⟩ (by decide +kernel)

private theorem c1Leaf125 : C1Cover (624541/512000) (62471/51200) :=
  C1Cover.leaf ⟨(18407943257886066859/10000000000000000000),(1151314049344172807/625000000000000000)⟩ (by decide +kernel)

private theorem c1Leaf126 : C1Cover (62471/51200) (624879/512000) :=
  C1Cover.leaf ⟨(1842102478950676491/1000000000000000000),(9217056793536986521/5000000000000000000)⟩ (by decide +kernel)

private theorem c1Leaf127 : C1Cover (624879/512000) (78131/64000) :=
  C1Cover.leaf ⟨(230426419838424663/125000000000000000),(4611802417901742083/2500000000000000000)⟩ (by decide +kernel)

private theorem c1Leaf128 : C1Cover (78131/64000) (625217/512000) :=
  C1Cover.leaf ⟨(1844720967160696833/1000000000000000000),(1153769566508815859/625000000000000000)⟩ (by decide +kernel)

private theorem c1Leaf129 : C1Cover (625217/512000) (312693/256000) :=
  C1Cover.leaf ⟨(9230156532070526871/5000000000000000000),(18473423785727745481/10000000000000000000)⟩ (by decide +kernel)

private theorem c1Leaf130 : C1Cover (312693/256000) (125111/102400) :=
  C1Cover.leaf ⟨(18473423785727745479/10000000000000000000),(1848654185743496019/1000000000000000000)⟩ (by decide +kernel)

private theorem c1Leaf131 : C1Cover (125111/102400) (156431/128000) :=
  C1Cover.leaf ⟨(4621635464358740047/2500000000000000000),(9249833650173601017/5000000000000000000)⟩ (by decide +kernel)

theorem c1CoveredPart10 : C1Cover (38981/32000) (156431/128000) :=
  (C1Cover.join (a := (38981/32000)) (b := (62471/51200)) (c := (156431/128000)) (by norm_num) (by norm_num) (C1Cover.join (a := (38981/32000)) (b := (624203/512000)) (c := (62471/51200)) (by norm_num) (by norm_num) (C1Cover.join (a := (38981/32000)) (b := (124773/102400)) (c := (624203/512000)) (by norm_num) (by norm_num) c1Leaf120 (C1Cover.join (a := (124773/102400)) (b := (312017/256000)) (c := (624203/512000)) (by norm_num) (by norm_num) c1Leaf121 c1Leaf122)) (C1Cover.join (a := (624203/512000)) (b := (156093/128000)) (c := (62471/51200)) (by norm_num) (by norm_num) c1Leaf123 (C1Cover.join (a := (156093/128000)) (b := (624541/512000)) (c := (62471/51200)) (by norm_num) (by norm_num) c1Leaf124 c1Leaf125))) (C1Cover.join (a := (62471/51200)) (b := (625217/512000)) (c := (156431/128000)) (by norm_num) (by norm_num) (C1Cover.join (a := (62471/51200)) (b := (624879/512000)) (c := (625217/512000)) (by norm_num) (by norm_num) c1Leaf126 (C1Cover.join (a := (624879/512000)) (b := (78131/64000)) (c := (625217/512000)) (by norm_num) (by norm_num) c1Leaf127 c1Leaf128)) (C1Cover.join (a := (625217/512000)) (b := (312693/256000)) (c := (156431/128000)) (by norm_num) (by norm_num) c1Leaf129 (C1Cover.join (a := (312693/256000)) (b := (125111/102400)) (c := (156431/128000)) (by norm_num) (by norm_num) c1Leaf130 c1Leaf131))))

end KiteDynamics
