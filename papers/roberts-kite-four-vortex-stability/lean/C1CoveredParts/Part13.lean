module

public import C1GlobalCore

@[expose] public section

namespace KiteDynamics

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

private theorem c1Leaf156 : C1Cover (31489/25600) (629949/512000) :=
  C1Cover.leaf ⟨(18816944420898212307/10000000000000000000),(4707565262183672011/2500000000000000000)⟩ (by decide +kernel)

private theorem c1Leaf157 : C1Cover (629949/512000) (315059/256000) :=
  C1Cover.leaf ⟨(9415130524367344021/5000000000000000000),(18843585602405670581/10000000000000000000)⟩ (by decide +kernel)

private theorem c1Leaf158 : C1Cover (315059/256000) (630287/512000) :=
  C1Cover.leaf ⟨(18843585602405670579/10000000000000000000),(2357114762939231649/1250000000000000000)⟩ (by decide +kernel)

private theorem c1Leaf159 : C1Cover (630287/512000) (78807/64000) :=
  C1Cover.leaf ⟨(1885691810351385319/1000000000000000000),(18870258573683716673/10000000000000000000)⟩ (by decide +kernel)

private theorem c1Leaf160 : C1Cover (78807/64000) (5045/4096) :=
  C1Cover.leaf ⟨(18870258573683716671/10000000000000000000),(18883607034561714401/10000000000000000000)⟩ (by decide +kernel)

private theorem c1Leaf161 : C1Cover (5045/4096) (315397/256000) :=
  C1Cover.leaf ⟨(18883607034561714399/10000000000000000000),(18896963507816457393/10000000000000000000)⟩ (by decide +kernel)

private theorem c1Leaf162 : C1Cover (315397/256000) (630963/512000) :=
  C1Cover.leaf ⟨(18896963507816457391/10000000000000000000),(18910328015138899369/10000000000000000000)⟩ (by decide +kernel)

private theorem c1Leaf163 : C1Cover (630963/512000) (157783/128000) :=
  C1Cover.leaf ⟨(18910328015138899367/10000000000000000000),(18923700578242521829/10000000000000000000)⟩ (by decide +kernel)

private theorem c1Leaf164 : C1Cover (157783/128000) (631301/512000) :=
  C1Cover.leaf ⟨(18923700578242521827/10000000000000000000),(591783788089484973/312500000000000000)⟩ (by decide +kernel)

private theorem c1Leaf165 : C1Cover (631301/512000) (63147/51200) :=
  C1Cover.leaf ⟨(9468540609431759567/5000000000000000000),(1895046995876098363/1000000000000000000)⟩ (by decide +kernel)

private theorem c1Leaf166 : C1Cover (63147/51200) (631639/512000) :=
  C1Cover.leaf ⟨(4737617489690245907/2500000000000000000),(3792773363943418151/2000000000000000000)⟩ (by decide +kernel)

private theorem c1Leaf167 : C1Cover (631639/512000) (617/500) :=
  C1Cover.leaf ⟨(18963866819717090753/10000000000000000000),(18977271823537284221/10000000000000000000)⟩ (by decide +kernel)

theorem c1CoveredPart13 : C1Cover (31489/25600) (617/500) :=
  (C1Cover.join (a := (31489/25600)) (b := (315397/256000)) (c := (617/500)) (by norm_num) (by norm_num) (C1Cover.join (a := (31489/25600)) (b := (630287/512000)) (c := (315397/256000)) (by norm_num) (by norm_num) (C1Cover.join (a := (31489/25600)) (b := (629949/512000)) (c := (630287/512000)) (by norm_num) (by norm_num) c1Leaf156 (C1Cover.join (a := (629949/512000)) (b := (315059/256000)) (c := (630287/512000)) (by norm_num) (by norm_num) c1Leaf157 c1Leaf158)) (C1Cover.join (a := (630287/512000)) (b := (78807/64000)) (c := (315397/256000)) (by norm_num) (by norm_num) c1Leaf159 (C1Cover.join (a := (78807/64000)) (b := (5045/4096)) (c := (315397/256000)) (by norm_num) (by norm_num) c1Leaf160 c1Leaf161))) (C1Cover.join (a := (315397/256000)) (b := (631301/512000)) (c := (617/500)) (by norm_num) (by norm_num) (C1Cover.join (a := (315397/256000)) (b := (630963/512000)) (c := (631301/512000)) (by norm_num) (by norm_num) c1Leaf162 (C1Cover.join (a := (630963/512000)) (b := (157783/128000)) (c := (631301/512000)) (by norm_num) (by norm_num) c1Leaf163 c1Leaf164)) (C1Cover.join (a := (631301/512000)) (b := (63147/51200)) (c := (617/500)) (by norm_num) (by norm_num) c1Leaf165 (C1Cover.join (a := (63147/51200)) (b := (631639/512000)) (c := (617/500)) (by norm_num) (by norm_num) c1Leaf166 c1Leaf167))))

end KiteDynamics
