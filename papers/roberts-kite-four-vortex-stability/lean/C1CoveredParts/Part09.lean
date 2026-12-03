module

public import C1GlobalCore

@[expose] public section

namespace KiteDynamics

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

private theorem c1Leaf108 : C1Cover (155417/128000) (621837/512000) :=
  C1Cover.leaf ⟨(909332430814566721/500000000000000000),(18199609828152810989/10000000000000000000)⟩ (by decide +kernel)

private theorem c1Leaf109 : C1Cover (621837/512000) (311003/256000) :=
  C1Cover.leaf ⟨(18199609828152810987/10000000000000000000),(18212577950902677227/10000000000000000000)⟩ (by decide +kernel)

private theorem c1Leaf110 : C1Cover (311003/256000) (24887/20480) :=
  C1Cover.leaf ⟨(728503118036107089/400000000000000000),(9112776502658302069/5000000000000000000)⟩ (by decide +kernel)

private theorem c1Leaf111 : C1Cover (24887/20480) (77793/64000) :=
  C1Cover.leaf ⟨(2278194125664575517/1250000000000000000),(18238535012183075883/10000000000000000000)⟩ (by decide +kernel)

private theorem c1Leaf112 : C1Cover (77793/64000) (622513/512000) :=
  C1Cover.leaf ⟨(18238535012183075881/10000000000000000000),(18251523992303580453/10000000000000000000)⟩ (by decide +kernel)

private theorem c1Leaf113 : C1Cover (622513/512000) (311341/256000) :=
  C1Cover.leaf ⟨(18251523992303580451/10000000000000000000),(3652903993298560021/2000000000000000000)⟩ (by decide +kernel)

private theorem c1Leaf114 : C1Cover (311341/256000) (622851/512000) :=
  C1Cover.leaf ⟨(18264519966492800103/10000000000000000000),(456938073889470039/250000000000000000)⟩ (by decide +kernel)

private theorem c1Leaf115 : C1Cover (622851/512000) (31151/25600) :=
  C1Cover.leaf ⟨(9138761477789400779/5000000000000000000),(914526649020161299/500000000000000000)⟩ (by decide +kernel)

private theorem c1Leaf116 : C1Cover (31151/25600) (623189/512000) :=
  C1Cover.leaf ⟨(9145266490201612989/5000000000000000000),(4575887515455369679/2500000000000000000)⟩ (by decide +kernel)

private theorem c1Leaf117 : C1Cover (623189/512000) (311679/256000) :=
  C1Cover.leaf ⟨(9151775030910739357/5000000000000000000),(9158287110351459423/5000000000000000000)⟩ (by decide +kernel)

private theorem c1Leaf118 : C1Cover (311679/256000) (623527/512000) :=
  C1Cover.leaf ⟨(4579143555175729711/2500000000000000000),(36659210955862097/20000000000000000)⟩ (by decide +kernel)

private theorem c1Leaf119 : C1Cover (623527/512000) (38981/32000) :=
  C1Cover.leaf ⟨(9164802738965524249/5000000000000000000),(18342643854403701977/10000000000000000000)⟩ (by decide +kernel)

theorem c1CoveredPart09 : C1Cover (155417/128000) (38981/32000) :=
  (C1Cover.join (a := (155417/128000)) (b := (311341/256000)) (c := (38981/32000)) (by norm_num) (by norm_num) (C1Cover.join (a := (155417/128000)) (b := (24887/20480)) (c := (311341/256000)) (by norm_num) (by norm_num) (C1Cover.join (a := (155417/128000)) (b := (621837/512000)) (c := (24887/20480)) (by norm_num) (by norm_num) c1Leaf108 (C1Cover.join (a := (621837/512000)) (b := (311003/256000)) (c := (24887/20480)) (by norm_num) (by norm_num) c1Leaf109 c1Leaf110)) (C1Cover.join (a := (24887/20480)) (b := (77793/64000)) (c := (311341/256000)) (by norm_num) (by norm_num) c1Leaf111 (C1Cover.join (a := (77793/64000)) (b := (622513/512000)) (c := (311341/256000)) (by norm_num) (by norm_num) c1Leaf112 c1Leaf113))) (C1Cover.join (a := (311341/256000)) (b := (623189/512000)) (c := (38981/32000)) (by norm_num) (by norm_num) (C1Cover.join (a := (311341/256000)) (b := (622851/512000)) (c := (623189/512000)) (by norm_num) (by norm_num) c1Leaf114 (C1Cover.join (a := (622851/512000)) (b := (31151/25600)) (c := (623189/512000)) (by norm_num) (by norm_num) c1Leaf115 c1Leaf116)) (C1Cover.join (a := (623189/512000)) (b := (311679/256000)) (c := (38981/32000)) (by norm_num) (by norm_num) c1Leaf117 (C1Cover.join (a := (311679/256000)) (b := (623527/512000)) (c := (38981/32000)) (by norm_num) (by norm_num) c1Leaf118 c1Leaf119))))

end KiteDynamics
