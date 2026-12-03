module

public import C1CoveredParts.Part00
public import C1CoveredParts.Part01
public import C1CoveredParts.Part02
public import C1CoveredParts.Part03
public import C1CoveredParts.Part04
public import C1CoveredParts.Part05
public import C1CoveredParts.Part06
public import C1CoveredParts.Part07
public import C1CoveredParts.Part08
public import C1CoveredParts.Part09
public import C1CoveredParts.Part10
public import C1CoveredParts.Part11
public import C1CoveredParts.Part12
public import C1CoveredParts.Part13

@[expose] public section

namespace KiteDynamics

/-- Exact rational cover of the entire closed C1 spectral window. -/
theorem c1WholeCover : C1Cover (4767/4000) (617/500) :=
  (C1Cover.join (a := (4767/4000)) (b := (154403/128000)) (c := (617/500)) (by norm_num) (by norm_num) (C1Cover.join (a := (4767/4000)) (b := (306609/256000)) (c := (154403/128000)) (by norm_num) (by norm_num) (C1Cover.join (a := (4767/4000)) (b := (61119/51200)) (c := (306609/256000)) (by norm_num) (by norm_num) c1CoveredPart00 (C1Cover.join (a := (61119/51200)) (b := (153051/128000)) (c := (306609/256000)) (by norm_num) (by norm_num) c1CoveredPart01 c1CoveredPart02)) (C1Cover.join (a := (306609/256000)) (b := (307623/256000)) (c := (154403/128000)) (by norm_num) (by norm_num) (C1Cover.join (a := (306609/256000)) (b := (76779/64000)) (c := (307623/256000)) (by norm_num) (by norm_num) c1CoveredPart03 c1CoveredPart04) (C1Cover.join (a := (307623/256000)) (b := (30813/25600)) (c := (154403/128000)) (by norm_num) (by norm_num) c1CoveredPart05 c1CoveredPart06))) (C1Cover.join (a := (154403/128000)) (b := (38981/32000)) (c := (617/500)) (by norm_num) (by norm_num) (C1Cover.join (a := (154403/128000)) (b := (15491/12800)) (c := (38981/32000)) (by norm_num) (by norm_num) c1CoveredPart07 (C1Cover.join (a := (15491/12800)) (b := (155417/128000)) (c := (38981/32000)) (by norm_num) (by norm_num) c1CoveredPart08 c1CoveredPart09)) (C1Cover.join (a := (38981/32000)) (b := (78469/64000)) (c := (617/500)) (by norm_num) (by norm_num) (C1Cover.join (a := (38981/32000)) (b := (156431/128000)) (c := (78469/64000)) (by norm_num) (by norm_num) c1CoveredPart10 c1CoveredPart11) (C1Cover.join (a := (78469/64000)) (b := (31489/25600)) (c := (617/500)) (by norm_num) (by norm_num) c1CoveredPart12 c1CoveredPart13))))

end KiteDynamics
