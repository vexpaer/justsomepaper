module

public import C1ReciprocalParts.Part00
public import C1ReciprocalParts.Part01
public import C1ReciprocalParts.Part02
public import C1ReciprocalParts.Part03
public import C1ReciprocalParts.Part04
public import C1ReciprocalParts.Part05
public import C1ReciprocalParts.Part06
public import C1ReciprocalParts.Part07
public import C1ReciprocalParts.Part08
public import C1ReciprocalParts.Part09
public import C1ReciprocalParts.Part10
public import C1ReciprocalParts.Part11
public import C1ReciprocalParts.Part12
public import C1ReciprocalParts.Part13
public import C1ReciprocalParts.Part14
public import C1ReciprocalParts.Part15
public import C1ReciprocalParts.Part16
public import C1ReciprocalParts.Part17
public import C1ReciprocalParts.Part18
public import C1ReciprocalParts.Part19
public import C1ReciprocalParts.Part20
public import C1ReciprocalParts.Part21
public import C1ReciprocalParts.Part22
public import C1ReciprocalParts.Part23
public import C1ReciprocalParts.Part24
public import C1ReciprocalParts.Part25
public import C1ReciprocalParts.Part26
public import C1ReciprocalParts.Part27

@[expose] public section

namespace KiteDynamics.C1ReciprocalCert

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem fullCover : Cover (0) (527/1000) :=
  (Cover.join (b := (527/2000)) (by norm_num) (by norm_num)
    (Cover.join (b := (527/4000)) (by norm_num) (by norm_num)
    reciprocalPart00
    reciprocalPart01)
    (Cover.join (b := (1581/4000)) (by norm_num) (by norm_num)
    (Cover.join (b := (527/1600)) (by norm_num) (by norm_num)
    (Cover.join (b := (4743/16000)) (by norm_num) (by norm_num)
    (Cover.join (b := (8959/32000)) (by norm_num) (by norm_num)
    (Cover.join (b := (17391/64000)) (by norm_num) (by norm_num)
    reciprocalPart02
    (Cover.join (b := (35309/128000)) (by norm_num) (by norm_num)
    reciprocalPart03
    reciprocalPart04))
    (Cover.join (b := (3689/12800)) (by norm_num) (by norm_num)
    reciprocalPart05
    reciprocalPart06))
    (Cover.join (b := (10013/32000)) (by norm_num) (by norm_num)
    reciprocalPart07
    reciprocalPart08))
    (Cover.join (b := (5797/16000)) (by norm_num) (by norm_num)
    reciprocalPart09
    reciprocalPart10))
    (Cover.join (b := (3689/8000)) (by norm_num) (by norm_num)
    (Cover.join (b := (6851/16000)) (by norm_num) (by norm_num)
    reciprocalPart11
    reciprocalPart12)
    (Cover.join (b := (1581/3200)) (by norm_num) (by norm_num)
    (Cover.join (b := (15283/32000)) (by norm_num) (by norm_num)
    reciprocalPart13
    reciprocalPart14)
    (Cover.join (b := (16337/32000)) (by norm_num) (by norm_num)
    (Cover.join (b := (32147/64000)) (by norm_num) (by norm_num)
    reciprocalPart15
    reciprocalPart16)
    (Cover.join (b := (33201/64000)) (by norm_num) (by norm_num)
    (Cover.join (b := (527/1024)) (by norm_num) (by norm_num)
    reciprocalPart17
    reciprocalPart18)
    (Cover.join (b := (66929/128000)) (by norm_num) (by norm_num)
    (Cover.join (b := (133331/256000)) (by norm_num) (by norm_num)
    reciprocalPart19
    reciprocalPart20)
    (Cover.join (b := (26877/51200)) (by norm_num) (by norm_num)
    (Cover.join (b := (268243/512000)) (by norm_num) (by norm_num)
    reciprocalPart21
    reciprocalPart22)
    (Cover.join (b := (269297/512000)) (by norm_num) (by norm_num)
    reciprocalPart23
    (Cover.join (b := (539121/1024000)) (by norm_num) (by norm_num)
    reciprocalPart24
    (Cover.join (b := (1078769/2048000)) (by norm_num) (by norm_num)
    reciprocalPart25
    (Cover.join (b := (431613/819200)) (by norm_num) (by norm_num)
    reciprocalPart26
    reciprocalPart27))))))))))))

end KiteDynamics.C1ReciprocalCert
