import Lean

namespace Snug845PopulationSeed

inductive Choose : List (List Nat) → List Nat → Prop
  | nil : Choose [] []
  | cons {row rows picks d} : d ∈ row → Choose rows picks →
      Choose (row :: rows) (d :: picks)

def Good (j : Nat) : List (List Nat) → Prop
  | [] => True
  | ds :: rest => (∀ d ∈ ds, 3^j ∣ d) ∧ Good (j+1) rest

theorem sum_dvd {i j rows picks} (h : Choose rows picks) (hg : Good j rows)
    (hij : i ≤ j) : 3^i ∣ picks.sum := by
  induction h generalizing j with
  | nil => simp
  | @cons row rows picks d hd hs ih =>
    exact Nat.dvd_add
      (Nat.dvd_trans (Nat.pow_dvd_pow _ hij) (hg.1 d hd))
      (ih hg.2 (by omega))

def accepts (r j u : Nat) : List (List Nat) → Bool
  | [] => decide (u % 3^j = r % 3^j)
  | ds :: rest => ds.any fun d =>
    decide ((u+d) % 3^(j+1) = r % 3^(j+1)) && accepts r (j+1) (u+d) rest

theorem accepts_of_choice {r j u rows picks} (h : Choose rows picks)
    (hg : Good j rows) (hm : (u+picks.sum) % 3^(j+rows.length) =
         r % 3^(j+rows.length)) : accepts r j u rows = true := by
  induction h generalizing j u with
  | nil => simpa [accepts] using hm
  | @cons row rows picks d hd hs ih =>
    have he : (u + d + picks.sum) % 3^(j+1+rows.length) =
        r % 3^(j+1+rows.length) := by
      simpa [List.sum_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hm
    have hred := congrArg (fun y : Nat => y % 3^(j+1)) he
    simp only [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 3 (show j+1 ≤ j+1+rows.length by omega))] at hred
    have hz : picks.sum % 3^(j+1) = 0 :=
      Nat.mod_eq_zero_of_dvd (sum_dvd hs hg.2 (by omega))
    have hp : (u+d) % 3^(j+1) = r % 3^(j+1) := by
      rw [Nat.add_mod, hz, Nat.add_zero, Nat.mod_mod] at hred
      exact hred
    apply List.any_eq_true.mpr
    exact ⟨d, hd, by simp [hp, ih hg.2 he]⟩

def sums : List Nat → List Nat
  | [] => [0]
  | w::ws => let as := sums ws; as ++ as.map (w+·)

theorem sum_mem {ws as : List Nat} (h : as.Sublist ws) : as.sum ∈ sums ws := by
  induction h with
  | slnil => simp [sums]
  | cons w _ ih => exact List.mem_append_left _ ih
  | cons_cons w _ ih =>
    exact List.mem_append_right _ (List.mem_map.mpr ⟨_, ih, rfl⟩)

def termRows (ab : Nat × Nat) : List (List Nat) :=
  (List.range 14).map fun j =>
    ((List.range 34).map fun i => 2^i * 3^j).filter fun w =>
        2^32 * ab.1 ≤ ab.2 * w && 16384 * ab.2 * w < 59049 * 2^32 * ab.1

def digits (ab : Nat × Nat) : List (List Nat) := (termRows ab).map sums

def goodB (j : Nat) : List (List Nat) → Bool
  | [] => true
  | ds :: rest => ds.all (fun d => d % 3^j == 0) && goodB (j+1) rest

theorem good_of_check {j rows} (h : goodB j rows = true) : Good j rows := by
  induction rows generalizing j with
  | nil => trivial
  | cons ds rest ih =>
    have hh : (ds.all (fun d => d % 3^j == 0) = true) ∧ goodB (j+1) rest = true := by
      cases hd : ds.all (fun d => d % 3^j == 0) <;>
        cases hr : goodB (j+1) rest <;> simp [goodB, hd, hr] at h ⊢
    exact ⟨fun d hd => Nat.dvd_of_mod_eq_zero (by
       simpa using List.all_eq_true.mp hh.1 d hd), ih hh.2⟩

def normalizedTarget : Nat := (859430*2^32) % 3^14

def cells : List (Nat × Nat) := [
  (499, 1536),
  (1, 3),
  (1055729, 3145728),
  (177147, 524288),
  (263357891, 764411904),
  (256, 729),
  (1055729, 2985984),
  (729, 2048),
  (1497, 4096),
  (3, 8),
  (3167187, 8388608),
  (1594323, 4194304),
  (263357891, 679477248),
  (32, 81),
  (1055729, 2654208),
  (6561, 16384),
  (263357891, 644972544),
  (8192, 19683),
  (1055729, 2519424),
  (27, 64),
  (499, 1152),
  (4, 9),
  (1055729, 2359296),
  (59049, 131072),
  (263357891, 573308928),
  (1024, 2187),
  (1055729, 2239488),
  (243, 512),
  (499, 1024),
  (1, 2),
  (1055729, 2097152),
  (531441, 1048576),
  (263357891, 509607936),
  (128, 243),
  (1055729, 1990656),
  (2187, 4096),
  (263357891, 483729408)
]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
theorem checked : cells.all (fun x =>
    goodB 0 (digits x) && !accepts normalizedTarget 0 0 (digits x)) = true := by
  decide

theorem finite_exclusion {x : Nat × Nat} (hx : x ∈ cells) {picks : List Nat}
    (hp : Choose (digits x) picks)
    (hm : picks.sum % 3^14 = normalizedTarget) : False := by
  have check : goodB 0 (digits x) = true ∧ accepts normalizedTarget 0 0 (digits x) = false := by
    simpa using List.all_eq_true.mp checked x hx
  have hlen : (digits x).length = 14 := by simp [digits, termRows]
  have htg : normalizedTarget % 3^14 = normalizedTarget := by
    simp [normalizedTarget]
  have han : accepts normalizedTarget 0 0 (digits x) = true :=
    accepts_of_choice hp (good_of_check check.1) (by simpa [hlen, htg] using hm)
  simp [han] at check

inductive Take : List (List Nat) → List (List Nat) → Prop
  | nil : Take [] []
  | cons {row rows chosen choices} : chosen.Sublist row → Take rows choices →
      Take (row :: rows) (chosen :: choices)

theorem choose_of_take {rows choices} (h : Take rows choices) :
    Choose (rows.map sums) (choices.map List.sum) := by
  induction h with
  | nil => exact Choose.nil
  | cons hsub _ ih => exact Choose.cons (sum_mem hsub) ih

theorem finite_subset_exclusion {x : Nat × Nat} (hx : x ∈ cells)
    {choices : List (List Nat)} (h : Take (termRows x) choices)
    (hm : (choices.map List.sum).sum % 3^14 = normalizedTarget) : False :=
  finite_exclusion hx (choose_of_take h) hm


def strongRows (ab : Nat × Nat) : List (List Nat) :=
  (List.range 31).map fun j =>
    ((List.range 53).map fun i => 2^i * 3^j).filter fun w =>
        2^52 * ab.1 ≤ ab.2 * w && w < 2^53 && 100 * ab.2 * w ≤ 371 * 2^52 * ab.1

def strongDigits (ab : Nat × Nat) : List (List Nat) := (strongRows ab).map sums
def strongTarget : Nat := (305980924526120*2^52) % 3^31
def strongCells : List (Nat × Nat) := [
  (85514049, 268435456),
  (43046721, 134217728),
  (32094647091, 99589554176),
  (492075, 1519616),
  (16941074129507331, 52213608179826688),
  (22876792454961, 70368744177664),
  (17056411344688131, 52213608179826688),
  (261508830075, 796716433408),
  (530704245627, 1593432866816),
  (177147, 524288),
  (132076737, 389021696),
  (2025, 5936),
  (69716354442417, 203959406952448),
  (94143178827, 274877906944),
  (70190993188017, 203959406952448),
  (1076168025, 3112173568),
  (1136141792865225, 3263350511239168),
  (571919811374025, 1631675255619584),
  (1152726091328457, 3263350511239168),
  (729, 2048),
  (769626441, 2147483648),
  (387420489, 1073741824),
  (288851823819, 796716433408),
  (4428675, 12156928),
  (152469667165565979, 417708865438613504),
  (205891132094649, 562949953421312),
  (153507702102193179, 417708865438613504),
  (2353579470675, 6373731467264),
  (4743728770899, 12747462934528),
  (3, 8),
  (3167187, 8388608),
  (1594323, 4194304),
  (1188690633, 3112173568),
  (18225, 47488),
  (627447189981753, 1631675255619584),
  (847288609443, 2199023255552),
  (631718938692153, 1631675255619584),
  (9685512225, 24897388544),
  (10225276135787025, 26106804089913344),
  (5147278302366225, 13053402044956672),
  (10374534821956113, 26106804089913344),
  (6561, 16384),
  (4891731, 12156928),
  (150, 371),
  (2582087201571, 6373731467264),
  (3486784401, 8589934592),
  (2599666414371, 6373731467264),
  (39858075, 97255424),
  (42079325661675, 101979703476224),
  (21182215236075, 50989851738112),
  (42693558938091, 101979703476224),
  (27, 64),
  (28504683, 67108864),
  (14348907, 33554432),
  (10698215697, 24897388544),
  (164025, 379904),
  (5647024709835777, 13053402044956672),
  (7625597484987, 17592186044416),
  (5685470448229377, 13053402044956672),
  (87169610025, 199179108352),
  (176901415209, 398358216704),
  (59049, 131072),
  (44025579, 97255424),
  (675, 1484),
  (23238784814139, 50989851738112),
  (31381059609, 68719476736),
  (23396997729339, 50989851738112),
  (358722675, 778043392),
  (378713930955075, 815837627809792),
  (190639937124675, 407918813904896),
  (384242030442819, 815837627809792),
  (243, 512),
  (256542147, 536870912),
  (129140163, 268435456),
  (96283941273, 199179108352),
  (1476225, 3039232),
  (50823222388521993, 104427216359653376),
  (68630377364883, 140737488355328),
  (51169234034064393, 104427216359653376),
  (784526490225, 1593432866816),
  (1581242923633, 3186865733632),
  (1, 2),
  (1055729, 2097152),
  (531441, 1048576),
  (396230211, 778043392),
  (6075, 11872),
  (209149063327251, 407918813904896),
  (282429536481, 549755813888),
  (210572979564051, 407918813904896),
  (3228504075, 6224347136),
  (3408425378595675, 6526701022478336),
  (1715759434122075, 3263350511239168),
  (3458178273985371, 6526701022478336),
  (2187, 4096),
  (2308879323, 4294967296),
  (1162261467, 2147483648),
  (11716887367, 21474836480)
]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
theorem checkedStrong : strongCells.all (fun x =>
    goodB 0 (strongDigits x) && !accepts strongTarget 0 0 (strongDigits x)) = true := by
  decide

theorem strong_subset_exclusion {x : Nat × Nat} (hx : x ∈ strongCells)
    {choices : List (List Nat)} (h : Take (strongRows x) choices)
    (hm : (choices.map List.sum).sum % 3^31 = strongTarget) : False := by
  have check : goodB 0 (strongDigits x) = true ∧
      accepts strongTarget 0 0 (strongDigits x) = false := by
    simpa using List.all_eq_true.mp checkedStrong x hx
  have hlen : (strongDigits x).length = 31 := by simp [strongDigits, strongRows]
  have htg : strongTarget % 3^31 = strongTarget := by simp [strongTarget]
  have han : accepts strongTarget 0 0 (strongDigits x) = true :=
    accepts_of_choice (choose_of_take h) (good_of_check check.1) (by simpa [hlen, htg] using hm)
  simp [han] at check

#print axioms strong_subset_exclusion
#print axioms finite_subset_exclusion
end Snug845PopulationSeed
