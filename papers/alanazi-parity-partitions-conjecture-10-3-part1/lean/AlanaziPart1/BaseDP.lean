import AlanaziPart1.Basic
import AlanaziPart1.Transfer
import AlanaziPart1.Euler

namespace AlanaziPart1

/-!
# Verified Finite-Range Certificate & DP Bounds (Balanced Binary Tree Kernel Evaluation)

All finite-range inequalities are certified in the Lean 4 kernel using `decide`
(zero `native_decide`, zero `sorry`, zero external axioms, default `maxRecDepth`).
Using depth-9 balanced binary trees (`NatTree`) and divide-and-conquer range sums/checks
(`sumRange`, `checkRange`), kernel reduction runs in O(log N) recursion depth.
-/

/-- Balanced binary search tree mapping `Nat` to `Nat` in O(log N) kernel depth. -/
inductive NatTree where
  | leaf (v : Nat) : NatTree
  | node (mid : Nat) (l r : NatTree) : NatTree

def NatTree.get : NatTree → Nat → Nat
  | .leaf v, _ => v
  | .node mid l r, k => match Nat.blt k mid with | true => l.get k | false => r.get k

/-- Structurally recursive divide-and-conquer sum `f lo + ... + f hi` with depth ≤ `fuel`. -/
def sumRangeFuel (fuel lo hi : Nat) (f : Nat → Nat) : Nat :=
  match Nat.blt hi lo with
  | true => 0
  | false =>
    match Nat.beq lo hi with
    | true => f lo
    | false =>
      match fuel with
      | 0 => 0
      | fuel' + 1 =>
        let mid := (lo + hi) / 2
        sumRangeFuel fuel' lo mid f + sumRangeFuel fuel' (mid + 1) hi f

def sumRange (lo hi : Nat) (f : Nat → Nat) : Nat :=
  sumRangeFuel 10 lo hi f

theorem nat_blt_false {a b : Nat} (h : ¬ a < b) : Nat.blt a b = false := by
  cases hb : Nat.blt a b with
  | false => rfl
  | true => exact absurd (Nat.blt_eq.mp hb) h

theorem nat_beq_false {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true hb) h

theorem sumRangeFuel_eq_sum1To_diff (f : Nat → Nat) :
    ∀ fuel lo hi, 1 ≤ lo → lo ≤ hi → hi - lo < 2 ^ fuel →
      sumRangeFuel fuel lo hi f + sum1To (lo - 1) f = sum1To hi f := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi hlo hle hlt
    have hpow : 2 ^ 0 = 1 := rfl
    have heq : lo = hi := by omega
    subst heq
    unfold sumRangeFuel
    rw [nat_blt_false (by omega), Nat.beq_refl]
    cases lo with
    | zero => omega
    | succ lo' => simp [sum1To]; omega
  | succ fuel' ih =>
    intro lo hi hlo hle hlt
    unfold sumRangeFuel
    rw [nat_blt_false (by omega)]
    by_cases heq : lo = hi
    · subst heq
      rw [Nat.beq_refl]
      cases lo with
      | zero => omega
      | succ lo' => simp [sum1To]; omega
    · rw [nat_beq_false heq]; simp only
      have hpow : 2 ^ (fuel' + 1) = 2 ^ fuel' * 2 := Nat.pow_succ 2 fuel'
      have hleft := ih lo ((lo + hi) / 2) hlo (by omega) (by omega)
      have hright := ih ((lo + hi) / 2 + 1) hi (by omega) (by omega) (by omega)
      have hmid : (lo + hi) / 2 + 1 - 1 = (lo + hi) / 2 := by omega
      rw [hmid] at hright
      omega

theorem sumRange_1_eq_sum1To (n : Nat) (hn : n ≤ 1024) (f : Nat → Nat) :
    sumRange 1 n f = sum1To n f := by
  cases n with
  | zero => rfl
  | succ k =>
    unfold sumRange
    have h := sumRangeFuel_eq_sum1To_diff f 10 1 (k + 1) (Nat.le_refl 1) (Nat.succ_pos k) (by omega)
    simp only [Nat.sub_self, sum1To, Nat.add_zero] at h
    exact h

/-- Structurally recursive divide-and-conquer boolean check on `[lo, hi]` with depth ≤ `fuel`. -/
def checkRangeFuel (fuel lo hi : Nat) (P : Nat → Bool) : Bool :=
  match Nat.blt hi lo with
  | true => true
  | false =>
    match Nat.beq lo hi with
    | true => P lo
    | false =>
      match fuel with
      | 0 => false
      | fuel' + 1 =>
        let mid := (lo + hi) / 2
        match checkRangeFuel fuel' lo mid P with
        | true => checkRangeFuel fuel' (mid + 1) hi P
        | false => false

def checkRange (lo hi : Nat) (P : Nat → Bool) : Bool :=
  checkRangeFuel 10 lo hi P

theorem checkRangeFuel_sound (P : Nat → Bool) :
    ∀ fuel lo hi, checkRangeFuel fuel lo hi P = true →
      ∀ k, lo ≤ k → k ≤ hi → P k = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi h k hk1 hk2
    unfold checkRangeFuel at h
    rw [nat_blt_false (by omega)] at h
    by_cases heq : lo = hi
    · subst heq; rw [Nat.beq_refl] at h
      have : k = lo := by omega
      subst this; exact h
    · rw [nat_beq_false heq] at h; simp only at h
      exact absurd h (by decide)
  | succ fuel' ih =>
    intro lo hi h k hk1 hk2
    unfold checkRangeFuel at h
    rw [nat_blt_false (by omega)] at h
    by_cases heq : lo = hi
    · subst heq; rw [Nat.beq_refl] at h
      have : k = lo := by omega
      subst this; exact h
    · rw [nat_beq_false heq] at h
      simp only at h
      cases hL : checkRangeFuel fuel' lo ((lo + hi) / 2) P with
      | false => rw [hL] at h; simp only at h; exact absurd h (by decide)
      | true =>
        rw [hL] at h
        by_cases hkm : k ≤ (lo + hi) / 2
        · exact ih lo ((lo + hi) / 2) hL k hk1 hkm
        · exact ih ((lo + hi) / 2 + 1) hi h k (by omega) hk2

theorem checkRange_sound {lo hi : Nat} {P : Nat → Bool}
    (h : checkRange lo hi P = true) :
    ∀ k, lo ≤ k → k ≤ hi → P k = true :=
  checkRangeFuel_sound P 10 lo hi h

def sigGe2Fast (d : Nat) : Nat :=
  sumRange 1 d (fun j => match Nat.ble 2 j with | true => (match Nat.beq (d % j) 0 with | true => j | false => 0) | false => 0)

theorem sigGe2Fast_eq (d : Nat) (hd : d ≤ 1024) : sigGe2Fast d = sigGe2 d := by
  unfold sigGe2Fast sigGe2
  rw [sumRange_1_eq_sum1To d hd]
  apply sum1To_congr
  intro j _ _
  cases hb1 : Nat.ble 2 j with
  | false =>
    have h1 : ¬ (2 ≤ j) := by intro h; have := Nat.ble_eq.mpr h; rw [hb1] at this; exact absurd this (by decide)
    simp [h1]
  | true =>
    have h1 : 2 ≤ j := Nat.ble_eq.mp hb1
    cases hb2 : Nat.beq (d % j) 0 with
    | false =>
      have h2 : d % j ≠ 0 := by intro h; have := Nat.beq_eq.mpr h; rw [hb2] at this; exact absurd this (by decide)
      simp [h1, h2]
    | true =>
      have h2 : d % j = 0 := Nat.beq_eq.mp hb2
      simp [h1, h2]

/-! ### Section 1: Certified `sigGe2` and `partGe2Count` Trees for `0..319` -/

def sigTree : NatTree :=
  (.node 160 (.node 80 (.node 40 (.node 20 (.node 10 (.node 5 (.node 2 (.node 1 (.leaf 0) (.leaf 0)) (.node 3 (.leaf 2) (.node 4 (.leaf 3) (.leaf 6)))) (.node 7 (.node 6 (.leaf 5) (.leaf 11)) (.node 8 (.leaf 7) (.node 9 (.leaf 14) (.leaf 12))))) (.node 15 (.node 12 (.node 11 (.leaf 17) (.leaf 11)) (.node 13 (.leaf 27) (.node 14 (.leaf 13) (.leaf 23)))) (.node 17 (.node 16 (.leaf 23) (.leaf 30)) (.node 18 (.leaf 17) (.node 19 (.leaf 38) (.leaf 19)))))) (.node 30 (.node 25 (.node 22 (.node 21 (.leaf 41) (.leaf 31)) (.node 23 (.leaf 35) (.node 24 (.leaf 23) (.leaf 59)))) (.node 27 (.node 26 (.leaf 30) (.leaf 41)) (.node 28 (.leaf 39) (.node 29 (.leaf 55) (.leaf 29))))) (.node 35 (.node 32 (.node 31 (.leaf 71) (.leaf 31)) (.node 33 (.leaf 62) (.node 34 (.leaf 47) (.leaf 53)))) (.node 37 (.node 36 (.leaf 47) (.leaf 90)) (.node 38 (.leaf 37) (.node 39 (.leaf 59) (.leaf 55))))))) (.node 60 (.node 50 (.node 45 (.node 42 (.node 41 (.leaf 89) (.leaf 41)) (.node 43 (.leaf 95) (.node 44 (.leaf 43) (.leaf 83)))) (.node 47 (.node 46 (.leaf 77) (.leaf 71)) (.node 48 (.leaf 47) (.node 49 (.leaf 123) (.leaf 56))))) (.node 55 (.node 52 (.node 51 (.leaf 92) (.leaf 71)) (.node 53 (.leaf 97) (.node 54 (.leaf 53) (.leaf 119)))) (.node 57 (.node 56 (.leaf 71) (.leaf 119)) (.node 58 (.leaf 79) (.node 59 (.leaf 89) (.leaf 59)))))) (.node 70 (.node 65 (.node 62 (.node 61 (.leaf 167) (.leaf 61)) (.node 63 (.leaf 95) (.node 64 (.leaf 103) (.leaf 126)))) (.node 67 (.node 66 (.leaf 83) (.leaf 143)) (.node 68 (.leaf 67) (.node 69 (.leaf 125) (.leaf 95))))) (.node 75 (.node 72 (.node 71 (.leaf 143) (.leaf 71)) (.node 73 (.leaf 194) (.node 74 (.leaf 73) (.leaf 113)))) (.node 77 (.node 76 (.leaf 123) (.leaf 139)) (.node 78 (.leaf 95) (.node 79 (.leaf 167) (.leaf 79)))))))) (.node 120 (.node 100 (.node 90 (.node 85 (.node 82 (.node 81 (.leaf 185) (.leaf 120)) (.node 83 (.leaf 125) (.node 84 (.leaf 83) (.leaf 223)))) (.node 87 (.node 86 (.leaf 107) (.leaf 131)) (.node 88 (.leaf 119) (.node 89 (.leaf 179) (.leaf 89))))) (.node 95 (.node 92 (.node 91 (.leaf 233) (.leaf 111)) (.node 93 (.leaf 167) (.node 94 (.leaf 127) (.leaf 143)))) (.node 97 (.node 96 (.leaf 119) (.leaf 251)) (.node 98 (.leaf 97) (.node 99 (.leaf 170) (.leaf 155)))))) (.node 110 (.node 105 (.node 102 (.node 101 (.leaf 216) (.leaf 101)) (.node 103 (.leaf 215) (.node 104 (.leaf 103) (.leaf 209)))) (.node 107 (.node 106 (.leaf 191) (.leaf 161)) (.node 108 (.leaf 107) (.node 109 (.leaf 279) (.leaf 109))))) (.node 115 (.node 112 (.node 111 (.leaf 215) (.leaf 151)) (.node 113 (.leaf 247) (.node 114 (.leaf 113) (.leaf 239)))) (.node 117 (.node 116 (.leaf 143) (.leaf 209)) (.node 118 (.leaf 181) (.node 119 (.leaf 179) (.leaf 143))))))) (.node 140 (.node 130 (.node 125 (.node 122 (.node 121 (.leaf 359) (.leaf 132)) (.node 123 (.leaf 185) (.node 124 (.leaf 167) (.leaf 223)))) (.node 127 (.node 126 (.leaf 155) (.leaf 311)) (.node 128 (.leaf 127) (.node 129 (.leaf 254) (.leaf 175))))) (.node 135 (.node 132 (.node 131 (.leaf 251) (.leaf 131)) (.node 133 (.leaf 335) (.node 134 (.leaf 159) (.leaf 203)))) (.node 137 (.node 136 (.leaf 239) (.leaf 269)) (.node 138 (.leaf 137) (.node 139 (.leaf 287) (.leaf 139)))))) (.node 150 (.node 145 (.node 142 (.node 141 (.leaf 335) (.leaf 191)) (.node 143 (.leaf 215) (.node 144 (.leaf 167) (.leaf 402)))) (.node 147 (.node 146 (.leaf 179) (.leaf 221)) (.node 148 (.leaf 227) (.node 149 (.leaf 265) (.leaf 149))))) (.node 155 (.node 152 (.node 151 (.leaf 371) (.leaf 151)) (.node 153 (.leaf 299) (.node 154 (.leaf 233) (.leaf 287)))) (.node 157 (.node 156 (.leaf 191) (.leaf 391)) (.node 158 (.leaf 157) (.node 159 (.leaf 239) (.leaf 215))))))))) (.node 240 (.node 200 (.node 180 (.node 170 (.node 165 (.node 162 (.node 161 (.leaf 377) (.leaf 191)) (.node 163 (.leaf 362) (.node 164 (.leaf 163) (.leaf 293)))) (.node 167 (.node 166 (.leaf 287) (.leaf 251)) (.node 168 (.leaf 167) (.node 169 (.leaf 479) (.leaf 182))))) (.node 175 (.node 172 (.node 171 (.leaf 323) (.leaf 259)) (.node 173 (.leaf 307) (.node 174 (.leaf 173) (.leaf 359)))) (.node 177 (.node 176 (.leaf 247) (.leaf 371)) (.node 178 (.leaf 239) (.node 179 (.leaf 269) (.leaf 179)))))) (.node 190 (.node 185 (.node 182 (.node 181 (.leaf 545) (.leaf 181)) (.node 183 (.leaf 335) (.node 184 (.leaf 247) (.leaf 359)))) (.node 187 (.node 186 (.leaf 227) (.leaf 383)) (.node 188 (.leaf 215) (.node 189 (.leaf 335) (.leaf 319))))) (.node 195 (.node 192 (.node 191 (.leaf 359) (.leaf 191)) (.node 193 (.leaf 507) (.node 194 (.leaf 193) (.leaf 293)))) (.node 197 (.node 196 (.leaf 335) (.leaf 398)) (.node 198 (.leaf 197) (.node 199 (.leaf 467) (.leaf 199))))))) (.node 220 (.node 210 (.node 205 (.node 202 (.node 201 (.leaf 464) (.leaf 271)) (.node 203 (.leaf 305) (.node 204 (.leaf 239) (.leaf 503)))) (.node 207 (.node 206 (.leaf 251) (.leaf 311)) (.node 208 (.leaf 311) (.node 209 (.leaf 433) (.leaf 239))))) (.node 215 (.node 212 (.node 211 (.leaf 575) (.leaf 211)) (.node 213 (.leaf 377) (.node 214 (.leaf 287) (.leaf 323)))) (.node 217 (.node 216 (.leaf 263) (.leaf 599)) (.node 218 (.leaf 255) (.node 219 (.leaf 329) (.leaf 295)))))) (.node 230 (.node 225 (.node 222 (.node 221 (.leaf 503) (.leaf 251)) (.node 223 (.leaf 455) (.node 224 (.leaf 223) (.leaf 503)))) (.node 227 (.node 226 (.leaf 402) (.leaf 341)) (.node 228 (.leaf 227) (.node 229 (.leaf 559) (.leaf 229))))) (.node 235 (.node 232 (.node 231 (.leaf 431) (.leaf 383)) (.node 233 (.leaf 449) (.node 234 (.leaf 233) (.leaf 545)))) (.node 237 (.node 236 (.leaf 287) (.leaf 419)) (.node 238 (.leaf 319) (.node 239 (.leaf 431) (.leaf 239)))))))) (.node 280 (.node 260 (.node 250 (.node 245 (.node 242 (.node 241 (.leaf 743) (.leaf 241)) (.node 243 (.leaf 398) (.node 244 (.leaf 363) (.leaf 433)))) (.node 247 (.node 246 (.leaf 341) (.leaf 503)) (.node 248 (.leaf 279) (.node 249 (.leaf 479) (.leaf 335))))) (.node 255 (.node 252 (.node 251 (.leaf 467) (.leaf 251)) (.node 253 (.leaf 727) (.node 254 (.leaf 287) (.leaf 383)))) (.node 257 (.node 256 (.leaf 431) (.leaf 510)) (.node 258 (.leaf 257) (.node 259 (.leaf 527) (.leaf 303)))))) (.node 270 (.node 265 (.node 262 (.node 261 (.leaf 587) (.leaf 389)) (.node 263 (.leaf 395) (.node 264 (.leaf 263) (.leaf 719)))) (.node 267 (.node 266 (.leaf 323) (.leaf 479)) (.node 268 (.leaf 359) (.node 269 (.leaf 475) (.leaf 269))))) (.node 275 (.node 272 (.node 271 (.leaf 719) (.leaf 271)) (.node 273 (.leaf 557) (.node 274 (.leaf 447) (.leaf 413)))) (.node 277 (.node 276 (.leaf 371) (.leaf 671)) (.node 278 (.leaf 277) (.node 279 (.leaf 419) (.leaf 415))))))) (.node 300 (.node 290 (.node 285 (.node 282 (.node 281 (.leaf 719) (.leaf 281)) (.node 283 (.leaf 575) (.node 284 (.leaf 283) (.leaf 503)))) (.node 287 (.node 286 (.leaf 479) (.leaf 503)) (.node 288 (.leaf 335) (.node 289 (.leaf 818) (.leaf 306))))) (.node 295 (.node 292 (.node 291 (.leaf 539) (.leaf 391)) (.node 293 (.leaf 517) (.node 294 (.leaf 293) (.leaf 683)))) (.node 297 (.node 296 (.leaf 359) (.leaf 569)) (.node 298 (.leaf 479) (.node 299 (.leaf 449) (.leaf 335)))))) (.node 310 (.node 305 (.node 302 (.node 301 (.leaf 867) (.leaf 351)) (.node 303 (.leaf 455) (.node 304 (.leaf 407) (.leaf 619)))) (.node 307 (.node 306 (.leaf 371) (.leaf 701)) (.node 308 (.leaf 307) (.node 309 (.leaf 671) (.leaf 415))))) (.node 315 (.node 312 (.node 311 (.leaf 575) (.leaf 311)) (.node 313 (.leaf 839) (.node 314 (.leaf 313) (.leaf 473)))) (.node 317 (.node 316 (.leaf 623) (.leaf 559)) (.node 318 (.leaf 317) (.node 319 (.leaf 647) (.leaf 359))))))))))

def p2Tree : NatTree :=
  (.node 160 (.node 80 (.node 40 (.node 20 (.node 10 (.node 5 (.node 2 (.node 1 (.leaf 1) (.leaf 0)) (.node 3 (.leaf 1) (.node 4 (.leaf 1) (.leaf 2)))) (.node 7 (.node 6 (.leaf 2) (.leaf 4)) (.node 8 (.leaf 4) (.node 9 (.leaf 7) (.leaf 8))))) (.node 15 (.node 12 (.node 11 (.leaf 12) (.leaf 14)) (.node 13 (.leaf 21) (.node 14 (.leaf 24) (.leaf 34)))) (.node 17 (.node 16 (.leaf 41) (.leaf 55)) (.node 18 (.leaf 66) (.node 19 (.leaf 88) (.leaf 105)))))) (.node 30 (.node 25 (.node 22 (.node 21 (.leaf 137) (.leaf 165)) (.node 23 (.leaf 210) (.node 24 (.leaf 253) (.leaf 320)))) (.node 27 (.node 26 (.leaf 383) (.leaf 478)) (.node 28 (.leaf 574) (.node 29 (.leaf 708) (.leaf 847))))) (.node 35 (.node 32 (.node 31 (.leaf 1039) (.leaf 1238)) (.node 33 (.leaf 1507) (.node 34 (.leaf 1794) (.leaf 2167)))) (.node 37 (.node 36 (.leaf 2573) (.leaf 3094)) (.node 38 (.leaf 3660) (.node 39 (.leaf 4378) (.leaf 5170))))))) (.node 60 (.node 50 (.node 45 (.node 42 (.node 41 (.leaf 6153) (.leaf 7245)) (.node 43 (.leaf 8591) (.node 44 (.leaf 10087) (.leaf 11914)))) (.node 47 (.node 46 (.leaf 13959) (.leaf 16424)) (.node 48 (.leaf 19196) (.node 49 (.leaf 22519) (.leaf 26252))))) (.node 55 (.node 52 (.node 51 (.leaf 30701) (.leaf 35717)) (.node 53 (.leaf 41646) (.node 54 (.leaf 48342) (.leaf 56224)))) (.node 57 (.node 56 (.leaf 65121) (.leaf 75547)) (.node 58 (.leaf 87331) (.node 59 (.leaf 101066) (.leaf 116600)))))) (.node 70 (.node 65 (.node 62 (.node 61 (.leaf 134647) (.leaf 155038)) (.node 63 (.leaf 178651) (.node 64 (.leaf 205343) (.leaf 236131)))) (.node 67 (.node 66 (.leaf 270928) (.leaf 310962)) (.node 68 (.leaf 356169) (.node 69 (.leaf 408046) (.leaf 466610))))) (.node 75 (.node 72 (.node 71 (.leaf 533623) (.leaf 609237)) (.node 73 (.leaf 695578) (.node 74 (.leaf 792906) (.leaf 903811)))) (.node 77 (.node 76 (.leaf 1028764) (.leaf 1170827)) (.node 78 (.leaf 1330772) (.node 79 (.leaf 1512301) (.leaf 1716486)))))))) (.node 120 (.node 100 (.node 90 (.node 85 (.node 82 (.node 81 (.leaf 1947826) (.leaf 2207851)) (.node 83 (.leaf 2501928) (.node 84 (.leaf 2832214) (.leaf 3205191)))) (.node 87 (.node 86 (.leaf 3623697) (.leaf 4095605)) (.node 88 (.leaf 4624711) (.node 89 (.leaf 5220436) (.leaf 5887816))))) (.node 95 (.node 92 (.node 91 (.leaf 6638248) (.leaf 7478186)) (.node 93 (.leaf 8421448) (.node 94 (.leaf 9476370) (.leaf 10659543)))) (.node 97 (.node 96 (.leaf 11981699) (.leaf 13462885)) (.node 98 (.leaf 15116626) (.node 99 (.leaf 16967206) (.leaf 19031739)))))) (.node 110 (.node 105 (.node 102 (.node 101 (.leaf 21339417) (.leaf 23911834)) (.node 103 (.leaf 26784253) (.node 104 (.leaf 29983571) (.leaf 33552415)))) (.node 107 (.node 106 (.leaf 37524344) (.leaf 41950627)) (.node 108 (.leaf 46873053) (.node 109 (.leaf 52353455) (.leaf 58443396))))) (.node 115 (.node 112 (.node 111 (.leaf 65217506) (.leaf 72739457)) (.node 113 (.leaf 81098953) (.node 114 (.leaf 90374472) (.leaf 100674037)))) (.node 117 (.node 116 (.leaf 112093786) (.leaf 124763797)) (.node 118 (.leaf 138801828) (.node 119 (.leaf 154364067) (.leaf 171594522))))))) (.node 140 (.node 130 (.node 125 (.node 122 (.node 121 (.leaf 190680895) (.leaf 211798491)) (.node 123 (.leaf 235172861) (.node 124 (.leaf 261017329) (.leaf 289602259)))) (.node 127 (.node 126 (.leaf 321186852) (.leaf 356095340)) (.node 128 (.leaf 394641603) (.node 129 (.leaf 437214305) (.leaf 484193270))))) (.node 135 (.node 132 (.node 131 (.leaf 536043530) (.leaf 593224104)) (.node 133 (.leaf 656291385) (.node 134 (.leaf 725798623) (.leaf 802411183)))) (.node 137 (.node 136 (.leaf 886795381) (.leaf 979745604)) (.node 138 (.leaf 1082063336) (.node 139 (.leaf 1194696815) (.leaf 1318608064)))))) (.node 150 (.node 145 (.node 142 (.node 141 (.leaf 1454928240) (.leaf 1604811073)) (.node 143 (.leaf 1769604112) (.node 144 (.leaf 1950689437) (.leaf 2149671688)))) (.node 147 (.node 146 (.leaf 2368203564) (.leaf 2608194590)) (.node 148 (.leaf 2871619379) (.node 149 (.leaf 3160747519) (.leaf 3477935703))))) (.node 155 (.node 152 (.node 151 (.leaf 3825880113) (.leaf 4207389269)) (.node 153 (.leaf 4625663839) (.node 154 (.leaf 5084047903) (.leaf 5586336956)))) (.node 157 (.node 156 (.leaf 6136508817) (.leaf 6739061662)) (.node 158 (.leaf 7398721010) (.node 159 (.leaf 8120814033) (.leaf 8910949753))))))))) (.node 240 (.node 200 (.node 180 (.node 170 (.node 165 (.node 162 (.node 161 (.leaf 9775430911) (.leaf 10720908961)) (.node 163 (.leaf 11754836210) (.node 164 (.leaf 12885091293) (.leaf 14120479365)))) (.node 167 (.node 166 (.leaf 15470324960) (.leaf 16945022324)) (.node 168 (.leaf 18555597523) (.node 169 (.leaf 20314312649) (.leaf 22234192364))))) (.node 175 (.node 172 (.node 171 (.leaf 24329692015) (.leaf 26616184918)) (.node 173 (.leaf 29110697565) (.node 174 (.leaf 31831360282) (.leaf 34798214855)))) (.node 177 (.node 176 (.leaf 38032623080) (.leaf 41558159460)) (.node 178 (.leaf 45399973905) (.node 179 (.leaf 49585774460) (.leaf 54145147465)))))) (.node 190 (.node 185 (.node 182 (.node 181 (.leaf 59110637816) (.leaf 64517020845)) (.node 183 (.leaf 70402496542) (.node 184 (.leaf 76807909204) (.leaf 83778062903)))) (.node 187 (.node 186 (.leaf 91360893907) (.leaf 99608918036)) (.node 188 (.leaf 108578349895) (.node 189 (.leaf 118330703303) (.leaf 128931854054))))) (.node 195 (.node 192 (.node 191 (.leaf 140453804468) (.leaf 152973696559)) (.node 193 (.leaf 166575755711) (.node 194 (.leaf 181350249106) (.leaf 197395636376)))) (.node 197 (.node 196 (.leaf 214817471128) (.leaf 233730774618)) (.node 198 (.leaf 254258890939) (.node 199 (.leaf 276536105168) (.leaf 300706448427))))))) (.node 220 (.node 210 (.node 205 (.node 202 (.node 201 (.leaf 326926597263) (.leaf 355364629259)) (.node 203 (.leaf 386203227436) (.node 204 (.leaf 419638401890) (.leaf 455883029522)))) (.node 207 (.node 206 (.leaf 495165541765) (.leaf 537733848780)) (.node 208 (.leaf 583853998450) (.node 209 (.leaf 633814519647) (.leaf 687925076238))))) (.node 215 (.node 212 (.node 211 (.leaf 746521272980) (.leaf 809963310412)) (.node 213 (.leaf 878641319492) (.node 214 (.leaf 952974031019) (.leaf 1033414689617)))) (.node 217 (.node 216 (.leaf 1120449773392) (.leaf 1214605549194)) (.node 218 (.leaf 1316446859433) (.node 219 (.leaf 1426584408757) (.leaf 1545673644474)))))) (.node 230 (.node 225 (.node 222 (.node 221 (.leaf 1674422848222) (.leaf 1813592164482)) (.node 223 (.leaf 1964002586262) (.node 224 (.leaf 2126535165504) (.leaf 2302141016135)))) (.node 227 (.node 226 (.leaf 2491840754407) (.leaf 2696735626362)) (.node 228 (.leaf 2918007260051) (.node 229 (.leaf 3156930044792) (.leaf 3414871256893))))) (.node 235 (.node 232 (.node 231 (.leaf 3693304861665) (.leaf 3993812092792)) (.node 233 (.leaf 4318096832235) (.node 234 (.leaf 4667986767382) (.leaf 5045450531946)))) (.node 237 (.node 236 (.leaf 5452599544644) (.leaf 5891707148593)) (.node 238 (.leaf 6365211262359) (.node 239 (.leaf 6875735742946) (.leaf 7426094034768)))))))) (.node 280 (.node 260 (.node 250 (.node 245 (.node 242 (.node 241 (.leaf 8019313019148) (.leaf 8658637830305)) (.node 243 (.leaf 9347558524221) (.node 244 (.leaf 10089816267629) (.leaf 10889433151557)))) (.node 247 (.node 246 (.leaf 11750720031501) (.leaf 12678309863608)) (.node 248 (.leaf 13677167462472) (.node 249 (.leaf 14752626827646) (.leaf 15910403138953))))) (.node 255 (.node 252 (.node 251 (.leaf 17156634544056) (.leaf 18497896803878)) (.node 253 (.leaf 19941250084020) (.node 254 (.leaf 21494256663533) (.leaf 23165033390553)))) (.node 257 (.node 256 (.leaf 24962272942015) (.leaf 26895302622102)) (.node 258 (.leaf 28974109784575) (.node 259 (.leaf 31209407753999) (.leaf 33612666039319)))))) (.node 270 (.node 265 (.node 262 (.node 261 (.leaf 36196184312171) (.leaf 38973128147763)) (.node 263 (.leaf 41957612038559) (.node 264 (.leaf 45164741562447) (.leaf 48610706550555)))) (.node 267 (.node 266 (.leaf 52312830630202) (.leaf 56289675871795)) (.node 268 (.leaf 60561100804647) (.node 269 (.leaf 65148377949546) (.leaf 70074261628265))))) (.node 275 (.node 272 (.node 271 (.leaf 75363119986492) (.leaf 81041014007489)) (.node 273 (.leaf 87135845905727) (.node 274 (.leaf 93677450971882) (.leaf 100697764357235)))) (.node 277 (.node 276 (.leaf 108230927677725) (.leaf 116313476485996)) (.node 278 (.leaf 124984463720098) (.node 279 (.leaf 134285670534315) (.leaf 144261748983491))))))) (.node 300 (.node 290 (.node 285 (.node 282 (.node 281 (.leaf 154960459107441) (.leaf 166432833655195)) (.node 283 (.leaf 178733444707987) (.node 284 (.leaf 191920593501837) (.leaf 206056610382020)))) (.node 287 (.node 286 (.leaf 221208073219442) (.leaf 237446144837776)) (.node 288 (.leaf 254846824084280) (.node 289 (.leaf 273491325418369) (.leaf 293466367097673))))) (.node 295 (.node 292 (.node 291 (.leaf 314864598313791) (.leaf 337784929571198)) (.node 293 (.leaf 362333013281588) (.node 294 (.leaf 388621622196933) (.leaf 416771190144910)))) (.node 297 (.node 296 (.leaf 446910244983573) (.leaf 479176017116743)) (.node 298 (.leaf 513714934314753) (.node 299 (.leaf 550683306432456) (.leaf 590247890521985)))))) (.node 310 (.node 305 (.node 302 (.node 301 (.leaf 632586661258577) (.leaf 677889455679899)) (.node 303 (.leaf 726358840145338) (.node 304 (.leaf 778210845273265) (.leaf 833675941407361)))) (.node 307 (.node 306 (.leaf 892999875828239) (.leaf 956444770222301)) (.node 308 (.leaf 1024290073577189) (.node 309 (.leaf 1096833796972469) (.leaf 1174393597317632))))) (.node 315 (.node 312 (.node 311 (.leaf 1257308166453069) (.leaf 1345938462976581)) (.node 313 (.leaf 1440669274775946) (.node 314 (.leaf 1541910618134446) (.leaf 1650099495343153)))) (.node 317 (.node 316 (.leaf 1765701482735836) (.leaf 1889212707429677)) (.node 318 (.leaf 2021161648846961) (.node 319 (.leaf 2162111361623690) (.leaf 2312661517974176))))))))))

def pTree : NatTree :=
  (.node 160 (.node 80 (.node 40 (.node 20 (.node 10 (.node 5 (.node 2 (.node 1 (.leaf 1) (.leaf 1)) (.node 3 (.leaf 2) (.node 4 (.leaf 3) (.leaf 5)))) (.node 7 (.node 6 (.leaf 7) (.leaf 11)) (.node 8 (.leaf 15) (.node 9 (.leaf 22) (.leaf 30))))) (.node 15 (.node 12 (.node 11 (.leaf 42) (.leaf 56)) (.node 13 (.leaf 77) (.node 14 (.leaf 101) (.leaf 135)))) (.node 17 (.node 16 (.leaf 176) (.leaf 231)) (.node 18 (.leaf 297) (.node 19 (.leaf 385) (.leaf 490)))))) (.node 30 (.node 25 (.node 22 (.node 21 (.leaf 627) (.leaf 792)) (.node 23 (.leaf 1002) (.node 24 (.leaf 1255) (.leaf 1575)))) (.node 27 (.node 26 (.leaf 1958) (.leaf 2436)) (.node 28 (.leaf 3010) (.node 29 (.leaf 3718) (.leaf 4565))))) (.node 35 (.node 32 (.node 31 (.leaf 5604) (.leaf 6842)) (.node 33 (.leaf 8349) (.node 34 (.leaf 10143) (.leaf 12310)))) (.node 37 (.node 36 (.leaf 14883) (.leaf 17977)) (.node 38 (.leaf 21637) (.node 39 (.leaf 26015) (.leaf 31185))))))) (.node 60 (.node 50 (.node 45 (.node 42 (.node 41 (.leaf 37338) (.leaf 44583)) (.node 43 (.leaf 53174) (.node 44 (.leaf 63261) (.leaf 75175)))) (.node 47 (.node 46 (.leaf 89134) (.leaf 105558)) (.node 48 (.leaf 124754) (.node 49 (.leaf 147273) (.leaf 173525))))) (.node 55 (.node 52 (.node 51 (.leaf 204226) (.leaf 239943)) (.node 53 (.leaf 281589) (.node 54 (.leaf 329931) (.leaf 386155)))) (.node 57 (.node 56 (.leaf 451276) (.leaf 526823)) (.node 58 (.leaf 614154) (.node 59 (.leaf 715220) (.leaf 831820)))))) (.node 70 (.node 65 (.node 62 (.node 61 (.leaf 966467) (.leaf 1121505)) (.node 63 (.leaf 1300156) (.node 64 (.leaf 1505499) (.leaf 1741630)))) (.node 67 (.node 66 (.leaf 2012558) (.leaf 2323520)) (.node 68 (.leaf 2679689) (.node 69 (.leaf 3087735) (.leaf 3554345))))) (.node 75 (.node 72 (.node 71 (.leaf 4087968) (.leaf 4697205)) (.node 73 (.leaf 5392783) (.node 74 (.leaf 6185689) (.leaf 7089500)))) (.node 77 (.node 76 (.leaf 8118264) (.leaf 9289091)) (.node 78 (.leaf 10619863) (.node 79 (.leaf 12132164) (.leaf 13848650)))))))) (.node 120 (.node 100 (.node 90 (.node 85 (.node 82 (.node 81 (.leaf 15796476) (.leaf 18004327)) (.node 83 (.leaf 20506255) (.node 84 (.leaf 23338469) (.leaf 26543660)))) (.node 87 (.node 86 (.leaf 30167357) (.leaf 34262962)) (.node 88 (.leaf 38887673) (.node 89 (.leaf 44108109) (.leaf 49995925))))) (.node 95 (.node 92 (.node 91 (.leaf 56634173) (.leaf 64112359)) (.node 93 (.leaf 72533807) (.node 94 (.leaf 82010177) (.leaf 92669720)))) (.node 97 (.node 96 (.leaf 104651419) (.leaf 118114304)) (.node 98 (.leaf 133230930) (.node 99 (.leaf 150198136) (.leaf 169229875)))))) (.node 110 (.node 105 (.node 102 (.node 101 (.leaf 190569292) (.leaf 214481126)) (.node 103 (.leaf 241265379) (.node 104 (.leaf 271248950) (.leaf 304801365)))) (.node 107 (.node 106 (.leaf 342325709) (.leaf 384276336)) (.node 108 (.leaf 431149389) (.node 109 (.leaf 483502844) (.leaf 541946240))))) (.node 115 (.node 112 (.node 111 (.leaf 607163746) (.leaf 679903203)) (.node 113 (.leaf 761002156) (.node 114 (.leaf 851376628) (.leaf 952050665)))) (.node 117 (.node 116 (.leaf 1064144451) (.leaf 1188908248)) (.node 118 (.leaf 1327710076) (.node 119 (.leaf 1482074143) (.leaf 1653668665))))))) (.node 140 (.node 130 (.node 125 (.node 122 (.node 121 (.leaf 1844349560) (.leaf 2056148051)) (.node 123 (.leaf 2291320912) (.node 124 (.leaf 2552338241) (.leaf 2841940500)))) (.node 127 (.node 126 (.leaf 3163127352) (.leaf 3519222692)) (.node 128 (.leaf 3913864295) (.node 129 (.leaf 4351078600) (.leaf 4835271870))))) (.node 135 (.node 132 (.node 131 (.leaf 5371315400) (.leaf 5964539504)) (.node 133 (.leaf 6620830889) (.node 134 (.leaf 7346629512) (.leaf 8149040695)))) (.node 137 (.node 136 (.leaf 9035836076) (.leaf 10015581680)) (.node 138 (.leaf 11097645016) (.node 139 (.leaf 12292341831) (.leaf 13610949895)))))) (.node 150 (.node 145 (.node 142 (.node 141 (.leaf 15065878135) (.leaf 16670689208)) (.node 143 (.leaf 18440293320) (.node 144 (.leaf 20390982757) (.leaf 22540654445)))) (.node 147 (.node 146 (.leaf 24908858009) (.leaf 27517052599)) (.node 148 (.leaf 30388671978) (.node 149 (.leaf 33549419497) (.leaf 37027355200))))) (.node 155 (.node 152 (.node 151 (.leaf 40853235313) (.leaf 45060624582)) (.node 153 (.leaf 49686288421) (.node 154 (.leaf 54770336324) (.leaf 60356673280)))) (.node 157 (.node 156 (.leaf 66493182097) (.leaf 73232243759)) (.node 158 (.leaf 80630964769) (.node 159 (.leaf 88751778802) (.leaf 97662728555))))))))) (.node 240 (.node 200 (.node 180 (.node 170 (.node 165 (.node 162 (.node 161 (.leaf 107438159466) (.leaf 118159068427)) (.node 163 (.leaf 129913904637) (.node 164 (.leaf 142798995930) (.leaf 156919475295)))) (.node 167 (.node 166 (.leaf 172389800255) (.leaf 189334822579)) (.node 168 (.leaf 207890420102) (.node 169 (.leaf 228204732751) (.leaf 250438925115))))) (.node 175 (.node 172 (.node 171 (.leaf 274768617130) (.leaf 301384802048)) (.node 173 (.leaf 330495499613) (.node 174 (.leaf 362326859895) (.leaf 397125074750)))) (.node 177 (.node 176 (.leaf 435157697830) (.leaf 476715857290)) (.node 178 (.leaf 522115831195) (.node 179 (.leaf 571701605655) (.leaf 625846753120)))))) (.node 190 (.node 185 (.node 182 (.node 181 (.leaf 684957390936) (.leaf 749474411781)) (.node 183 (.leaf 819876908323) (.node 184 (.leaf 896684817527) (.leaf 980462880430)))) (.node 187 (.node 186 (.leaf 1071823774337) (.leaf 1171432692373)) (.node 188 (.leaf 1280011042268) (.node 189 (.leaf 1398341745571) (.leaf 1527273599625))))) (.node 195 (.node 192 (.node 191 (.leaf 1667727404093) (.leaf 1820701100652)) (.node 193 (.leaf 1987276856363) (.node 194 (.leaf 2168627105469) (.leaf 2366022741845)))) (.node 197 (.node 196 (.leaf 2580840212973) (.leaf 2814570987591)) (.node 198 (.leaf 3068829878530) (.node 199 (.leaf 3345365983698) (.leaf 3646072432125))))))) (.node 220 (.node 210 (.node 205 (.node 202 (.node 201 (.leaf 3972999029388) (.leaf 4328363658647)) (.node 203 (.leaf 4714566886083) (.node 204 (.leaf 5134205287973) (.leaf 5590088317495)))) (.node 207 (.node 206 (.leaf 6085253859260) (.leaf 6622987708040)) (.node 208 (.leaf 7206841706490) (.node 209 (.leaf 7840656226137) (.leaf 8528581302375))))) (.node 215 (.node 212 (.node 211 (.leaf 9275102575355) (.leaf 10085065885767)) (.node 213 (.leaf 10963707205259) (.node 214 (.leaf 11916681236278) (.leaf 12950095925895)))) (.node 217 (.node 216 (.leaf 14070545699287) (.leaf 15285151248481)) (.node 218 (.leaf 16601598107914) (.node 219 (.leaf 18028182516671) (.leaf 19573856161145)))))) (.node 230 (.node 225 (.node 222 (.node 221 (.leaf 21248279009367) (.leaf 23061871173849)) (.node 223 (.leaf 25025873760111) (.node 224 (.leaf 27152408925615) (.leaf 29454549941750)))) (.node 227 (.node 226 (.leaf 31946390696157) (.leaf 34643126322519)) (.node 228 (.leaf 37561133582570) (.node 229 (.leaf 40718063627362) (.leaf 44132934884255))))) (.node 235 (.node 232 (.node 231 (.leaf 47826239745920) (.leaf 51820051838712)) (.node 233 (.leaf 56138148670947) (.node 234 (.leaf 60806135438329) (.leaf 65851585970275)))) (.node 237 (.node 236 (.leaf 71304185514919) (.leaf 77195892663512)) (.node 238 (.leaf 83561103925871) (.node 239 (.leaf 90436839668817) (.leaf 97862933703585)))))))) (.node 280 (.node 260 (.node 250 (.node 245 (.node 242 (.node 241 (.leaf 105882246722733) (.leaf 114540884553038)) (.node 243 (.leaf 123888443077259) (.node 244 (.leaf 133978259344888) (.leaf 144867692496445)))) (.node 247 (.node 246 (.leaf 156618412527946) (.leaf 169296722391554)) (.node 248 (.leaf 182973889854026) (.node 249 (.leaf 197726516681672) (.leaf 213636919820625))))) (.node 255 (.node 252 (.node 251 (.leaf 230793554364681) (.leaf 249291451168559)) (.node 253 (.leaf 269232701252579) (.node 254 (.leaf 290726957916112) (.leaf 313891991306665)))) (.node 257 (.node 256 (.leaf 338854264248680) (.leaf 365749566870782)) (.node 258 (.leaf 394723676655357) (.node 259 (.leaf 425933084409356) (.leaf 459545750448675)))))) (.node 270 (.node 265 (.node 262 (.node 261 (.leaf 495741934760846) (.leaf 534715062908609)) (.node 263 (.leaf 576672674947168) (.node 264 (.leaf 621837416509615) (.leaf 670448123060170)))) (.node 267 (.node 266 (.leaf 722760953690372) (.leaf 779050629562167)) (.node 268 (.leaf 839611730366814) (.node 269 (.leaf 904760108316360) (.leaf 974834369944625))))) (.node 275 (.node 272 (.node 271 (.leaf 1050197489931117) (.leaf 1131238503938606)) (.node 273 (.leaf 1218374349844333) (.node 274 (.leaf 1312051800816215) (.leaf 1412749565173450)))) (.node 277 (.node 276 (.leaf 1520980492851175) (.leaf 1637293969337171)) (.node 278 (.leaf 1762278433057269) (.node 279 (.leaf 1896564103591584) (.leaf 2040825852575075))))))) (.node 300 (.node 290 (.node 285 (.node 282 (.node 281 (.leaf 2195786311682516) (.leaf 2362219145337711)) (.node 283 (.leaf 2540952590045698) (.node 284 (.leaf 2732873183547535) (.leaf 2938929793929555)))) (.node 287 (.node 286 (.leaf 3160137867148997) (.leaf 3397584011986773)) (.node 288 (.leaf 3652430836071053) (.node 289 (.leaf 3925922161489422) (.leaf 4219388528587095))))) (.node 295 (.node 292 (.node 291 (.leaf 4534253126900886) (.leaf 4872038056472084)) (.node 293 (.leaf 5234371069753672) (.node 294 (.leaf 5622992691950605) (.leaf 6039763882095515)))) (.node 297 (.node 296 (.leaf 6486674127079088) (.leaf 6965850144195831)) (.node 298 (.leaf 7479565078510584) (.node 299 (.leaf 8030248384943040) (.leaf 8620496275465025)))))) (.node 310 (.node 305 (.node 302 (.node 301 (.leaf 9253082936723602) (.leaf 9930972392403501)) (.node 303 (.leaf 10657331232548839) (.node 304 (.leaf 11435542077822104) (.leaf 12269218019229465)))) (.node 307 (.node 306 (.leaf 13162217895057704) (.leaf 14118662665280005)) (.node 308 (.leaf 15142952738857194) (.node 309 (.leaf 16239786535829663) (.leaf 17414180133147295))))) (.node 315 (.node 312 (.node 311 (.leaf 18671488299600364) (.leaf 20017426762576945)) (.node 313 (.leaf 21458096037352891) (.node 314 (.leaf 23000006655487337) (.leaf 24650106150830490)))) (.node 317 (.node 316 (.leaf 26415807633566326) (.leaf 28305020340996003)) (.node 318 (.leaf 30326181989842964) (.node 319 (.leaf 32488293351466654) (.leaf 34800954869440830))))))))))

theorem sigTree_ok_1 : checkRange 0 159 (fun d => Nat.beq (sigTree.get d) (sigGe2Fast d)) = true := rfl
theorem sigTree_ok_2 : checkRange 160 319 (fun d => Nat.beq (sigTree.get d) (sigGe2Fast d)) = true := rfl

theorem sigTree_eq (d : Nat) (hd : d ≤ 319) : sigTree.get d = sigGe2 d := by
  have h : Nat.beq (sigTree.get d) (sigGe2Fast d) = true := by
    by_cases h1 : d ≤ 159
    · exact checkRange_sound sigTree_ok_1 d (Nat.zero_le d) h1
    · exact checkRange_sound sigTree_ok_2 d (by omega) hd
  rw [Nat.beq_eq, sigGe2Fast_eq d (by omega)] at h
  exact h

def p2RecCheck (m : Nat) : Bool :=
  Nat.beq (m * p2Tree.get m) (sumRange 1 m (fun d => sigTree.get d * p2Tree.get (m - d)))

theorem p2Tree_ok_1 : checkRange 1 119 p2RecCheck = true := rfl
theorem p2Tree_ok_2 : checkRange 120 209 p2RecCheck = true := rfl
theorem p2Tree_ok_3 : checkRange 210 244 p2RecCheck = true := rfl
theorem p2Tree_ok_4 : checkRange 245 279 p2RecCheck = true := rfl
theorem p2Tree_ok_5 : checkRange 280 319 p2RecCheck = true := rfl

theorem p2Tree_eq : ∀ k, k ≤ 319 → p2Tree.get k = partGe2Count k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    cases m with
    | zero =>
      have h0 := p2Array_getD_eq 0 0 (Nat.le_refl 0)
      have h1 : p2Tree.get 0 = 1 := rfl
      have h2 : (p2Array 0).getD 0 0 = 1 := rfl
      omega
    | succ m' =>
      have hrec : p2RecCheck (m' + 1) = true := by
        by_cases h1 : m' + 1 ≤ 119
        · exact checkRange_sound p2Tree_ok_1 (m' + 1) (Nat.succ_pos m') h1
        · by_cases h2 : m' + 1 ≤ 209
          · exact checkRange_sound p2Tree_ok_2 (m' + 1) (by omega) h2
          · by_cases h3 : m' + 1 ≤ 244
            · exact checkRange_sound p2Tree_ok_3 (m' + 1) (by omega) h3
            · by_cases h4 : m' + 1 ≤ 279
              · exact checkRange_sound p2Tree_ok_4 (m' + 1) (by omega) h4
              · exact checkRange_sound p2Tree_ok_5 (m' + 1) (by omega) hm
      simp only [p2RecCheck, Nat.beq_eq] at hrec
      rw [sumRange_1_eq_sum1To (m' + 1) (by omega)] at hrec
      have hsum : sum1To (m' + 1) (fun d => sigTree.get d * p2Tree.get (m' + 1 - d)) =
          sum1To (m' + 1) (fun d => sigGe2 d * partGe2Count (m' + 1 - d)) := by
        apply sum1To_congr
        intro d hd1 hdm
        rw [sigTree_eq d (by omega), ih (m' + 1 - d) (by omega) (by omega)]
      rw [hsum, ← p2_euler_recurrence (m' + 1)] at hrec
      exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos m') hrec

theorem pTree_ok :
    checkRange 1 319 (fun m => decide (pTree.get m = pTree.get (m - 1) + p2Tree.get m)) = true := by
  decide

theorem partCount_succ (m : Nat) : partCount (m + 1) = partCount m + partGe2Count (m + 1) := by
  rw [partCount_eq_sum_p2 (m + 1), partCount_eq_sum_p2 m]
  have h0 : ∀ n (g : Nat → Nat), sum0To (n + 1) g = g 0 + sum0To n (fun c => g (c + 1)) := by
    intro n g; induction n with
    | zero => simp [sum0To]
    | succ n' ihn =>
      have : sum0To (n' + 2) g = sum0To (n' + 1) g + g (n' + 2) := rfl
      rw [this, ihn]
      have : sum0To (n' + 1) (fun c => g (c + 1)) = sum0To n' (fun c => g (c + 1)) + g (n' + 2) := rfl
      omega
  have hshift : sum0To (m + 1) (fun c => partGe2Count (m + 1 - c)) =
      partGe2Count (m + 1) + sum0To m (fun c => partGe2Count (m - c)) := by
    rw [h0 m (fun c => partGe2Count (m + 1 - c))]
    simp only [Nat.sub_zero]
    congr 1
    apply sum0To_congr
    intro c _
    congr 1
    omega
  rw [hshift]; omega

theorem pTree_eq : ∀ m, m ≤ 319 → pTree.get m = partCount m := by
  intro m
  induction m with
  | zero =>
    intro _
    have h1 : pTree.get 0 = 1 := rfl
    have h2 : partCount 0 = partGe2Count 0 := by rw [partCount_eq_sum_p2]; rfl
    have h3 := p2Tree_eq 0 (Nat.zero_le 319)
    have h4 : p2Tree.get 0 = 1 := rfl
    omega
  | succ m' ih =>
    intro hm
    have hrec := checkRange_sound pTree_ok (m' + 1) (Nat.succ_pos m') hm
    simp only [decide_eq_true_eq, Nat.add_sub_cancel] at hrec
    rw [hrec, ih (by omega), p2Tree_eq (m' + 1) hm, partCount_succ]

/-! ### Section 2: Kernel-Verified Finite Checks Using `p2Tree` and `pTree` -/

theorem p2_quad_base_check :
    checkRange 160 319 (fun k => decide (364130 * (k + 1) * (k + 1) ≤ p2Tree.get k)) = true := by
  decide

theorem p2_quad_base (k : Nat) (h1 : 160 ≤ k) (h2 : k ≤ 319) :
    364130 * (k + 1) * (k + 1) ≤ partGe2Count k := by
  have hc := checkRange_sound p2_quad_base_check k h1 h2
  simp only [decide_eq_true_eq] at hc
  rw [p2Tree_eq k h2] at hc
  exact hc

theorem p2_ratio_base_check :
    checkRange 94 160 (fun m => decide (8 * p2Tree.get m ≤ 9 * p2Tree.get (m - 1))) = true := by
  decide

theorem p2_ratio_base (m : Nat) (h1 : 94 ≤ m) (h2 : m ≤ 160) :
    8 * partGe2Count m ≤ 9 * partGe2Count (m - 1) := by
  have hc := checkRange_sound p2_ratio_base_check m h1 h2
  simp only [decide_eq_true_eq] at hc
  rw [p2Tree_eq m (by omega), p2Tree_eq (m - 1) (by omega)] at hc
  exact hc

theorem dconst_base_check :
    decide (8 + sumRange 1 93 (fun k => 8 * p2Tree.get k - 9 * p2Tree.get (k - 1)) ≤ 3277169) = true := by
  decide

theorem dconst_base_le :
    8 + sum1To 93 (fun k => 8 * partGe2Count k - 9 * partGe2Count (k - 1)) ≤ 3277169 := by
  have hc := dconst_base_check
  simp only [decide_eq_true_eq] at hc
  rw [sumRange_1_eq_sum1To 93 (by omega)] at hc
  have hsum : sum1To 93 (fun k => 8 * p2Tree.get k - 9 * p2Tree.get (k - 1)) =
      sum1To 93 (fun k => 8 * partGe2Count k - 9 * partGe2Count (k - 1)) := by
    apply sum1To_congr
    intro k _ hk
    rw [p2Tree_eq k (by omega), p2Tree_eq (k - 1) (by omega)]
  rw [hsum] at hc
  exact hc

theorem p2_114_ge_check :
    decide (100674037 ≤ p2Tree.get 114) = true := by
  decide

theorem p2_114_ge : 100674037 ≤ partGe2Count 114 := by
  have hc := p2_114_ge_check
  simp only [decide_eq_true_eq] at hc
  rw [p2Tree_eq 114 (by omega)] at hc
  exact hc

theorem base_85_113_check :
    checkRange 85 113 (fun m =>
      decide (4 * sumRange 1 8 (fun t => if 2 * t * (t - 1) ≤ m then p2Tree.get (m - 2 * t * (t - 1)) else 0) <
              pTree.get m)) = true := by
  decide

theorem base_85_113 (m : Nat) (h1 : 85 ≤ m) (h2 : m ≤ 113) :
    4 * sum1To m (fun t => if 2 * t * (t - 1) ≤ m then partGe2Count (m - 2 * t * (t - 1)) else 0) <
    partCount m := by
  have hc := checkRange_sound base_85_113_check m h1 h2
  simp only [decide_eq_true_eq] at hc
  rw [sumRange_1_eq_sum1To 8 (by omega), pTree_eq m (by omega)] at hc
  have htrunc : sum1To m (fun t => if 2 * t * (t - 1) ≤ m then partGe2Count (m - 2 * t * (t - 1)) else 0) =
      sum1To 8 (fun t => if 2 * t * (t - 1) ≤ m then p2Tree.get (m - 2 * t * (t - 1)) else 0) := by
    have hsplit : ∀ k, 8 ≤ k →
        sum1To k (fun t => if 2 * t * (t - 1) ≤ m then partGe2Count (m - 2 * t * (t - 1)) else 0) =
        sum1To 8 (fun t => if 2 * t * (t - 1) ≤ m then partGe2Count (m - 2 * t * (t - 1)) else 0) := by
      intro k hk
      induction k with
      | zero => omega
      | succ k' ih =>
        by_cases hk8 : 8 ≤ k'
        · have hstep : sum1To (k' + 1) (fun t => if 2 * t * (t - 1) ≤ m then partGe2Count (m - 2 * t * (t - 1)) else 0) =
              sum1To k' (fun t => if 2 * t * (t - 1) ≤ m then partGe2Count (m - 2 * t * (t - 1)) else 0) +
              (if 2 * (k' + 1) * (k' + 1 - 1) ≤ m then partGe2Count (m - 2 * (k' + 1) * (k' + 1 - 1)) else 0) := rfl
          rw [hstep, ih hk8]
          have hgt : ¬ (2 * (k' + 1) * (k' + 1 - 1) ≤ m) := by
            have hmul : 9 * 8 ≤ (k' + 1) * k' := Nat.mul_le_mul (by omega) (by omega)
            have hmul2 : 2 * (k' + 1) * k' = 2 * ((k' + 1) * k') := Nat.mul_assoc 2 (k' + 1) k'
            simp only [Nat.add_sub_cancel]; omega
          simp only [hgt, ↓reduceIte, Nat.add_zero]
        · have : k' + 1 = 8 := by omega
          rw [this]
    rw [hsplit m (by omega)]
    apply sum1To_congr
    intro t _ _
    split
    · exact (p2Tree_eq _ (by omega)).symm
    · rfl
  rw [htrunc]
  exact hc

end AlanaziPart1
