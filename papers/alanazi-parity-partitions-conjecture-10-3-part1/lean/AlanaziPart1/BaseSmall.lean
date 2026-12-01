import AlanaziPart1.Basic
import AlanaziPart1.Transfer
import AlanaziPart1.Euler
import AlanaziPart1.BaseDP

namespace AlanaziPart1

/-!
# Verified Finite Base Case `1 ≤ m ≤ 113`

Proves `base_1_113 : ∀ m, 1 ≤ m → m ≤ 113 → 4 * qOdEuCount (2 * m) < partCount m`:
- For `55 ≤ m ≤ 113`: directly from Theorem B (`qOdEuCount_le_sum_p2`) and `p2Tree` / `pTree`.
- For `1 ≤ m ≤ 54`: splits `enumQOdEuA (2 * m)` into `t = 1` (2 odd parts `2a_1 + 1 < 2a_2 + 1`,
  bounded by `∑_{a_2=2}^{m-1} ∑_{a_1=1}^{a_2-1} partGeKCount (a_2 + 1) (m - a_1 - a_2 - 1)`)
  and `t ≥ 2` (bounded by `∑_{t=2}^m (if 2t(t+1) ≤ m then p_{>=2}(m - 2t(t-1)) else 0)`).
-/

/-! ### Section 1: `55 ≤ m ≤ 113` Directly via `p2Tree` -/

theorem base_55_113_check :
    checkRange 55 113 (fun m =>
      decide (4 * sumRange 1 8 (fun t => if 2 * t * (t - 1) ≤ m then p2Tree.get (m - 2 * t * (t - 1)) else 0) <
              pTree.get m)) = true := by
  decide

theorem base_55_113 (m : Nat) (h1 : 55 ≤ m) (h2 : m ≤ 113) :
    4 * qOdEuCount (2 * m) < partCount m := by
  have hc := checkRange_sound base_55_113_check m h1 h2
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
  have hB := qOdEuCount_le_sum_p2 m
  rw [htrunc] at hB
  omega

/-! ### Section 2: `partGeKCount` and Its One-Sided DP Upper Bound -/

/-- Partitions of `n` into parts `≥ k`. -/
def enumPartGeK (k n : Nat) : List (List Nat) :=
  (enumPartitions n).filter (fun l => allGe k l)

def partGeKCount (k n : Nat) : Nat :=
  (enumPartGeK k n).length

theorem mem_enumPartGeK {k n : Nat} {l : List Nat} :
    l ∈ enumPartGeK k n ↔ isPartition n l = true ∧ allGe k l = true := by
  unfold enumPartGeK
  rw [mem_filter_iff, mem_enumPartitions]

theorem nodup_enumPartGeK (k n : Nat) : (enumPartGeK k n).Nodup :=
  (nodup_enumPartitions n).filter _

theorem partGeKCount_zero (k : Nat) : partGeKCount k 0 ≤ 1 := by
  unfold partGeKCount enumPartGeK
  have hle : ((enumPartitions 0).filter (fun l => allGe k l)).length ≤ (enumPartitions 0).length :=
    List.length_filter_le _ _
  have h0 : (enumPartitions 0).length = 1 := by
    have h1 := pTree_eq 0 (Nat.zero_le 319)
    have h2 : pTree.get 0 = 1 := rfl
    unfold partCount at h1; omega
  omega

theorem partGeKCount_gt (k n : Nat) (hn : 1 ≤ n) (hgt : n < k) : partGeKCount k n = 0 := by
  unfold partGeKCount
  cases h : enumPartGeK k n with
  | nil => rfl
  | cons l _ =>
    have hl : l ∈ enumPartGeK k n := by rw [h]; exact List.mem_cons_self
    rw [mem_enumPartGeK] at hl
    rcases hl with ⟨hpart, hgek⟩
    simp only [isPartition, Bool.and_eq_true, decide_eq_true_eq] at hpart
    cases l with
    | nil => simp [listSum] at hpart; omega
    | cons x xs =>
      have hx := allGe_iff.mp hgek x List.mem_cons_self
      simp only [listSum_cons] at hpart
      omega

/-- Helper: drop the last element of a list. -/
theorem dropLast_props {l : List Nat} {x : Nat} (hlast : l.getLast? = some x) :
    l = l.dropLast ++ [x] := by
  induction l with
  | nil => simp at hlast
  | cons a as ih =>
    cases as with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast; rfl
    | cons b bs =>
      have hlast' : (b :: bs).getLast? = some x := by simpa using hlast
      have ih' := ih hlast'
      simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b bs), List.cons_append]
      congr 1

theorem isWeaklyDecLe_dropLast (ub : Nat) :
    ∀ l : List Nat, isWeaklyDecLe ub l = true → isWeaklyDecLe ub l.dropLast = true := by
  intro l
  induction l generalizing ub with
  | nil => intro _; rfl
  | cons a as ih =>
    intro hdec
    cases as with
    | nil => rfl
    | cons b bs =>
      simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b bs)]
      have h2 : isWeaklyDecLe a (b :: bs) = true := by
        simp only [isWeaklyDecLe, Bool.and_eq_true, decide_eq_true_eq] at hdec ⊢; exact hdec.2
      simp only [isWeaklyDecLe, Bool.and_eq_true, decide_eq_true_eq] at hdec ⊢
      exact ⟨hdec.1, ih a h2⟩

theorem isWeaklyDec_dropLast {l : List Nat} (hdec : isWeaklyDec l = true) :
    isWeaklyDec l.dropLast = true := by
  cases l with
  | nil => rfl
  | cons a as =>
    cases as with
    | nil => rfl
    | cons b bs =>
      simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b bs), isWeaklyDec]
      exact isWeaklyDecLe_dropLast a (b :: bs) hdec

/-- One-sided DP recurrence: for `1 ≤ k ≤ n`, `partGeKCount k n ≤ partGeKCount (k + 1) n + partGeKCount k (n - k)`. -/
theorem partGeKCount_rec (k n : Nat) (_hk : 1 ≤ k) (hkn : k ≤ n) :
    partGeKCount k n ≤ partGeKCount (k + 1) n + partGeKCount k (n - k) := by
  unfold partGeKCount
  let L := enumPartGeK k n
  let L1 := L.filter (fun l => allGe (k + 1) l)
  let L2 := L.filter (fun l => !(allGe (k + 1) l))
  have hsplit : L.length = L1.length + L2.length := by
    have : ∀ (α : Type) (xs : List α) (p : α → Bool),
        xs.length = (xs.filter p).length + (xs.filter (fun x => !(p x))).length := by
      intro α xs p; induction xs with
      | nil => rfl
      | cons x rest ih =>
        cases hp : p x <;> simp [hp, ih] <;> omega
    exact this _ L (fun l => allGe (k + 1) l)
  have hle1 : L1.length ≤ (enumPartGeK (k + 1) n).length := by
    apply length_le_of_inj L1 (enumPartGeK (k + 1) n) id
    · exact (nodup_enumPartGeK k n).filter _
    · intro l hl
      have ⟨hlL, hl1⟩ := mem_filter_iff.mp hl
      rw [mem_enumPartGeK] at hlL ⊢
      exact ⟨hlL.1, hl1⟩
    · intro _ _ _ _ h; exact h
  have hle2 : L2.length ≤ (enumPartGeK k (n - k)).length := by
    apply length_le_of_inj L2 (enumPartGeK k (n - k)) List.dropLast
    · exact (nodup_enumPartGeK k n).filter _
    · intro l hl
      have ⟨hlL, hl2⟩ := mem_filter_iff.mp hl
      rw [mem_enumPartGeK] at hlL
      rcases hlL with ⟨hpart, hgek⟩
      simp only [isPartition, Bool.and_eq_true, decide_eq_true_eq] at hpart
      rcases hpart with ⟨⟨hdec, hge1⟩, hsum⟩
      have hne : l ≠ [] := by
        intro hnil; subst hnil; simp [allGe] at hl2
      cases hlast : l.getLast? with
      | none => exact absurd (List.getLast?_eq_none_iff.mp hlast) hne
      | some lastX =>
        have hlast_mem : lastX ∈ l := List.mem_of_getLast? hlast
        have hlast_ge : k ≤ lastX := allGe_iff.mp hgek lastX hlast_mem
        have hlast_eq : lastX = k := by
          by_cases hgt : k + 1 ≤ lastX
          · have hall : allGe (k + 1) l = true := by
              rw [allGe_iff]
              intro y hy
              have hle := getLast_le_of_isWeaklyDec hdec hlast hy
              omega
            rw [hall] at hl2; simp at hl2
          · omega
        rw [hlast_eq] at hlast
        have hdl := dropLast_props hlast
        have hsum_dl : listSum l.dropLast + k = n := by
          have h1 := congrArg listSum hdl
          rw [listSum_append] at h1
          simp [listSum] at h1
          omega
        rw [mem_enumPartGeK]
        refine ⟨?_, ?_⟩
        · simp only [isPartition, Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨⟨isWeaklyDec_dropLast hdec, allGe_iff.mpr ?_⟩, by omega⟩
          intro y hy
          have hyl : y ∈ l := by rw [hdl]; exact List.mem_append_left _ hy
          exact allGe_iff.mp hge1 y hyl
        · rw [allGe_iff]
          intro y hy
          have hyl : y ∈ l := by rw [hdl]; exact List.mem_append_left _ hy
          exact allGe_iff.mp hgek y hyl
    · intro l₁ hl₁ l₂ hl₂ heq
      have hlast_is_k : ∀ l ∈ L2, l.getLast? = some k := by
        intro l hl
        have ⟨hlL, hl2⟩ := mem_filter_iff.mp hl
        rw [mem_enumPartGeK] at hlL
        rcases hlL with ⟨hpart, hgek⟩
        simp only [isPartition, Bool.and_eq_true] at hpart
        have hne : l ≠ [] := by intro hnil; subst hnil; simp [allGe] at hl2
        cases hlast : l.getLast? with
        | none => exact absurd (List.getLast?_eq_none_iff.mp hlast) hne
        | some lastX =>
          have hlast_ge : k ≤ lastX := allGe_iff.mp hgek lastX (List.mem_of_getLast? hlast)
          have hlast_eq : lastX = k := by
            by_cases hgt : k + 1 ≤ lastX
            · have hall : allGe (k + 1) l = true := by
                rw [allGe_iff]
                intro y hy
                have hle := getLast_le_of_isWeaklyDec hpart.1.1 hlast hy
                omega
              rw [hall] at hl2; simp at hl2
            · omega
          rw [hlast_eq]
      have h1 := dropLast_props (hlast_is_k l₁ hl₁)
      have h2 := dropLast_props (hlast_is_k l₂ hl₂)
      rw [h1, h2, heq]
  dsimp only [L, L1, L2] at hsplit hle1 hle2; omega

/-! ### Section 3: Certified `pGeKTree` for `1 ≤ k ≤ 55, 0 ≤ n ≤ 54` -/

def pGeKSub0 : NatTree :=
  (.node 192 (.node 96 (.node 48 (.node 24 (.node 12 (.node 6 (.node 3 (.node 1 (.leaf 0) (.node 2 (.leaf 0) (.leaf 0))) (.node 4 (.leaf 0) (.node 5 (.leaf 0) (.leaf 0)))) (.node 9 (.node 7 (.leaf 0) (.node 8 (.leaf 0) (.leaf 0))) (.node 10 (.leaf 0) (.node 11 (.leaf 0) (.leaf 0))))) (.node 18 (.node 15 (.node 13 (.leaf 0) (.node 14 (.leaf 0) (.leaf 0))) (.node 16 (.leaf 0) (.node 17 (.leaf 0) (.leaf 0)))) (.node 21 (.node 19 (.leaf 0) (.node 20 (.leaf 0) (.leaf 0))) (.node 22 (.leaf 0) (.node 23 (.leaf 0) (.leaf 0)))))) (.node 36 (.node 30 (.node 27 (.node 25 (.leaf 0) (.node 26 (.leaf 0) (.leaf 0))) (.node 28 (.leaf 0) (.node 29 (.leaf 0) (.leaf 0)))) (.node 33 (.node 31 (.leaf 0) (.node 32 (.leaf 0) (.leaf 0))) (.node 34 (.leaf 0) (.node 35 (.leaf 0) (.leaf 0))))) (.node 42 (.node 39 (.node 37 (.leaf 0) (.node 38 (.leaf 0) (.leaf 0))) (.node 40 (.leaf 0) (.node 41 (.leaf 0) (.leaf 0)))) (.node 45 (.node 43 (.leaf 0) (.node 44 (.leaf 0) (.leaf 0))) (.node 46 (.leaf 0) (.node 47 (.leaf 0) (.leaf 0))))))) (.node 72 (.node 60 (.node 54 (.node 51 (.node 49 (.leaf 0) (.node 50 (.leaf 0) (.leaf 0))) (.node 52 (.leaf 0) (.node 53 (.leaf 0) (.leaf 0)))) (.node 57 (.node 55 (.leaf 0) (.node 56 (.leaf 1) (.leaf 1))) (.node 58 (.leaf 2) (.node 59 (.leaf 3) (.leaf 5))))) (.node 66 (.node 63 (.node 61 (.leaf 7) (.node 62 (.leaf 11) (.leaf 15))) (.node 64 (.leaf 22) (.node 65 (.leaf 30) (.leaf 42)))) (.node 69 (.node 67 (.leaf 56) (.node 68 (.leaf 77) (.leaf 101))) (.node 70 (.leaf 135) (.node 71 (.leaf 176) (.leaf 231)))))) (.node 84 (.node 78 (.node 75 (.node 73 (.leaf 297) (.node 74 (.leaf 385) (.leaf 490))) (.node 76 (.leaf 627) (.node 77 (.leaf 792) (.leaf 1002)))) (.node 81 (.node 79 (.leaf 1255) (.node 80 (.leaf 1575) (.leaf 1958))) (.node 82 (.leaf 2436) (.node 83 (.leaf 3010) (.leaf 3718))))) (.node 90 (.node 87 (.node 85 (.leaf 4565) (.node 86 (.leaf 5604) (.leaf 6842))) (.node 88 (.leaf 8349) (.node 89 (.leaf 10143) (.leaf 12310)))) (.node 93 (.node 91 (.leaf 14883) (.node 92 (.leaf 17977) (.leaf 21637))) (.node 94 (.leaf 26015) (.node 95 (.leaf 31185) (.leaf 37338)))))))) (.node 144 (.node 120 (.node 108 (.node 102 (.node 99 (.node 97 (.leaf 44583) (.node 98 (.leaf 53174) (.leaf 63261))) (.node 100 (.leaf 75175) (.node 101 (.leaf 89134) (.leaf 105558)))) (.node 105 (.node 103 (.leaf 124754) (.node 104 (.leaf 147273) (.leaf 173525))) (.node 106 (.leaf 204226) (.node 107 (.leaf 239943) (.leaf 281589))))) (.node 114 (.node 111 (.node 109 (.leaf 329931) (.node 110 (.leaf 386155) (.leaf 1))) (.node 112 (.leaf 0) (.node 113 (.leaf 1) (.leaf 1)))) (.node 117 (.node 115 (.leaf 2) (.node 116 (.leaf 2) (.leaf 4))) (.node 118 (.leaf 4) (.node 119 (.leaf 7) (.leaf 8)))))) (.node 132 (.node 126 (.node 123 (.node 121 (.leaf 12) (.node 122 (.leaf 14) (.leaf 21))) (.node 124 (.leaf 24) (.node 125 (.leaf 34) (.leaf 41)))) (.node 129 (.node 127 (.leaf 55) (.node 128 (.leaf 66) (.leaf 88))) (.node 130 (.leaf 105) (.node 131 (.leaf 137) (.leaf 165))))) (.node 138 (.node 135 (.node 133 (.leaf 210) (.node 134 (.leaf 253) (.leaf 320))) (.node 136 (.leaf 383) (.node 137 (.leaf 478) (.leaf 574)))) (.node 141 (.node 139 (.leaf 708) (.node 140 (.leaf 847) (.leaf 1039))) (.node 142 (.leaf 1238) (.node 143 (.leaf 1507) (.leaf 1794))))))) (.node 168 (.node 156 (.node 150 (.node 147 (.node 145 (.leaf 2167) (.node 146 (.leaf 2573) (.leaf 3094))) (.node 148 (.leaf 3660) (.node 149 (.leaf 4378) (.leaf 5170)))) (.node 153 (.node 151 (.leaf 6153) (.node 152 (.leaf 7245) (.leaf 8591))) (.node 154 (.leaf 10087) (.node 155 (.leaf 11914) (.leaf 13959))))) (.node 162 (.node 159 (.node 157 (.leaf 16424) (.node 158 (.leaf 19196) (.leaf 22519))) (.node 160 (.leaf 26252) (.node 161 (.leaf 30701) (.leaf 35717)))) (.node 165 (.node 163 (.leaf 41646) (.node 164 (.leaf 48342) (.leaf 56224))) (.node 166 (.leaf 1) (.node 167 (.leaf 0) (.leaf 0)))))) (.node 180 (.node 174 (.node 171 (.node 169 (.leaf 1) (.node 170 (.leaf 1) (.leaf 1))) (.node 172 (.leaf 2) (.node 173 (.leaf 2) (.leaf 3)))) (.node 177 (.node 175 (.leaf 4) (.node 176 (.leaf 5) (.leaf 6))) (.node 178 (.leaf 9) (.node 179 (.leaf 10) (.leaf 13))))) (.node 186 (.node 183 (.node 181 (.leaf 17) (.node 182 (.leaf 21) (.leaf 25))) (.node 184 (.leaf 33) (.node 185 (.leaf 39) (.leaf 49)))) (.node 189 (.node 187 (.leaf 60) (.node 188 (.leaf 73) (.leaf 88))) (.node 190 (.leaf 110) (.node 191 (.leaf 130) (.leaf 158))))))))) (.node 288 (.node 240 (.node 216 (.node 204 (.node 198 (.node 195 (.node 193 (.leaf 191) (.node 194 (.leaf 230) (.leaf 273))) (.node 196 (.leaf 331) (.node 197 (.leaf 391) (.leaf 468)))) (.node 201 (.node 199 (.leaf 556) (.node 200 (.leaf 660) (.leaf 779))) (.node 202 (.leaf 927) (.node 203 (.leaf 1087) (.leaf 1284))))) (.node 210 (.node 207 (.node 205 (.leaf 1510) (.node 206 (.leaf 1775) (.leaf 2075))) (.node 208 (.leaf 2438) (.node 209 (.leaf 2842) (.leaf 3323)))) (.node 213 (.node 211 (.leaf 3872) (.node 212 (.leaf 4510) (.leaf 5237))) (.node 214 (.leaf 6095) (.node 215 (.leaf 7056) (.leaf 8182)))))) (.node 228 (.node 222 (.node 219 (.node 217 (.leaf 9465) (.node 218 (.leaf 10945) (.leaf 12625))) (.node 220 (.leaf 14578) (.node 221 (.leaf 1) (.leaf 0)))) (.node 225 (.node 223 (.leaf 0) (.node 224 (.leaf 0) (.leaf 1))) (.node 226 (.leaf 1) (.node 227 (.leaf 1) (.leaf 1))))) (.node 234 (.node 231 (.node 229 (.leaf 2) (.node 230 (.leaf 2) (.leaf 3))) (.node 232 (.leaf 3) (.node 233 (.leaf 5) (.leaf 5)))) (.node 237 (.node 235 (.leaf 7) (.node 236 (.leaf 8) (.leaf 11))) (.node 238 (.leaf 12) (.node 239 (.leaf 16) (.leaf 18))))))) (.node 264 (.node 252 (.node 246 (.node 243 (.node 241 (.leaf 24) (.node 242 (.leaf 27) (.leaf 34))) (.node 244 (.leaf 39) (.node 245 (.leaf 50) (.leaf 57)))) (.node 249 (.node 247 (.leaf 70) (.node 248 (.leaf 81) (.leaf 100))) (.node 250 (.leaf 115) (.node 251 (.leaf 140) (.leaf 161))))) (.node 258 (.node 255 (.node 253 (.leaf 195) (.node 254 (.leaf 225) (.leaf 269))) (.node 256 (.leaf 311) (.node 257 (.leaf 371) (.leaf 427)))) (.node 261 (.node 259 (.leaf 505) (.node 260 (.leaf 583) (.leaf 688))) (.node 262 (.leaf 791) (.node 263 (.leaf 928) (.leaf 1067)))))) (.node 276 (.node 270 (.node 267 (.node 265 (.leaf 1248) (.node 266 (.leaf 1434) (.leaf 1668))) (.node 268 (.leaf 1914) (.node 269 (.leaf 2223) (.leaf 2546)))) (.node 273 (.node 271 (.leaf 2945) (.node 272 (.leaf 3370) (.leaf 3889))) (.node 274 (.leaf 4443) (.node 275 (.leaf 5113) (.leaf 1))))) (.node 282 (.node 279 (.node 277 (.leaf 0) (.node 278 (.leaf 0) (.leaf 0))) (.node 280 (.leaf 0) (.node 281 (.leaf 1) (.leaf 1)))) (.node 285 (.node 283 (.leaf 1) (.node 284 (.leaf 1) (.leaf 1))) (.node 286 (.leaf 2) (.node 287 (.leaf 2) (.leaf 3)))))))) (.node 336 (.node 312 (.node 300 (.node 294 (.node 291 (.node 289 (.leaf 3) (.node 290 (.leaf 4) (.leaf 5))) (.node 292 (.leaf 6) (.node 293 (.leaf 7) (.leaf 9)))) (.node 297 (.node 295 (.leaf 10) (.node 296 (.leaf 13) (.leaf 15))) (.node 298 (.leaf 18) (.node 299 (.leaf 21) (.leaf 26))))) (.node 306 (.node 303 (.node 301 (.leaf 30) (.node 302 (.leaf 36) (.leaf 42))) (.node 304 (.leaf 50) (.node 305 (.leaf 58) (.leaf 70)))) (.node 309 (.node 307 (.leaf 80) (.node 308 (.leaf 95) (.leaf 110))) (.node 310 (.leaf 129) (.node 311 (.leaf 150) (.leaf 176)))))) (.node 324 (.node 318 (.node 315 (.node 313 (.leaf 202) (.node 314 (.leaf 236) (.leaf 272))) (.node 316 (.leaf 317) (.node 317 (.leaf 364) (.leaf 423)))) (.node 321 (.node 319 (.leaf 484) (.node 320 (.leaf 560) (.leaf 643))) (.node 322 (.leaf 740) (.node 323 (.leaf 847) (.leaf 975))))) (.node 330 (.node 327 (.node 325 (.leaf 1112) (.node 326 (.leaf 1277) (.leaf 1456))) (.node 328 (.leaf 1666) (.node 329 (.leaf 1897) (.leaf 2168)))) (.node 333 (.node 331 (.leaf 1) (.node 332 (.leaf 0) (.leaf 0))) (.node 334 (.leaf 0) (.node 335 (.leaf 0) (.leaf 0))))))) (.node 360 (.node 348 (.node 342 (.node 339 (.node 337 (.leaf 1) (.node 338 (.leaf 1) (.leaf 1))) (.node 340 (.leaf 1) (.node 341 (.leaf 1) (.leaf 1)))) (.node 345 (.node 343 (.leaf 2) (.node 344 (.leaf 2) (.leaf 3))) (.node 346 (.leaf 3) (.node 347 (.leaf 4) (.leaf 4))))) (.node 354 (.node 351 (.node 349 (.leaf 6) (.node 350 (.leaf 6) (.leaf 8))) (.node 352 (.leaf 9) (.node 353 (.leaf 11) (.leaf 12)))) (.node 357 (.node 355 (.leaf 16) (.node 356 (.leaf 17) (.leaf 21))) (.node 358 (.leaf 24) (.node 359 (.leaf 29) (.leaf 32)))))) (.node 372 (.node 366 (.node 363 (.node 361 (.leaf 40) (.node 362 (.leaf 44) (.leaf 53))) (.node 364 (.leaf 60) (.node 365 (.leaf 71) (.leaf 80)))) (.node 369 (.node 367 (.leaf 96) (.node 368 (.leaf 107) (.leaf 126))) (.node 370 (.leaf 143) (.node 371 (.leaf 167) (.leaf 188))))) (.node 378 (.node 375 (.node 373 (.leaf 221) (.node 374 (.leaf 248) (.leaf 288))) (.node 376 (.leaf 326) (.node 377 (.leaf 376) (.leaf 424)))) (.node 381 (.node 379 (.leaf 491) (.node 380 (.leaf 552) (.leaf 634))) (.node 383 (.node 382 (.leaf 716) (.leaf 819)) (.node 384 (.leaf 922) (.leaf 1056))))))))))

def pGeKSub1 : NatTree :=
  (.node 577 (.node 481 (.node 433 (.node 409 (.node 397 (.node 391 (.node 388 (.node 386 (.leaf 1) (.node 387 (.leaf 0) (.leaf 0))) (.node 389 (.leaf 0) (.node 390 (.leaf 0) (.leaf 0)))) (.node 394 (.node 392 (.leaf 0) (.node 393 (.leaf 1) (.leaf 1))) (.node 395 (.leaf 1) (.node 396 (.leaf 1) (.leaf 1))))) (.node 403 (.node 400 (.node 398 (.leaf 1) (.node 399 (.leaf 1) (.leaf 2))) (.node 401 (.leaf 2) (.node 402 (.leaf 3) (.leaf 3)))) (.node 406 (.node 404 (.leaf 4) (.node 405 (.leaf 4) (.leaf 5))) (.node 407 (.leaf 6) (.node 408 (.leaf 7) (.leaf 8)))))) (.node 421 (.node 415 (.node 412 (.node 410 (.leaf 10) (.node 411 (.leaf 11) (.leaf 13))) (.node 413 (.leaf 15) (.node 414 (.leaf 18) (.leaf 20)))) (.node 418 (.node 416 (.leaf 24) (.node 417 (.leaf 27) (.leaf 32))) (.node 419 (.leaf 36) (.node 420 (.leaf 42) (.leaf 48))))) (.node 427 (.node 424 (.node 422 (.leaf 56) (.node 423 (.leaf 63) (.leaf 73))) (.node 425 (.leaf 83) (.node 426 (.leaf 96) (.leaf 108)))) (.node 430 (.node 428 (.leaf 125) (.node 429 (.leaf 141) (.leaf 162))) (.node 431 (.leaf 183) (.node 432 (.leaf 209) (.leaf 236))))))) (.node 457 (.node 445 (.node 439 (.node 436 (.node 434 (.leaf 270) (.node 435 (.leaf 304) (.leaf 346))) (.node 437 (.leaf 390) (.node 438 (.leaf 443) (.leaf 498)))) (.node 442 (.node 440 (.leaf 565) (.node 441 (.leaf 1) (.leaf 0))) (.node 443 (.leaf 0) (.node 444 (.leaf 0) (.leaf 0))))) (.node 451 (.node 448 (.node 446 (.leaf 0) (.node 447 (.leaf 0) (.leaf 0))) (.node 449 (.leaf 1) (.node 450 (.leaf 1) (.leaf 1)))) (.node 454 (.node 452 (.leaf 1) (.node 453 (.leaf 1) (.leaf 1))) (.node 455 (.leaf 1) (.node 456 (.leaf 1) (.leaf 2)))))) (.node 469 (.node 463 (.node 460 (.node 458 (.leaf 2) (.node 459 (.leaf 3) (.leaf 3))) (.node 461 (.leaf 4) (.node 462 (.leaf 4) (.leaf 5)))) (.node 466 (.node 464 (.leaf 5) (.node 465 (.leaf 7) (.leaf 7))) (.node 467 (.leaf 9) (.node 468 (.leaf 10) (.leaf 12))))) (.node 475 (.node 472 (.node 470 (.leaf 13) (.node 471 (.leaf 16) (.leaf 17))) (.node 473 (.leaf 21) (.node 474 (.leaf 23) (.leaf 27)))) (.node 478 (.node 476 (.leaf 30) (.node 477 (.leaf 36) (.leaf 39))) (.node 479 (.leaf 46) (.node 480 (.leaf 51) (.leaf 60)))))))) (.node 529 (.node 505 (.node 493 (.node 487 (.node 484 (.node 482 (.leaf 66) (.node 483 (.leaf 77) (.leaf 85))) (.node 485 (.leaf 99) (.node 486 (.leaf 110) (.leaf 126)))) (.node 490 (.node 488 (.leaf 140) (.node 489 (.leaf 162) (.leaf 179))) (.node 491 (.leaf 205) (.node 492 (.leaf 228) (.leaf 260))))) (.node 499 (.node 496 (.node 494 (.leaf 289) (.node 495 (.leaf 329) (.leaf 1))) (.node 497 (.leaf 0) (.node 498 (.leaf 0) (.leaf 0)))) (.node 502 (.node 500 (.leaf 0) (.node 501 (.leaf 0) (.leaf 0))) (.node 503 (.leaf 0) (.node 504 (.leaf 0) (.leaf 1)))))) (.node 517 (.node 511 (.node 508 (.node 506 (.leaf 1) (.node 507 (.leaf 1) (.leaf 1))) (.node 509 (.leaf 1) (.node 510 (.leaf 1) (.leaf 1)))) (.node 514 (.node 512 (.leaf 1) (.node 513 (.leaf 1) (.leaf 2))) (.node 515 (.leaf 2) (.node 516 (.leaf 3) (.leaf 3))))) (.node 523 (.node 520 (.node 518 (.leaf 4) (.node 519 (.leaf 4) (.leaf 5))) (.node 521 (.leaf 5) (.node 522 (.leaf 6) (.leaf 7)))) (.node 526 (.node 524 (.leaf 8) (.node 525 (.leaf 9) (.leaf 11))) (.node 527 (.leaf 12) (.node 528 (.leaf 14) (.leaf 16))))))) (.node 553 (.node 541 (.node 535 (.node 532 (.node 530 (.leaf 18) (.node 531 (.leaf 20) (.leaf 24))) (.node 533 (.leaf 26) (.node 534 (.leaf 30) (.leaf 34)))) (.node 538 (.node 536 (.leaf 39) (.node 537 (.leaf 43) (.leaf 50))) (.node 539 (.leaf 55) (.node 540 (.leaf 63) (.leaf 71))))) (.node 547 (.node 544 (.node 542 (.leaf 80) (.node 543 (.leaf 89) (.leaf 102))) (.node 545 (.leaf 113) (.node 546 (.leaf 128) (.leaf 143)))) (.node 550 (.node 548 (.leaf 161) (.node 549 (.leaf 179) (.leaf 203))) (.node 551 (.leaf 1) (.node 552 (.leaf 0) (.leaf 0)))))) (.node 565 (.node 559 (.node 556 (.node 554 (.leaf 0) (.node 555 (.leaf 0) (.leaf 0))) (.node 557 (.leaf 0) (.node 558 (.leaf 0) (.leaf 0)))) (.node 562 (.node 560 (.leaf 0) (.node 561 (.leaf 1) (.leaf 1))) (.node 563 (.leaf 1) (.node 564 (.leaf 1) (.leaf 1))))) (.node 571 (.node 568 (.node 566 (.leaf 1) (.node 567 (.leaf 1) (.leaf 1))) (.node 569 (.leaf 1) (.node 570 (.leaf 1) (.leaf 2)))) (.node 574 (.node 572 (.leaf 2) (.node 573 (.leaf 3) (.leaf 3))) (.node 575 (.leaf 4) (.node 576 (.leaf 4) (.leaf 5))))))))) (.node 673 (.node 625 (.node 601 (.node 589 (.node 583 (.node 580 (.node 578 (.leaf 5) (.node 579 (.leaf 6) (.leaf 6))) (.node 581 (.leaf 8) (.node 582 (.leaf 8) (.leaf 10)))) (.node 586 (.node 584 (.leaf 11) (.node 585 (.leaf 13) (.leaf 14))) (.node 587 (.leaf 17) (.node 588 (.leaf 18) (.leaf 21))))) (.node 595 (.node 592 (.node 590 (.leaf 23) (.node 591 (.leaf 27) (.leaf 29))) (.node 593 (.leaf 34) (.node 594 (.leaf 37) (.leaf 43)))) (.node 598 (.node 596 (.leaf 47) (.node 597 (.leaf 54) (.leaf 59))) (.node 599 (.leaf 68) (.node 600 (.leaf 74) (.leaf 85)))))) (.node 613 (.node 607 (.node 604 (.node 602 (.leaf 93) (.node 603 (.leaf 106) (.leaf 116))) (.node 605 (.leaf 132) (.node 606 (.leaf 1) (.leaf 0)))) (.node 610 (.node 608 (.leaf 0) (.node 609 (.leaf 0) (.leaf 0))) (.node 611 (.leaf 0) (.node 612 (.leaf 0) (.leaf 0))))) (.node 619 (.node 616 (.node 614 (.leaf 0) (.node 615 (.leaf 0) (.leaf 0))) (.node 617 (.leaf 1) (.node 618 (.leaf 1) (.leaf 1)))) (.node 622 (.node 620 (.leaf 1) (.node 621 (.leaf 1) (.leaf 1))) (.node 623 (.leaf 1) (.node 624 (.leaf 1) (.leaf 1))))))) (.node 649 (.node 637 (.node 631 (.node 628 (.node 626 (.leaf 1) (.node 627 (.leaf 1) (.leaf 2))) (.node 629 (.leaf 2) (.node 630 (.leaf 3) (.leaf 3)))) (.node 634 (.node 632 (.leaf 4) (.node 633 (.leaf 4) (.leaf 5))) (.node 635 (.leaf 5) (.node 636 (.leaf 6) (.leaf 6))))) (.node 643 (.node 640 (.node 638 (.leaf 7) (.node 639 (.leaf 8) (.leaf 9))) (.node 641 (.leaf 10) (.node 642 (.leaf 12) (.leaf 13)))) (.node 646 (.node 644 (.leaf 15) (.node 645 (.leaf 17) (.leaf 19))) (.node 647 (.leaf 21) (.node 648 (.leaf 24) (.leaf 26)))))) (.node 661 (.node 655 (.node 652 (.node 650 (.leaf 30) (.node 651 (.leaf 33) (.leaf 37))) (.node 653 (.leaf 41) (.node 654 (.leaf 47) (.leaf 51)))) (.node 658 (.node 656 (.leaf 58) (.node 657 (.leaf 64) (.leaf 72))) (.node 659 (.leaf 79) (.node 660 (.leaf 89) (.leaf 1))))) (.node 667 (.node 664 (.node 662 (.leaf 0) (.node 663 (.leaf 0) (.leaf 0))) (.node 665 (.leaf 0) (.node 666 (.leaf 0) (.leaf 0)))) (.node 670 (.node 668 (.leaf 0) (.node 669 (.leaf 0) (.leaf 0))) (.node 671 (.leaf 0) (.node 672 (.leaf 0) (.leaf 1)))))))) (.node 721 (.node 697 (.node 685 (.node 679 (.node 676 (.node 674 (.leaf 1) (.node 675 (.leaf 1) (.leaf 1))) (.node 677 (.leaf 1) (.node 678 (.leaf 1) (.leaf 1)))) (.node 682 (.node 680 (.leaf 1) (.node 681 (.leaf 1) (.leaf 1))) (.node 683 (.leaf 1) (.node 684 (.leaf 1) (.leaf 2))))) (.node 691 (.node 688 (.node 686 (.leaf 2) (.node 687 (.leaf 3) (.leaf 3))) (.node 689 (.leaf 4) (.node 690 (.leaf 4) (.leaf 5)))) (.node 694 (.node 692 (.leaf 5) (.node 693 (.leaf 6) (.leaf 6))) (.node 695 (.leaf 7) (.node 696 (.leaf 7) (.leaf 9)))))) (.node 709 (.node 703 (.node 700 (.node 698 (.leaf 9) (.node 699 (.leaf 11) (.leaf 12))) (.node 701 (.leaf 14) (.node 702 (.leaf 15) (.leaf 18)))) (.node 706 (.node 704 (.leaf 19) (.node 705 (.leaf 22) (.leaf 24))) (.node 707 (.leaf 27) (.node 708 (.leaf 29) (.leaf 34))))) (.node 715 (.node 712 (.node 710 (.leaf 36) (.node 711 (.leaf 41) (.leaf 45))) (.node 713 (.leaf 51) (.node 714 (.leaf 55) (.leaf 63)))) (.node 718 (.node 716 (.leaf 1) (.node 717 (.leaf 0) (.leaf 0))) (.node 719 (.leaf 0) (.node 720 (.leaf 0) (.leaf 0))))))) (.node 745 (.node 733 (.node 727 (.node 724 (.node 722 (.leaf 0) (.node 723 (.leaf 0) (.leaf 0))) (.node 725 (.leaf 0) (.node 726 (.leaf 0) (.leaf 0)))) (.node 730 (.node 728 (.leaf 0) (.node 729 (.leaf 1) (.leaf 1))) (.node 731 (.leaf 1) (.node 732 (.leaf 1) (.leaf 1))))) (.node 739 (.node 736 (.node 734 (.leaf 1) (.node 735 (.leaf 1) (.leaf 1))) (.node 737 (.leaf 1) (.node 738 (.leaf 1) (.leaf 1)))) (.node 742 (.node 740 (.leaf 1) (.node 741 (.leaf 1) (.leaf 2))) (.node 743 (.leaf 2) (.node 744 (.leaf 3) (.leaf 3)))))) (.node 757 (.node 751 (.node 748 (.node 746 (.leaf 4) (.node 747 (.leaf 4) (.leaf 5))) (.node 749 (.leaf 5) (.node 750 (.leaf 6) (.leaf 6)))) (.node 754 (.node 752 (.leaf 7) (.node 753 (.leaf 7) (.leaf 8))) (.node 755 (.leaf 9) (.node 756 (.leaf 10) (.leaf 11))))) (.node 763 (.node 760 (.node 758 (.leaf 13) (.node 759 (.leaf 14) (.leaf 16))) (.node 761 (.leaf 18) (.node 762 (.leaf 20) (.leaf 22)))) (.node 766 (.node 764 (.leaf 25) (.node 765 (.leaf 27) (.leaf 30))) (.node 768 (.node 767 (.leaf 33) (.leaf 37)) (.node 769 (.leaf 40) (.leaf 45))))))))))

def pGeKSub2 : NatTree :=
  (.node 962 (.node 866 (.node 818 (.node 794 (.node 782 (.node 776 (.node 773 (.node 771 (.leaf 1) (.node 772 (.leaf 0) (.leaf 0))) (.node 774 (.leaf 0) (.node 775 (.leaf 0) (.leaf 0)))) (.node 779 (.node 777 (.leaf 0) (.node 778 (.leaf 0) (.leaf 0))) (.node 780 (.leaf 0) (.node 781 (.leaf 0) (.leaf 0))))) (.node 788 (.node 785 (.node 783 (.leaf 0) (.node 784 (.leaf 0) (.leaf 1))) (.node 786 (.leaf 1) (.node 787 (.leaf 1) (.leaf 1)))) (.node 791 (.node 789 (.leaf 1) (.node 790 (.leaf 1) (.leaf 1))) (.node 792 (.leaf 1) (.node 793 (.leaf 1) (.leaf 1)))))) (.node 806 (.node 800 (.node 797 (.node 795 (.leaf 1) (.node 796 (.leaf 1) (.leaf 1))) (.node 798 (.leaf 1) (.node 799 (.leaf 2) (.leaf 2)))) (.node 803 (.node 801 (.leaf 3) (.node 802 (.leaf 3) (.leaf 4))) (.node 804 (.leaf 4) (.node 805 (.leaf 5) (.leaf 5))))) (.node 812 (.node 809 (.node 807 (.leaf 6) (.node 808 (.leaf 6) (.leaf 7))) (.node 810 (.leaf 7) (.node 811 (.leaf 8) (.leaf 8)))) (.node 815 (.node 813 (.leaf 10) (.node 814 (.leaf 10) (.leaf 12))) (.node 816 (.leaf 13) (.node 817 (.leaf 15) (.leaf 16))))))) (.node 842 (.node 830 (.node 824 (.node 821 (.node 819 (.leaf 19) (.node 820 (.leaf 20) (.leaf 23))) (.node 822 (.leaf 25) (.node 823 (.leaf 28) (.leaf 30)))) (.node 827 (.node 825 (.leaf 34) (.node 826 (.leaf 1) (.leaf 0))) (.node 828 (.leaf 0) (.node 829 (.leaf 0) (.leaf 0))))) (.node 836 (.node 833 (.node 831 (.leaf 0) (.node 832 (.leaf 0) (.leaf 0))) (.node 834 (.leaf 0) (.node 835 (.leaf 0) (.leaf 0)))) (.node 839 (.node 837 (.leaf 0) (.node 838 (.leaf 0) (.leaf 0))) (.node 840 (.leaf 0) (.node 841 (.leaf 1) (.leaf 1)))))) (.node 854 (.node 848 (.node 845 (.node 843 (.leaf 1) (.node 844 (.leaf 1) (.leaf 1))) (.node 846 (.leaf 1) (.node 847 (.leaf 1) (.leaf 1)))) (.node 851 (.node 849 (.leaf 1) (.node 850 (.leaf 1) (.leaf 1))) (.node 852 (.leaf 1) (.node 853 (.leaf 1) (.leaf 1))))) (.node 860 (.node 857 (.node 855 (.leaf 1) (.node 856 (.leaf 2) (.leaf 2))) (.node 858 (.leaf 3) (.node 859 (.leaf 3) (.leaf 4)))) (.node 863 (.node 861 (.leaf 4) (.node 862 (.leaf 5) (.leaf 5))) (.node 864 (.leaf 6) (.node 865 (.leaf 6) (.leaf 7)))))))) (.node 914 (.node 890 (.node 878 (.node 872 (.node 869 (.node 867 (.leaf 7) (.node 868 (.leaf 8) (.leaf 8))) (.node 870 (.leaf 9) (.node 871 (.leaf 10) (.leaf 11)))) (.node 875 (.node 873 (.leaf 12) (.node 874 (.leaf 14) (.leaf 15))) (.node 876 (.leaf 17) (.node 877 (.leaf 19) (.leaf 21))))) (.node 884 (.node 881 (.node 879 (.leaf 23) (.node 880 (.leaf 26) (.leaf 1))) (.node 882 (.leaf 0) (.node 883 (.leaf 0) (.leaf 0)))) (.node 887 (.node 885 (.leaf 0) (.node 886 (.leaf 0) (.leaf 0))) (.node 888 (.leaf 0) (.node 889 (.leaf 0) (.leaf 0)))))) (.node 902 (.node 896 (.node 893 (.node 891 (.leaf 0) (.node 892 (.leaf 0) (.leaf 0))) (.node 894 (.leaf 0) (.node 895 (.leaf 0) (.leaf 0)))) (.node 899 (.node 897 (.leaf 1) (.node 898 (.leaf 1) (.leaf 1))) (.node 900 (.leaf 1) (.node 901 (.leaf 1) (.leaf 1))))) (.node 908 (.node 905 (.node 903 (.leaf 1) (.node 904 (.leaf 1) (.leaf 1))) (.node 906 (.leaf 1) (.node 907 (.leaf 1) (.leaf 1)))) (.node 911 (.node 909 (.leaf 1) (.node 910 (.leaf 1) (.leaf 1))) (.node 912 (.leaf 1) (.node 913 (.leaf 2) (.leaf 2))))))) (.node 938 (.node 926 (.node 920 (.node 917 (.node 915 (.leaf 3) (.node 916 (.leaf 3) (.leaf 4))) (.node 918 (.leaf 4) (.node 919 (.leaf 5) (.leaf 5)))) (.node 923 (.node 921 (.leaf 6) (.node 922 (.leaf 6) (.leaf 7))) (.node 924 (.leaf 7) (.node 925 (.leaf 8) (.leaf 8))))) (.node 932 (.node 929 (.node 927 (.leaf 9) (.node 928 (.leaf 9) (.leaf 11))) (.node 930 (.leaf 11) (.node 931 (.leaf 13) (.leaf 14)))) (.node 935 (.node 933 (.leaf 16) (.node 934 (.leaf 17) (.leaf 20))) (.node 936 (.leaf 1) (.node 937 (.leaf 0) (.leaf 0)))))) (.node 950 (.node 944 (.node 941 (.node 939 (.leaf 0) (.node 940 (.leaf 0) (.leaf 0))) (.node 942 (.leaf 0) (.node 943 (.leaf 0) (.leaf 0)))) (.node 947 (.node 945 (.leaf 0) (.node 946 (.leaf 0) (.leaf 0))) (.node 948 (.leaf 0) (.node 949 (.leaf 0) (.leaf 0))))) (.node 956 (.node 953 (.node 951 (.leaf 0) (.node 952 (.leaf 0) (.leaf 1))) (.node 954 (.leaf 1) (.node 955 (.leaf 1) (.leaf 1)))) (.node 959 (.node 957 (.leaf 1) (.node 958 (.leaf 1) (.leaf 1))) (.node 960 (.leaf 1) (.node 961 (.leaf 1) (.leaf 1))))))))) (.node 1058 (.node 1010 (.node 986 (.node 974 (.node 968 (.node 965 (.node 963 (.leaf 1) (.node 964 (.leaf 1) (.leaf 1))) (.node 966 (.leaf 1) (.node 967 (.leaf 1) (.leaf 1)))) (.node 971 (.node 969 (.leaf 1) (.node 970 (.leaf 2) (.leaf 2))) (.node 972 (.leaf 3) (.node 973 (.leaf 3) (.leaf 4))))) (.node 980 (.node 977 (.node 975 (.leaf 4) (.node 976 (.leaf 5) (.leaf 5))) (.node 978 (.leaf 6) (.node 979 (.leaf 6) (.leaf 7)))) (.node 983 (.node 981 (.leaf 7) (.node 982 (.leaf 8) (.leaf 8))) (.node 984 (.leaf 9) (.node 985 (.leaf 9) (.leaf 10)))))) (.node 998 (.node 992 (.node 989 (.node 987 (.leaf 11) (.node 988 (.leaf 12) (.leaf 13))) (.node 990 (.leaf 15) (.node 991 (.leaf 1) (.leaf 0)))) (.node 995 (.node 993 (.leaf 0) (.node 994 (.leaf 0) (.leaf 0))) (.node 996 (.leaf 0) (.node 997 (.leaf 0) (.leaf 0))))) (.node 1004 (.node 1001 (.node 999 (.leaf 0) (.node 1000 (.leaf 0) (.leaf 0))) (.node 1002 (.leaf 0) (.node 1003 (.leaf 0) (.leaf 0)))) (.node 1007 (.node 1005 (.leaf 0) (.node 1006 (.leaf 0) (.leaf 0))) (.node 1008 (.leaf 0) (.node 1009 (.leaf 1) (.leaf 1))))))) (.node 1034 (.node 1022 (.node 1016 (.node 1013 (.node 1011 (.leaf 1) (.node 1012 (.leaf 1) (.leaf 1))) (.node 1014 (.leaf 1) (.node 1015 (.leaf 1) (.leaf 1)))) (.node 1019 (.node 1017 (.leaf 1) (.node 1018 (.leaf 1) (.leaf 1))) (.node 1020 (.leaf 1) (.node 1021 (.leaf 1) (.leaf 1))))) (.node 1028 (.node 1025 (.node 1023 (.leaf 1) (.node 1024 (.leaf 1) (.leaf 1))) (.node 1026 (.leaf 1) (.node 1027 (.leaf 2) (.leaf 2)))) (.node 1031 (.node 1029 (.leaf 3) (.node 1030 (.leaf 3) (.leaf 4))) (.node 1032 (.leaf 4) (.node 1033 (.leaf 5) (.leaf 5)))))) (.node 1046 (.node 1040 (.node 1037 (.node 1035 (.leaf 6) (.node 1036 (.leaf 6) (.leaf 7))) (.node 1038 (.leaf 7) (.node 1039 (.leaf 8) (.leaf 8)))) (.node 1043 (.node 1041 (.leaf 9) (.node 1042 (.leaf 9) (.leaf 10))) (.node 1044 (.leaf 10) (.node 1045 (.leaf 12) (.leaf 1))))) (.node 1052 (.node 1049 (.node 1047 (.leaf 0) (.node 1048 (.leaf 0) (.leaf 0))) (.node 1050 (.leaf 0) (.node 1051 (.leaf 0) (.leaf 0)))) (.node 1055 (.node 1053 (.leaf 0) (.node 1054 (.leaf 0) (.leaf 0))) (.node 1056 (.leaf 0) (.node 1057 (.leaf 0) (.leaf 0)))))))) (.node 1106 (.node 1082 (.node 1070 (.node 1064 (.node 1061 (.node 1059 (.leaf 0) (.node 1060 (.leaf 0) (.leaf 0))) (.node 1062 (.leaf 0) (.node 1063 (.leaf 0) (.leaf 0)))) (.node 1067 (.node 1065 (.leaf 1) (.node 1066 (.leaf 1) (.leaf 1))) (.node 1068 (.leaf 1) (.node 1069 (.leaf 1) (.leaf 1))))) (.node 1076 (.node 1073 (.node 1071 (.leaf 1) (.node 1072 (.leaf 1) (.leaf 1))) (.node 1074 (.leaf 1) (.node 1075 (.leaf 1) (.leaf 1)))) (.node 1079 (.node 1077 (.leaf 1) (.node 1078 (.leaf 1) (.leaf 1))) (.node 1080 (.leaf 1) (.node 1081 (.leaf 1) (.leaf 1)))))) (.node 1094 (.node 1088 (.node 1085 (.node 1083 (.leaf 1) (.node 1084 (.leaf 2) (.leaf 2))) (.node 1086 (.leaf 3) (.node 1087 (.leaf 3) (.leaf 4)))) (.node 1091 (.node 1089 (.leaf 4) (.node 1090 (.leaf 5) (.leaf 5))) (.node 1092 (.leaf 6) (.node 1093 (.leaf 6) (.leaf 7))))) (.node 1100 (.node 1097 (.node 1095 (.leaf 7) (.node 1096 (.leaf 8) (.leaf 8))) (.node 1098 (.leaf 9) (.node 1099 (.leaf 9) (.leaf 10)))) (.node 1103 (.node 1101 (.leaf 1) (.node 1102 (.leaf 0) (.leaf 0))) (.node 1104 (.leaf 0) (.node 1105 (.leaf 0) (.leaf 0))))))) (.node 1130 (.node 1118 (.node 1112 (.node 1109 (.node 1107 (.leaf 0) (.node 1108 (.leaf 0) (.leaf 0))) (.node 1110 (.leaf 0) (.node 1111 (.leaf 0) (.leaf 0)))) (.node 1115 (.node 1113 (.leaf 0) (.node 1114 (.leaf 0) (.leaf 0))) (.node 1116 (.leaf 0) (.node 1117 (.leaf 0) (.leaf 0))))) (.node 1124 (.node 1121 (.node 1119 (.leaf 0) (.node 1120 (.leaf 0) (.leaf 1))) (.node 1122 (.leaf 1) (.node 1123 (.leaf 1) (.leaf 1)))) (.node 1127 (.node 1125 (.leaf 1) (.node 1126 (.leaf 1) (.leaf 1))) (.node 1128 (.leaf 1) (.node 1129 (.leaf 1) (.leaf 1)))))) (.node 1142 (.node 1136 (.node 1133 (.node 1131 (.leaf 1) (.node 1132 (.leaf 1) (.leaf 1))) (.node 1134 (.leaf 1) (.node 1135 (.leaf 1) (.leaf 1)))) (.node 1139 (.node 1137 (.leaf 1) (.node 1138 (.leaf 1) (.leaf 1))) (.node 1140 (.leaf 1) (.node 1141 (.leaf 2) (.leaf 2))))) (.node 1148 (.node 1145 (.node 1143 (.leaf 3) (.node 1144 (.leaf 3) (.leaf 4))) (.node 1146 (.leaf 4) (.node 1147 (.leaf 5) (.leaf 5)))) (.node 1151 (.node 1149 (.leaf 6) (.node 1150 (.leaf 6) (.leaf 7))) (.node 1153 (.node 1152 (.leaf 7) (.leaf 8)) (.node 1154 (.leaf 8) (.leaf 9))))))))))

def pGeKSub3 : NatTree :=
  (.node 1347 (.node 1251 (.node 1203 (.node 1179 (.node 1167 (.node 1161 (.node 1158 (.node 1156 (.leaf 1) (.node 1157 (.leaf 0) (.leaf 0))) (.node 1159 (.leaf 0) (.node 1160 (.leaf 0) (.leaf 0)))) (.node 1164 (.node 1162 (.leaf 0) (.node 1163 (.leaf 0) (.leaf 0))) (.node 1165 (.leaf 0) (.node 1166 (.leaf 0) (.leaf 0))))) (.node 1173 (.node 1170 (.node 1168 (.leaf 0) (.node 1169 (.leaf 0) (.leaf 0))) (.node 1171 (.leaf 0) (.node 1172 (.leaf 0) (.leaf 0)))) (.node 1176 (.node 1174 (.leaf 0) (.node 1175 (.leaf 0) (.leaf 0))) (.node 1177 (.leaf 1) (.node 1178 (.leaf 1) (.leaf 1)))))) (.node 1191 (.node 1185 (.node 1182 (.node 1180 (.leaf 1) (.node 1181 (.leaf 1) (.leaf 1))) (.node 1183 (.leaf 1) (.node 1184 (.leaf 1) (.leaf 1)))) (.node 1188 (.node 1186 (.leaf 1) (.node 1187 (.leaf 1) (.leaf 1))) (.node 1189 (.leaf 1) (.node 1190 (.leaf 1) (.leaf 1))))) (.node 1197 (.node 1194 (.node 1192 (.leaf 1) (.node 1193 (.leaf 1) (.leaf 1))) (.node 1195 (.leaf 1) (.node 1196 (.leaf 1) (.leaf 1)))) (.node 1200 (.node 1198 (.leaf 2) (.node 1199 (.leaf 2) (.leaf 3))) (.node 1201 (.leaf 3) (.node 1202 (.leaf 4) (.leaf 4))))))) (.node 1227 (.node 1215 (.node 1209 (.node 1206 (.node 1204 (.leaf 5) (.node 1205 (.leaf 5) (.leaf 6))) (.node 1207 (.leaf 6) (.node 1208 (.leaf 7) (.leaf 7)))) (.node 1212 (.node 1210 (.leaf 8) (.node 1211 (.leaf 1) (.leaf 0))) (.node 1213 (.leaf 0) (.node 1214 (.leaf 0) (.leaf 0))))) (.node 1221 (.node 1218 (.node 1216 (.leaf 0) (.node 1217 (.leaf 0) (.leaf 0))) (.node 1219 (.leaf 0) (.node 1220 (.leaf 0) (.leaf 0)))) (.node 1224 (.node 1222 (.leaf 0) (.node 1223 (.leaf 0) (.leaf 0))) (.node 1225 (.leaf 0) (.node 1226 (.leaf 0) (.leaf 0)))))) (.node 1239 (.node 1233 (.node 1230 (.node 1228 (.leaf 0) (.node 1229 (.leaf 0) (.leaf 0))) (.node 1231 (.leaf 0) (.node 1232 (.leaf 0) (.leaf 1)))) (.node 1236 (.node 1234 (.leaf 1) (.node 1235 (.leaf 1) (.leaf 1))) (.node 1237 (.leaf 1) (.node 1238 (.leaf 1) (.leaf 1))))) (.node 1245 (.node 1242 (.node 1240 (.leaf 1) (.node 1241 (.leaf 1) (.leaf 1))) (.node 1243 (.leaf 1) (.node 1244 (.leaf 1) (.leaf 1)))) (.node 1248 (.node 1246 (.leaf 1) (.node 1247 (.leaf 1) (.leaf 1))) (.node 1249 (.leaf 1) (.node 1250 (.leaf 1) (.leaf 1)))))))) (.node 1299 (.node 1275 (.node 1263 (.node 1257 (.node 1254 (.node 1252 (.leaf 1) (.node 1253 (.leaf 1) (.leaf 1))) (.node 1255 (.leaf 2) (.node 1256 (.leaf 2) (.leaf 3)))) (.node 1260 (.node 1258 (.leaf 3) (.node 1259 (.leaf 4) (.leaf 4))) (.node 1261 (.leaf 5) (.node 1262 (.leaf 5) (.leaf 6))))) (.node 1269 (.node 1266 (.node 1264 (.leaf 6) (.node 1265 (.leaf 7) (.leaf 1))) (.node 1267 (.leaf 0) (.node 1268 (.leaf 0) (.leaf 0)))) (.node 1272 (.node 1270 (.leaf 0) (.node 1271 (.leaf 0) (.leaf 0))) (.node 1273 (.leaf 0) (.node 1274 (.leaf 0) (.leaf 0)))))) (.node 1287 (.node 1281 (.node 1278 (.node 1276 (.leaf 0) (.node 1277 (.leaf 0) (.leaf 0))) (.node 1279 (.leaf 0) (.node 1280 (.leaf 0) (.leaf 0)))) (.node 1284 (.node 1282 (.leaf 0) (.node 1283 (.leaf 0) (.leaf 0))) (.node 1285 (.leaf 0) (.node 1286 (.leaf 0) (.leaf 0))))) (.node 1293 (.node 1290 (.node 1288 (.leaf 0) (.node 1289 (.leaf 1) (.leaf 1))) (.node 1291 (.leaf 1) (.node 1292 (.leaf 1) (.leaf 1)))) (.node 1296 (.node 1294 (.leaf 1) (.node 1295 (.leaf 1) (.leaf 1))) (.node 1297 (.leaf 1) (.node 1298 (.leaf 1) (.leaf 1))))))) (.node 1323 (.node 1311 (.node 1305 (.node 1302 (.node 1300 (.leaf 1) (.node 1301 (.leaf 1) (.leaf 1))) (.node 1303 (.leaf 1) (.node 1304 (.leaf 1) (.leaf 1)))) (.node 1308 (.node 1306 (.leaf 1) (.node 1307 (.leaf 1) (.leaf 1))) (.node 1309 (.leaf 1) (.node 1310 (.leaf 1) (.leaf 1))))) (.node 1317 (.node 1314 (.node 1312 (.leaf 2) (.node 1313 (.leaf 2) (.leaf 3))) (.node 1315 (.leaf 3) (.node 1316 (.leaf 4) (.leaf 4)))) (.node 1320 (.node 1318 (.leaf 5) (.node 1319 (.leaf 5) (.leaf 6))) (.node 1321 (.leaf 1) (.node 1322 (.leaf 0) (.leaf 0)))))) (.node 1335 (.node 1329 (.node 1326 (.node 1324 (.leaf 0) (.node 1325 (.leaf 0) (.leaf 0))) (.node 1327 (.leaf 0) (.node 1328 (.leaf 0) (.leaf 0)))) (.node 1332 (.node 1330 (.leaf 0) (.node 1331 (.leaf 0) (.leaf 0))) (.node 1333 (.leaf 0) (.node 1334 (.leaf 0) (.leaf 0))))) (.node 1341 (.node 1338 (.node 1336 (.leaf 0) (.node 1337 (.leaf 0) (.leaf 0))) (.node 1339 (.leaf 0) (.node 1340 (.leaf 0) (.leaf 0)))) (.node 1344 (.node 1342 (.leaf 0) (.node 1343 (.leaf 0) (.leaf 0))) (.node 1345 (.leaf 1) (.node 1346 (.leaf 1) (.leaf 1))))))))) (.node 1443 (.node 1395 (.node 1371 (.node 1359 (.node 1353 (.node 1350 (.node 1348 (.leaf 1) (.node 1349 (.leaf 1) (.leaf 1))) (.node 1351 (.leaf 1) (.node 1352 (.leaf 1) (.leaf 1)))) (.node 1356 (.node 1354 (.leaf 1) (.node 1355 (.leaf 1) (.leaf 1))) (.node 1357 (.leaf 1) (.node 1358 (.leaf 1) (.leaf 1))))) (.node 1365 (.node 1362 (.node 1360 (.leaf 1) (.node 1361 (.leaf 1) (.leaf 1))) (.node 1363 (.leaf 1) (.node 1364 (.leaf 1) (.leaf 1)))) (.node 1368 (.node 1366 (.leaf 1) (.node 1367 (.leaf 1) (.leaf 1))) (.node 1369 (.leaf 2) (.node 1370 (.leaf 2) (.leaf 3)))))) (.node 1383 (.node 1377 (.node 1374 (.node 1372 (.leaf 3) (.node 1373 (.leaf 4) (.leaf 4))) (.node 1375 (.leaf 5) (.node 1376 (.leaf 1) (.leaf 0)))) (.node 1380 (.node 1378 (.leaf 0) (.node 1379 (.leaf 0) (.leaf 0))) (.node 1381 (.leaf 0) (.node 1382 (.leaf 0) (.leaf 0))))) (.node 1389 (.node 1386 (.node 1384 (.leaf 0) (.node 1385 (.leaf 0) (.leaf 0))) (.node 1387 (.leaf 0) (.node 1388 (.leaf 0) (.leaf 0)))) (.node 1392 (.node 1390 (.leaf 0) (.node 1391 (.leaf 0) (.leaf 0))) (.node 1393 (.leaf 0) (.node 1394 (.leaf 0) (.leaf 0))))))) (.node 1419 (.node 1407 (.node 1401 (.node 1398 (.node 1396 (.leaf 0) (.node 1397 (.leaf 0) (.leaf 0))) (.node 1399 (.leaf 0) (.node 1400 (.leaf 0) (.leaf 1)))) (.node 1404 (.node 1402 (.leaf 1) (.node 1403 (.leaf 1) (.leaf 1))) (.node 1405 (.leaf 1) (.node 1406 (.leaf 1) (.leaf 1))))) (.node 1413 (.node 1410 (.node 1408 (.leaf 1) (.node 1409 (.leaf 1) (.leaf 1))) (.node 1411 (.leaf 1) (.node 1412 (.leaf 1) (.leaf 1)))) (.node 1416 (.node 1414 (.leaf 1) (.node 1415 (.leaf 1) (.leaf 1))) (.node 1417 (.leaf 1) (.node 1418 (.leaf 1) (.leaf 1)))))) (.node 1431 (.node 1425 (.node 1422 (.node 1420 (.leaf 1) (.node 1421 (.leaf 1) (.leaf 1))) (.node 1423 (.leaf 1) (.node 1424 (.leaf 1) (.leaf 1)))) (.node 1428 (.node 1426 (.leaf 2) (.node 1427 (.leaf 2) (.leaf 3))) (.node 1429 (.leaf 3) (.node 1430 (.leaf 4) (.leaf 1))))) (.node 1437 (.node 1434 (.node 1432 (.leaf 0) (.node 1433 (.leaf 0) (.leaf 0))) (.node 1435 (.leaf 0) (.node 1436 (.leaf 0) (.leaf 0)))) (.node 1440 (.node 1438 (.leaf 0) (.node 1439 (.leaf 0) (.leaf 0))) (.node 1441 (.leaf 0) (.node 1442 (.leaf 0) (.leaf 0)))))))) (.node 1491 (.node 1467 (.node 1455 (.node 1449 (.node 1446 (.node 1444 (.leaf 0) (.node 1445 (.leaf 0) (.leaf 0))) (.node 1447 (.leaf 0) (.node 1448 (.leaf 0) (.leaf 0)))) (.node 1452 (.node 1450 (.leaf 0) (.node 1451 (.leaf 0) (.leaf 0))) (.node 1453 (.leaf 0) (.node 1454 (.leaf 0) (.leaf 0))))) (.node 1461 (.node 1458 (.node 1456 (.leaf 0) (.node 1457 (.leaf 1) (.leaf 1))) (.node 1459 (.leaf 1) (.node 1460 (.leaf 1) (.leaf 1)))) (.node 1464 (.node 1462 (.leaf 1) (.node 1463 (.leaf 1) (.leaf 1))) (.node 1465 (.leaf 1) (.node 1466 (.leaf 1) (.leaf 1)))))) (.node 1479 (.node 1473 (.node 1470 (.node 1468 (.leaf 1) (.node 1469 (.leaf 1) (.leaf 1))) (.node 1471 (.leaf 1) (.node 1472 (.leaf 1) (.leaf 1)))) (.node 1476 (.node 1474 (.leaf 1) (.node 1475 (.leaf 1) (.leaf 1))) (.node 1477 (.leaf 1) (.node 1478 (.leaf 1) (.leaf 1))))) (.node 1485 (.node 1482 (.node 1480 (.leaf 1) (.node 1481 (.leaf 1) (.leaf 1))) (.node 1483 (.leaf 2) (.node 1484 (.leaf 2) (.leaf 3)))) (.node 1488 (.node 1486 (.leaf 1) (.node 1487 (.leaf 0) (.leaf 0))) (.node 1489 (.leaf 0) (.node 1490 (.leaf 0) (.leaf 0))))))) (.node 1515 (.node 1503 (.node 1497 (.node 1494 (.node 1492 (.leaf 0) (.node 1493 (.leaf 0) (.leaf 0))) (.node 1495 (.leaf 0) (.node 1496 (.leaf 0) (.leaf 0)))) (.node 1500 (.node 1498 (.leaf 0) (.node 1499 (.leaf 0) (.leaf 0))) (.node 1501 (.leaf 0) (.node 1502 (.leaf 0) (.leaf 0))))) (.node 1509 (.node 1506 (.node 1504 (.leaf 0) (.node 1505 (.leaf 0) (.leaf 0))) (.node 1507 (.leaf 0) (.node 1508 (.leaf 0) (.leaf 0)))) (.node 1512 (.node 1510 (.leaf 0) (.node 1511 (.leaf 0) (.leaf 0))) (.node 1513 (.leaf 1) (.node 1514 (.leaf 1) (.leaf 1)))))) (.node 1527 (.node 1521 (.node 1518 (.node 1516 (.leaf 1) (.node 1517 (.leaf 1) (.leaf 1))) (.node 1519 (.leaf 1) (.node 1520 (.leaf 1) (.leaf 1)))) (.node 1524 (.node 1522 (.leaf 1) (.node 1523 (.leaf 1) (.leaf 1))) (.node 1525 (.leaf 1) (.node 1526 (.leaf 1) (.leaf 1))))) (.node 1533 (.node 1530 (.node 1528 (.leaf 1) (.node 1529 (.leaf 1) (.leaf 1))) (.node 1531 (.leaf 1) (.node 1532 (.leaf 1) (.leaf 1)))) (.node 1536 (.node 1534 (.leaf 1) (.node 1535 (.leaf 1) (.leaf 1))) (.node 1538 (.node 1537 (.leaf 1) (.leaf 1)) (.node 1539 (.leaf 1) (.leaf 2))))))))))

def pGeKSub4 : NatTree :=
  (.node 1732 (.node 1636 (.node 1588 (.node 1564 (.node 1552 (.node 1546 (.node 1543 (.node 1541 (.leaf 1) (.node 1542 (.leaf 0) (.leaf 0))) (.node 1544 (.leaf 0) (.node 1545 (.leaf 0) (.leaf 0)))) (.node 1549 (.node 1547 (.leaf 0) (.node 1548 (.leaf 0) (.leaf 0))) (.node 1550 (.leaf 0) (.node 1551 (.leaf 0) (.leaf 0))))) (.node 1558 (.node 1555 (.node 1553 (.leaf 0) (.node 1554 (.leaf 0) (.leaf 0))) (.node 1556 (.leaf 0) (.node 1557 (.leaf 0) (.leaf 0)))) (.node 1561 (.node 1559 (.leaf 0) (.node 1560 (.leaf 0) (.leaf 0))) (.node 1562 (.leaf 0) (.node 1563 (.leaf 0) (.leaf 0)))))) (.node 1576 (.node 1570 (.node 1567 (.node 1565 (.leaf 0) (.node 1566 (.leaf 0) (.leaf 0))) (.node 1568 (.leaf 0) (.node 1569 (.leaf 1) (.leaf 1)))) (.node 1573 (.node 1571 (.leaf 1) (.node 1572 (.leaf 1) (.leaf 1))) (.node 1574 (.leaf 1) (.node 1575 (.leaf 1) (.leaf 1))))) (.node 1582 (.node 1579 (.node 1577 (.leaf 1) (.node 1578 (.leaf 1) (.leaf 1))) (.node 1580 (.leaf 1) (.node 1581 (.leaf 1) (.leaf 1)))) (.node 1585 (.node 1583 (.leaf 1) (.node 1584 (.leaf 1) (.leaf 1))) (.node 1586 (.leaf 1) (.node 1587 (.leaf 1) (.leaf 1))))))) (.node 1612 (.node 1600 (.node 1594 (.node 1591 (.node 1589 (.leaf 1) (.node 1590 (.leaf 1) (.leaf 1))) (.node 1592 (.leaf 1) (.node 1593 (.leaf 1) (.leaf 1)))) (.node 1597 (.node 1595 (.leaf 1) (.node 1596 (.leaf 1) (.leaf 0))) (.node 1598 (.leaf 0) (.node 1599 (.leaf 0) (.leaf 0))))) (.node 1606 (.node 1603 (.node 1601 (.leaf 0) (.node 1602 (.leaf 0) (.leaf 0))) (.node 1604 (.leaf 0) (.node 1605 (.leaf 0) (.leaf 0)))) (.node 1609 (.node 1607 (.leaf 0) (.node 1608 (.leaf 0) (.leaf 0))) (.node 1610 (.leaf 0) (.node 1611 (.leaf 0) (.leaf 0)))))) (.node 1624 (.node 1618 (.node 1615 (.node 1613 (.leaf 0) (.node 1614 (.leaf 0) (.leaf 0))) (.node 1616 (.leaf 0) (.node 1617 (.leaf 0) (.leaf 0)))) (.node 1621 (.node 1619 (.leaf 0) (.node 1620 (.leaf 0) (.leaf 0))) (.node 1622 (.leaf 0) (.node 1623 (.leaf 0) (.leaf 0))))) (.node 1630 (.node 1627 (.node 1625 (.leaf 1) (.node 1626 (.leaf 1) (.leaf 1))) (.node 1628 (.leaf 1) (.node 1629 (.leaf 1) (.leaf 1)))) (.node 1633 (.node 1631 (.leaf 1) (.node 1632 (.leaf 1) (.leaf 1))) (.node 1634 (.leaf 1) (.node 1635 (.leaf 1) (.leaf 1)))))))) (.node 1684 (.node 1660 (.node 1648 (.node 1642 (.node 1639 (.node 1637 (.leaf 1) (.node 1638 (.leaf 1) (.leaf 1))) (.node 1640 (.leaf 1) (.node 1641 (.leaf 1) (.leaf 1)))) (.node 1645 (.node 1643 (.leaf 1) (.node 1644 (.leaf 1) (.leaf 1))) (.node 1646 (.leaf 1) (.node 1647 (.leaf 1) (.leaf 1))))) (.node 1654 (.node 1651 (.node 1649 (.leaf 1) (.node 1650 (.leaf 1) (.leaf 1))) (.node 1652 (.leaf 0) (.node 1653 (.leaf 0) (.leaf 0)))) (.node 1657 (.node 1655 (.leaf 0) (.node 1656 (.leaf 0) (.leaf 0))) (.node 1658 (.leaf 0) (.node 1659 (.leaf 0) (.leaf 0)))))) (.node 1672 (.node 1666 (.node 1663 (.node 1661 (.leaf 0) (.node 1662 (.leaf 0) (.leaf 0))) (.node 1664 (.leaf 0) (.node 1665 (.leaf 0) (.leaf 0)))) (.node 1669 (.node 1667 (.leaf 0) (.node 1668 (.leaf 0) (.leaf 0))) (.node 1670 (.leaf 0) (.node 1671 (.leaf 0) (.leaf 0))))) (.node 1678 (.node 1675 (.node 1673 (.leaf 0) (.node 1674 (.leaf 0) (.leaf 0))) (.node 1676 (.leaf 0) (.node 1677 (.leaf 0) (.leaf 0)))) (.node 1681 (.node 1679 (.leaf 0) (.node 1680 (.leaf 0) (.leaf 1))) (.node 1682 (.leaf 1) (.node 1683 (.leaf 1) (.leaf 1))))))) (.node 1708 (.node 1696 (.node 1690 (.node 1687 (.node 1685 (.leaf 1) (.node 1686 (.leaf 1) (.leaf 1))) (.node 1688 (.leaf 1) (.node 1689 (.leaf 1) (.leaf 1)))) (.node 1693 (.node 1691 (.leaf 1) (.node 1692 (.leaf 1) (.leaf 1))) (.node 1694 (.leaf 1) (.node 1695 (.leaf 1) (.leaf 1))))) (.node 1702 (.node 1699 (.node 1697 (.leaf 1) (.node 1698 (.leaf 1) (.leaf 1))) (.node 1700 (.leaf 1) (.node 1701 (.leaf 1) (.leaf 1)))) (.node 1705 (.node 1703 (.leaf 1) (.node 1704 (.leaf 1) (.leaf 1))) (.node 1706 (.leaf 1) (.node 1707 (.leaf 0) (.leaf 0)))))) (.node 1720 (.node 1714 (.node 1711 (.node 1709 (.leaf 0) (.node 1710 (.leaf 0) (.leaf 0))) (.node 1712 (.leaf 0) (.node 1713 (.leaf 0) (.leaf 0)))) (.node 1717 (.node 1715 (.leaf 0) (.node 1716 (.leaf 0) (.leaf 0))) (.node 1718 (.leaf 0) (.node 1719 (.leaf 0) (.leaf 0))))) (.node 1726 (.node 1723 (.node 1721 (.leaf 0) (.node 1722 (.leaf 0) (.leaf 0))) (.node 1724 (.leaf 0) (.node 1725 (.leaf 0) (.leaf 0)))) (.node 1729 (.node 1727 (.leaf 0) (.node 1728 (.leaf 0) (.leaf 0))) (.node 1730 (.leaf 0) (.node 1731 (.leaf 0) (.leaf 0))))))))) (.node 1828 (.node 1780 (.node 1756 (.node 1744 (.node 1738 (.node 1735 (.node 1733 (.leaf 0) (.node 1734 (.leaf 0) (.leaf 0))) (.node 1736 (.leaf 0) (.node 1737 (.leaf 1) (.leaf 1)))) (.node 1741 (.node 1739 (.leaf 1) (.node 1740 (.leaf 1) (.leaf 1))) (.node 1742 (.leaf 1) (.node 1743 (.leaf 1) (.leaf 1))))) (.node 1750 (.node 1747 (.node 1745 (.leaf 1) (.node 1746 (.leaf 1) (.leaf 1))) (.node 1748 (.leaf 1) (.node 1749 (.leaf 1) (.leaf 1)))) (.node 1753 (.node 1751 (.leaf 1) (.node 1752 (.leaf 1) (.leaf 1))) (.node 1754 (.leaf 1) (.node 1755 (.leaf 1) (.leaf 1)))))) (.node 1768 (.node 1762 (.node 1759 (.node 1757 (.leaf 1) (.node 1758 (.leaf 1) (.leaf 1))) (.node 1760 (.leaf 1) (.node 1761 (.leaf 1) (.leaf 0)))) (.node 1765 (.node 1763 (.leaf 0) (.node 1764 (.leaf 0) (.leaf 0))) (.node 1766 (.leaf 0) (.node 1767 (.leaf 0) (.leaf 0))))) (.node 1774 (.node 1771 (.node 1769 (.leaf 0) (.node 1770 (.leaf 0) (.leaf 0))) (.node 1772 (.leaf 0) (.node 1773 (.leaf 0) (.leaf 0)))) (.node 1777 (.node 1775 (.leaf 0) (.node 1776 (.leaf 0) (.leaf 0))) (.node 1778 (.leaf 0) (.node 1779 (.leaf 0) (.leaf 0))))))) (.node 1804 (.node 1792 (.node 1786 (.node 1783 (.node 1781 (.leaf 0) (.node 1782 (.leaf 0) (.leaf 0))) (.node 1784 (.leaf 0) (.node 1785 (.leaf 0) (.leaf 0)))) (.node 1789 (.node 1787 (.leaf 0) (.node 1788 (.leaf 0) (.leaf 0))) (.node 1790 (.leaf 0) (.node 1791 (.leaf 0) (.leaf 0))))) (.node 1798 (.node 1795 (.node 1793 (.leaf 1) (.node 1794 (.leaf 1) (.leaf 1))) (.node 1796 (.leaf 1) (.node 1797 (.leaf 1) (.leaf 1)))) (.node 1801 (.node 1799 (.leaf 1) (.node 1800 (.leaf 1) (.leaf 1))) (.node 1802 (.leaf 1) (.node 1803 (.leaf 1) (.leaf 1)))))) (.node 1816 (.node 1810 (.node 1807 (.node 1805 (.leaf 1) (.node 1806 (.leaf 1) (.leaf 1))) (.node 1808 (.leaf 1) (.node 1809 (.leaf 1) (.leaf 1)))) (.node 1813 (.node 1811 (.leaf 1) (.node 1812 (.leaf 1) (.leaf 1))) (.node 1814 (.leaf 1) (.node 1815 (.leaf 1) (.leaf 1))))) (.node 1822 (.node 1819 (.node 1817 (.leaf 0) (.node 1818 (.leaf 0) (.leaf 0))) (.node 1820 (.leaf 0) (.node 1821 (.leaf 0) (.leaf 0)))) (.node 1825 (.node 1823 (.leaf 0) (.node 1824 (.leaf 0) (.leaf 0))) (.node 1826 (.leaf 0) (.node 1827 (.leaf 0) (.leaf 0)))))))) (.node 1876 (.node 1852 (.node 1840 (.node 1834 (.node 1831 (.node 1829 (.leaf 0) (.node 1830 (.leaf 0) (.leaf 0))) (.node 1832 (.leaf 0) (.node 1833 (.leaf 0) (.leaf 0)))) (.node 1837 (.node 1835 (.leaf 0) (.node 1836 (.leaf 0) (.leaf 0))) (.node 1838 (.leaf 0) (.node 1839 (.leaf 0) (.leaf 0))))) (.node 1846 (.node 1843 (.node 1841 (.leaf 0) (.node 1842 (.leaf 0) (.leaf 0))) (.node 1844 (.leaf 0) (.node 1845 (.leaf 0) (.leaf 0)))) (.node 1849 (.node 1847 (.leaf 0) (.node 1848 (.leaf 0) (.leaf 1))) (.node 1850 (.leaf 1) (.node 1851 (.leaf 1) (.leaf 1)))))) (.node 1864 (.node 1858 (.node 1855 (.node 1853 (.leaf 1) (.node 1854 (.leaf 1) (.leaf 1))) (.node 1856 (.leaf 1) (.node 1857 (.leaf 1) (.leaf 1)))) (.node 1861 (.node 1859 (.leaf 1) (.node 1860 (.leaf 1) (.leaf 1))) (.node 1862 (.leaf 1) (.node 1863 (.leaf 1) (.leaf 1))))) (.node 1870 (.node 1867 (.node 1865 (.leaf 1) (.node 1866 (.leaf 1) (.leaf 1))) (.node 1868 (.leaf 1) (.node 1869 (.leaf 1) (.leaf 1)))) (.node 1873 (.node 1871 (.leaf 1) (.node 1872 (.leaf 0) (.leaf 0))) (.node 1874 (.leaf 0) (.node 1875 (.leaf 0) (.leaf 0))))))) (.node 1900 (.node 1888 (.node 1882 (.node 1879 (.node 1877 (.leaf 0) (.node 1878 (.leaf 0) (.leaf 0))) (.node 1880 (.leaf 0) (.node 1881 (.leaf 0) (.leaf 0)))) (.node 1885 (.node 1883 (.leaf 0) (.node 1884 (.leaf 0) (.leaf 0))) (.node 1886 (.leaf 0) (.node 1887 (.leaf 0) (.leaf 0))))) (.node 1894 (.node 1891 (.node 1889 (.leaf 0) (.node 1890 (.leaf 0) (.leaf 0))) (.node 1892 (.leaf 0) (.node 1893 (.leaf 0) (.leaf 0)))) (.node 1897 (.node 1895 (.leaf 0) (.node 1896 (.leaf 0) (.leaf 0))) (.node 1898 (.leaf 0) (.node 1899 (.leaf 0) (.leaf 0)))))) (.node 1912 (.node 1906 (.node 1903 (.node 1901 (.leaf 0) (.node 1902 (.leaf 0) (.leaf 0))) (.node 1904 (.leaf 0) (.node 1905 (.leaf 1) (.leaf 1)))) (.node 1909 (.node 1907 (.leaf 1) (.node 1908 (.leaf 1) (.leaf 1))) (.node 1910 (.leaf 1) (.node 1911 (.leaf 1) (.leaf 1))))) (.node 1918 (.node 1915 (.node 1913 (.leaf 1) (.node 1914 (.leaf 1) (.leaf 1))) (.node 1916 (.leaf 1) (.node 1917 (.leaf 1) (.leaf 1)))) (.node 1921 (.node 1919 (.leaf 1) (.node 1920 (.leaf 1) (.leaf 1))) (.node 1923 (.node 1922 (.leaf 1) (.leaf 1)) (.node 1924 (.leaf 1) (.leaf 1))))))))))

def pGeKSub5 : NatTree :=
  (.node 2117 (.node 2021 (.node 1973 (.node 1949 (.node 1937 (.node 1931 (.node 1928 (.node 1926 (.leaf 1) (.node 1927 (.leaf 0) (.leaf 0))) (.node 1929 (.leaf 0) (.node 1930 (.leaf 0) (.leaf 0)))) (.node 1934 (.node 1932 (.leaf 0) (.node 1933 (.leaf 0) (.leaf 0))) (.node 1935 (.leaf 0) (.node 1936 (.leaf 0) (.leaf 0))))) (.node 1943 (.node 1940 (.node 1938 (.leaf 0) (.node 1939 (.leaf 0) (.leaf 0))) (.node 1941 (.leaf 0) (.node 1942 (.leaf 0) (.leaf 0)))) (.node 1946 (.node 1944 (.leaf 0) (.node 1945 (.leaf 0) (.leaf 0))) (.node 1947 (.leaf 0) (.node 1948 (.leaf 0) (.leaf 0)))))) (.node 1961 (.node 1955 (.node 1952 (.node 1950 (.leaf 0) (.node 1951 (.leaf 0) (.leaf 0))) (.node 1953 (.leaf 0) (.node 1954 (.leaf 0) (.leaf 0)))) (.node 1958 (.node 1956 (.leaf 0) (.node 1957 (.leaf 0) (.leaf 0))) (.node 1959 (.leaf 0) (.node 1960 (.leaf 0) (.leaf 1))))) (.node 1967 (.node 1964 (.node 1962 (.leaf 1) (.node 1963 (.leaf 1) (.leaf 1))) (.node 1965 (.leaf 1) (.node 1966 (.leaf 1) (.leaf 1)))) (.node 1970 (.node 1968 (.leaf 1) (.node 1969 (.leaf 1) (.leaf 1))) (.node 1971 (.leaf 1) (.node 1972 (.leaf 1) (.leaf 1))))))) (.node 1997 (.node 1985 (.node 1979 (.node 1976 (.node 1974 (.leaf 1) (.node 1975 (.leaf 1) (.leaf 1))) (.node 1977 (.leaf 1) (.node 1978 (.leaf 1) (.leaf 1)))) (.node 1982 (.node 1980 (.leaf 1) (.node 1981 (.leaf 1) (.leaf 0))) (.node 1983 (.leaf 0) (.node 1984 (.leaf 0) (.leaf 0))))) (.node 1991 (.node 1988 (.node 1986 (.leaf 0) (.node 1987 (.leaf 0) (.leaf 0))) (.node 1989 (.leaf 0) (.node 1990 (.leaf 0) (.leaf 0)))) (.node 1994 (.node 1992 (.leaf 0) (.node 1993 (.leaf 0) (.leaf 0))) (.node 1995 (.leaf 0) (.node 1996 (.leaf 0) (.leaf 0)))))) (.node 2009 (.node 2003 (.node 2000 (.node 1998 (.leaf 0) (.node 1999 (.leaf 0) (.leaf 0))) (.node 2001 (.leaf 0) (.node 2002 (.leaf 0) (.leaf 0)))) (.node 2006 (.node 2004 (.leaf 0) (.node 2005 (.leaf 0) (.leaf 0))) (.node 2007 (.leaf 0) (.node 2008 (.leaf 0) (.leaf 0))))) (.node 2015 (.node 2012 (.node 2010 (.leaf 0) (.node 2011 (.leaf 0) (.leaf 0))) (.node 2013 (.leaf 0) (.node 2014 (.leaf 0) (.leaf 0)))) (.node 2018 (.node 2016 (.leaf 0) (.node 2017 (.leaf 1) (.leaf 1))) (.node 2019 (.leaf 1) (.node 2020 (.leaf 1) (.leaf 1)))))))) (.node 2069 (.node 2045 (.node 2033 (.node 2027 (.node 2024 (.node 2022 (.leaf 1) (.node 2023 (.leaf 1) (.leaf 1))) (.node 2025 (.leaf 1) (.node 2026 (.leaf 1) (.leaf 1)))) (.node 2030 (.node 2028 (.leaf 1) (.node 2029 (.leaf 1) (.leaf 1))) (.node 2031 (.leaf 1) (.node 2032 (.leaf 1) (.leaf 1))))) (.node 2039 (.node 2036 (.node 2034 (.leaf 1) (.node 2035 (.leaf 1) (.leaf 1))) (.node 2037 (.leaf 0) (.node 2038 (.leaf 0) (.leaf 0)))) (.node 2042 (.node 2040 (.leaf 0) (.node 2041 (.leaf 0) (.leaf 0))) (.node 2043 (.leaf 0) (.node 2044 (.leaf 0) (.leaf 0)))))) (.node 2057 (.node 2051 (.node 2048 (.node 2046 (.leaf 0) (.node 2047 (.leaf 0) (.leaf 0))) (.node 2049 (.leaf 0) (.node 2050 (.leaf 0) (.leaf 0)))) (.node 2054 (.node 2052 (.leaf 0) (.node 2053 (.leaf 0) (.leaf 0))) (.node 2055 (.leaf 0) (.node 2056 (.leaf 0) (.leaf 0))))) (.node 2063 (.node 2060 (.node 2058 (.leaf 0) (.node 2059 (.leaf 0) (.leaf 0))) (.node 2061 (.leaf 0) (.node 2062 (.leaf 0) (.leaf 0)))) (.node 2066 (.node 2064 (.leaf 0) (.node 2065 (.leaf 0) (.leaf 0))) (.node 2067 (.leaf 0) (.node 2068 (.leaf 0) (.leaf 0))))))) (.node 2093 (.node 2081 (.node 2075 (.node 2072 (.node 2070 (.leaf 0) (.node 2071 (.leaf 0) (.leaf 0))) (.node 2073 (.leaf 1) (.node 2074 (.leaf 1) (.leaf 1)))) (.node 2078 (.node 2076 (.leaf 1) (.node 2077 (.leaf 1) (.leaf 1))) (.node 2079 (.leaf 1) (.node 2080 (.leaf 1) (.leaf 1))))) (.node 2087 (.node 2084 (.node 2082 (.leaf 1) (.node 2083 (.leaf 1) (.leaf 1))) (.node 2085 (.leaf 1) (.node 2086 (.leaf 1) (.leaf 1)))) (.node 2090 (.node 2088 (.leaf 1) (.node 2089 (.leaf 1) (.leaf 1))) (.node 2091 (.leaf 1) (.node 2092 (.leaf 0) (.leaf 0)))))) (.node 2105 (.node 2099 (.node 2096 (.node 2094 (.leaf 0) (.node 2095 (.leaf 0) (.leaf 0))) (.node 2097 (.leaf 0) (.node 2098 (.leaf 0) (.leaf 0)))) (.node 2102 (.node 2100 (.leaf 0) (.node 2101 (.leaf 0) (.leaf 0))) (.node 2103 (.leaf 0) (.node 2104 (.leaf 0) (.leaf 0))))) (.node 2111 (.node 2108 (.node 2106 (.leaf 0) (.node 2107 (.leaf 0) (.leaf 0))) (.node 2109 (.leaf 0) (.node 2110 (.leaf 0) (.leaf 0)))) (.node 2114 (.node 2112 (.leaf 0) (.node 2113 (.leaf 0) (.leaf 0))) (.node 2115 (.leaf 0) (.node 2116 (.leaf 0) (.leaf 0))))))))) (.node 2213 (.node 2165 (.node 2141 (.node 2129 (.node 2123 (.node 2120 (.node 2118 (.leaf 0) (.node 2119 (.leaf 0) (.leaf 0))) (.node 2121 (.leaf 0) (.node 2122 (.leaf 0) (.leaf 0)))) (.node 2126 (.node 2124 (.leaf 0) (.node 2125 (.leaf 0) (.leaf 0))) (.node 2127 (.leaf 0) (.node 2128 (.leaf 0) (.leaf 1))))) (.node 2135 (.node 2132 (.node 2130 (.leaf 1) (.node 2131 (.leaf 1) (.leaf 1))) (.node 2133 (.leaf 1) (.node 2134 (.leaf 1) (.leaf 1)))) (.node 2138 (.node 2136 (.leaf 1) (.node 2137 (.leaf 1) (.leaf 1))) (.node 2139 (.leaf 1) (.node 2140 (.leaf 1) (.leaf 1)))))) (.node 2153 (.node 2147 (.node 2144 (.node 2142 (.leaf 1) (.node 2143 (.leaf 1) (.leaf 1))) (.node 2145 (.leaf 1) (.node 2146 (.leaf 1) (.leaf 0)))) (.node 2150 (.node 2148 (.leaf 0) (.node 2149 (.leaf 0) (.leaf 0))) (.node 2151 (.leaf 0) (.node 2152 (.leaf 0) (.leaf 0))))) (.node 2159 (.node 2156 (.node 2154 (.leaf 0) (.node 2155 (.leaf 0) (.leaf 0))) (.node 2157 (.leaf 0) (.node 2158 (.leaf 0) (.leaf 0)))) (.node 2162 (.node 2160 (.leaf 0) (.node 2161 (.leaf 0) (.leaf 0))) (.node 2163 (.leaf 0) (.node 2164 (.leaf 0) (.leaf 0))))))) (.node 2189 (.node 2177 (.node 2171 (.node 2168 (.node 2166 (.leaf 0) (.node 2167 (.leaf 0) (.leaf 0))) (.node 2169 (.leaf 0) (.node 2170 (.leaf 0) (.leaf 0)))) (.node 2174 (.node 2172 (.leaf 0) (.node 2173 (.leaf 0) (.leaf 0))) (.node 2175 (.leaf 0) (.node 2176 (.leaf 0) (.leaf 0))))) (.node 2183 (.node 2180 (.node 2178 (.leaf 0) (.node 2179 (.leaf 0) (.leaf 0))) (.node 2181 (.leaf 0) (.node 2182 (.leaf 0) (.leaf 0)))) (.node 2186 (.node 2184 (.leaf 0) (.node 2185 (.leaf 1) (.leaf 1))) (.node 2187 (.leaf 1) (.node 2188 (.leaf 1) (.leaf 1)))))) (.node 2201 (.node 2195 (.node 2192 (.node 2190 (.leaf 1) (.node 2191 (.leaf 1) (.leaf 1))) (.node 2193 (.leaf 1) (.node 2194 (.leaf 1) (.leaf 1)))) (.node 2198 (.node 2196 (.leaf 1) (.node 2197 (.leaf 1) (.leaf 1))) (.node 2199 (.leaf 1) (.node 2200 (.leaf 1) (.leaf 1))))) (.node 2207 (.node 2204 (.node 2202 (.leaf 0) (.node 2203 (.leaf 0) (.leaf 0))) (.node 2205 (.leaf 0) (.node 2206 (.leaf 0) (.leaf 0)))) (.node 2210 (.node 2208 (.leaf 0) (.node 2209 (.leaf 0) (.leaf 0))) (.node 2211 (.leaf 0) (.node 2212 (.leaf 0) (.leaf 0)))))))) (.node 2261 (.node 2237 (.node 2225 (.node 2219 (.node 2216 (.node 2214 (.leaf 0) (.node 2215 (.leaf 0) (.leaf 0))) (.node 2217 (.leaf 0) (.node 2218 (.leaf 0) (.leaf 0)))) (.node 2222 (.node 2220 (.leaf 0) (.node 2221 (.leaf 0) (.leaf 0))) (.node 2223 (.leaf 0) (.node 2224 (.leaf 0) (.leaf 0))))) (.node 2231 (.node 2228 (.node 2226 (.leaf 0) (.node 2227 (.leaf 0) (.leaf 0))) (.node 2229 (.leaf 0) (.node 2230 (.leaf 0) (.leaf 0)))) (.node 2234 (.node 2232 (.leaf 0) (.node 2233 (.leaf 0) (.leaf 0))) (.node 2235 (.leaf 0) (.node 2236 (.leaf 0) (.leaf 0)))))) (.node 2249 (.node 2243 (.node 2240 (.node 2238 (.leaf 0) (.node 2239 (.leaf 0) (.leaf 0))) (.node 2241 (.leaf 1) (.node 2242 (.leaf 1) (.leaf 1)))) (.node 2246 (.node 2244 (.leaf 1) (.node 2245 (.leaf 1) (.leaf 1))) (.node 2247 (.leaf 1) (.node 2248 (.leaf 1) (.leaf 1))))) (.node 2255 (.node 2252 (.node 2250 (.leaf 1) (.node 2251 (.leaf 1) (.leaf 1))) (.node 2253 (.leaf 1) (.node 2254 (.leaf 1) (.leaf 1)))) (.node 2258 (.node 2256 (.leaf 1) (.node 2257 (.leaf 0) (.leaf 0))) (.node 2259 (.leaf 0) (.node 2260 (.leaf 0) (.leaf 0))))))) (.node 2285 (.node 2273 (.node 2267 (.node 2264 (.node 2262 (.leaf 0) (.node 2263 (.leaf 0) (.leaf 0))) (.node 2265 (.leaf 0) (.node 2266 (.leaf 0) (.leaf 0)))) (.node 2270 (.node 2268 (.leaf 0) (.node 2269 (.leaf 0) (.leaf 0))) (.node 2271 (.leaf 0) (.node 2272 (.leaf 0) (.leaf 0))))) (.node 2279 (.node 2276 (.node 2274 (.leaf 0) (.node 2275 (.leaf 0) (.leaf 0))) (.node 2277 (.leaf 0) (.node 2278 (.leaf 0) (.leaf 0)))) (.node 2282 (.node 2280 (.leaf 0) (.node 2281 (.leaf 0) (.leaf 0))) (.node 2283 (.leaf 0) (.node 2284 (.leaf 0) (.leaf 0)))))) (.node 2297 (.node 2291 (.node 2288 (.node 2286 (.leaf 0) (.node 2287 (.leaf 0) (.leaf 0))) (.node 2289 (.leaf 0) (.node 2290 (.leaf 0) (.leaf 0)))) (.node 2294 (.node 2292 (.leaf 0) (.node 2293 (.leaf 0) (.leaf 0))) (.node 2295 (.leaf 0) (.node 2296 (.leaf 0) (.leaf 1))))) (.node 2303 (.node 2300 (.node 2298 (.leaf 1) (.node 2299 (.leaf 1) (.leaf 1))) (.node 2301 (.leaf 1) (.node 2302 (.leaf 1) (.leaf 1)))) (.node 2306 (.node 2304 (.leaf 1) (.node 2305 (.leaf 1) (.leaf 1))) (.node 2308 (.node 2307 (.leaf 1) (.leaf 1)) (.node 2309 (.leaf 1) (.leaf 1))))))))))

def pGeKSub6 : NatTree :=
  (.node 2502 (.node 2406 (.node 2358 (.node 2334 (.node 2322 (.node 2316 (.node 2313 (.node 2311 (.leaf 1) (.node 2312 (.leaf 0) (.leaf 0))) (.node 2314 (.leaf 0) (.node 2315 (.leaf 0) (.leaf 0)))) (.node 2319 (.node 2317 (.leaf 0) (.node 2318 (.leaf 0) (.leaf 0))) (.node 2320 (.leaf 0) (.node 2321 (.leaf 0) (.leaf 0))))) (.node 2328 (.node 2325 (.node 2323 (.leaf 0) (.node 2324 (.leaf 0) (.leaf 0))) (.node 2326 (.leaf 0) (.node 2327 (.leaf 0) (.leaf 0)))) (.node 2331 (.node 2329 (.leaf 0) (.node 2330 (.leaf 0) (.leaf 0))) (.node 2332 (.leaf 0) (.node 2333 (.leaf 0) (.leaf 0)))))) (.node 2346 (.node 2340 (.node 2337 (.node 2335 (.leaf 0) (.node 2336 (.leaf 0) (.leaf 0))) (.node 2338 (.leaf 0) (.node 2339 (.leaf 0) (.leaf 0)))) (.node 2343 (.node 2341 (.leaf 0) (.node 2342 (.leaf 0) (.leaf 0))) (.node 2344 (.leaf 0) (.node 2345 (.leaf 0) (.leaf 0))))) (.node 2352 (.node 2349 (.node 2347 (.leaf 0) (.node 2348 (.leaf 0) (.leaf 0))) (.node 2350 (.leaf 0) (.node 2351 (.leaf 0) (.leaf 0)))) (.node 2355 (.node 2353 (.leaf 1) (.node 2354 (.leaf 1) (.leaf 1))) (.node 2356 (.leaf 1) (.node 2357 (.leaf 1) (.leaf 1))))))) (.node 2382 (.node 2370 (.node 2364 (.node 2361 (.node 2359 (.leaf 1) (.node 2360 (.leaf 1) (.leaf 1))) (.node 2362 (.leaf 1) (.node 2363 (.leaf 1) (.leaf 1)))) (.node 2367 (.node 2365 (.leaf 1) (.node 2366 (.leaf 1) (.leaf 0))) (.node 2368 (.leaf 0) (.node 2369 (.leaf 0) (.leaf 0))))) (.node 2376 (.node 2373 (.node 2371 (.leaf 0) (.node 2372 (.leaf 0) (.leaf 0))) (.node 2374 (.leaf 0) (.node 2375 (.leaf 0) (.leaf 0)))) (.node 2379 (.node 2377 (.leaf 0) (.node 2378 (.leaf 0) (.leaf 0))) (.node 2380 (.leaf 0) (.node 2381 (.leaf 0) (.leaf 0)))))) (.node 2394 (.node 2388 (.node 2385 (.node 2383 (.leaf 0) (.node 2384 (.leaf 0) (.leaf 0))) (.node 2386 (.leaf 0) (.node 2387 (.leaf 0) (.leaf 0)))) (.node 2391 (.node 2389 (.leaf 0) (.node 2390 (.leaf 0) (.leaf 0))) (.node 2392 (.leaf 0) (.node 2393 (.leaf 0) (.leaf 0))))) (.node 2400 (.node 2397 (.node 2395 (.leaf 0) (.node 2396 (.leaf 0) (.leaf 0))) (.node 2398 (.leaf 0) (.node 2399 (.leaf 0) (.leaf 0)))) (.node 2403 (.node 2401 (.leaf 0) (.node 2402 (.leaf 0) (.leaf 0))) (.node 2404 (.leaf 0) (.node 2405 (.leaf 0) (.leaf 0)))))))) (.node 2454 (.node 2430 (.node 2418 (.node 2412 (.node 2409 (.node 2407 (.leaf 0) (.node 2408 (.leaf 0) (.leaf 1))) (.node 2410 (.leaf 1) (.node 2411 (.leaf 1) (.leaf 1)))) (.node 2415 (.node 2413 (.leaf 1) (.node 2414 (.leaf 1) (.leaf 1))) (.node 2416 (.leaf 1) (.node 2417 (.leaf 1) (.leaf 1))))) (.node 2424 (.node 2421 (.node 2419 (.leaf 1) (.node 2420 (.leaf 1) (.leaf 1))) (.node 2422 (.leaf 0) (.node 2423 (.leaf 0) (.leaf 0)))) (.node 2427 (.node 2425 (.leaf 0) (.node 2426 (.leaf 0) (.leaf 0))) (.node 2428 (.leaf 0) (.node 2429 (.leaf 0) (.leaf 0)))))) (.node 2442 (.node 2436 (.node 2433 (.node 2431 (.leaf 0) (.node 2432 (.leaf 0) (.leaf 0))) (.node 2434 (.leaf 0) (.node 2435 (.leaf 0) (.leaf 0)))) (.node 2439 (.node 2437 (.leaf 0) (.node 2438 (.leaf 0) (.leaf 0))) (.node 2440 (.leaf 0) (.node 2441 (.leaf 0) (.leaf 0))))) (.node 2448 (.node 2445 (.node 2443 (.leaf 0) (.node 2444 (.leaf 0) (.leaf 0))) (.node 2446 (.leaf 0) (.node 2447 (.leaf 0) (.leaf 0)))) (.node 2451 (.node 2449 (.leaf 0) (.node 2450 (.leaf 0) (.leaf 0))) (.node 2452 (.leaf 0) (.node 2453 (.leaf 0) (.leaf 0))))))) (.node 2478 (.node 2466 (.node 2460 (.node 2457 (.node 2455 (.leaf 0) (.node 2456 (.leaf 0) (.leaf 0))) (.node 2458 (.leaf 0) (.node 2459 (.leaf 0) (.leaf 0)))) (.node 2463 (.node 2461 (.leaf 0) (.node 2462 (.leaf 0) (.leaf 0))) (.node 2464 (.leaf 0) (.node 2465 (.leaf 1) (.leaf 1))))) (.node 2472 (.node 2469 (.node 2467 (.leaf 1) (.node 2468 (.leaf 1) (.leaf 1))) (.node 2470 (.leaf 1) (.node 2471 (.leaf 1) (.leaf 1)))) (.node 2475 (.node 2473 (.leaf 1) (.node 2474 (.leaf 1) (.leaf 1))) (.node 2476 (.leaf 1) (.node 2477 (.leaf 0) (.leaf 0)))))) (.node 2490 (.node 2484 (.node 2481 (.node 2479 (.leaf 0) (.node 2480 (.leaf 0) (.leaf 0))) (.node 2482 (.leaf 0) (.node 2483 (.leaf 0) (.leaf 0)))) (.node 2487 (.node 2485 (.leaf 0) (.node 2486 (.leaf 0) (.leaf 0))) (.node 2488 (.leaf 0) (.node 2489 (.leaf 0) (.leaf 0))))) (.node 2496 (.node 2493 (.node 2491 (.leaf 0) (.node 2492 (.leaf 0) (.leaf 0))) (.node 2494 (.leaf 0) (.node 2495 (.leaf 0) (.leaf 0)))) (.node 2499 (.node 2497 (.leaf 0) (.node 2498 (.leaf 0) (.leaf 0))) (.node 2500 (.leaf 0) (.node 2501 (.leaf 0) (.leaf 0))))))))) (.node 2598 (.node 2550 (.node 2526 (.node 2514 (.node 2508 (.node 2505 (.node 2503 (.leaf 0) (.node 2504 (.leaf 0) (.leaf 0))) (.node 2506 (.leaf 0) (.node 2507 (.leaf 0) (.leaf 0)))) (.node 2511 (.node 2509 (.leaf 0) (.node 2510 (.leaf 0) (.leaf 0))) (.node 2512 (.leaf 0) (.node 2513 (.leaf 0) (.leaf 0))))) (.node 2520 (.node 2517 (.node 2515 (.leaf 0) (.node 2516 (.leaf 0) (.leaf 0))) (.node 2518 (.leaf 0) (.node 2519 (.leaf 0) (.leaf 0)))) (.node 2523 (.node 2521 (.leaf 1) (.node 2522 (.leaf 1) (.leaf 1))) (.node 2524 (.leaf 1) (.node 2525 (.leaf 1) (.leaf 1)))))) (.node 2538 (.node 2532 (.node 2529 (.node 2527 (.leaf 1) (.node 2528 (.leaf 1) (.leaf 1))) (.node 2530 (.leaf 1) (.node 2531 (.leaf 1) (.leaf 0)))) (.node 2535 (.node 2533 (.leaf 0) (.node 2534 (.leaf 0) (.leaf 0))) (.node 2536 (.leaf 0) (.node 2537 (.leaf 0) (.leaf 0))))) (.node 2544 (.node 2541 (.node 2539 (.leaf 0) (.node 2540 (.leaf 0) (.leaf 0))) (.node 2542 (.leaf 0) (.node 2543 (.leaf 0) (.leaf 0)))) (.node 2547 (.node 2545 (.leaf 0) (.node 2546 (.leaf 0) (.leaf 0))) (.node 2548 (.leaf 0) (.node 2549 (.leaf 0) (.leaf 0))))))) (.node 2574 (.node 2562 (.node 2556 (.node 2553 (.node 2551 (.leaf 0) (.node 2552 (.leaf 0) (.leaf 0))) (.node 2554 (.leaf 0) (.node 2555 (.leaf 0) (.leaf 0)))) (.node 2559 (.node 2557 (.leaf 0) (.node 2558 (.leaf 0) (.leaf 0))) (.node 2560 (.leaf 0) (.node 2561 (.leaf 0) (.leaf 0))))) (.node 2568 (.node 2565 (.node 2563 (.leaf 0) (.node 2564 (.leaf 0) (.leaf 0))) (.node 2566 (.leaf 0) (.node 2567 (.leaf 0) (.leaf 0)))) (.node 2571 (.node 2569 (.leaf 0) (.node 2570 (.leaf 0) (.leaf 0))) (.node 2572 (.leaf 0) (.node 2573 (.leaf 0) (.leaf 0)))))) (.node 2586 (.node 2580 (.node 2577 (.node 2575 (.leaf 0) (.node 2576 (.leaf 0) (.leaf 1))) (.node 2578 (.leaf 1) (.node 2579 (.leaf 1) (.leaf 1)))) (.node 2583 (.node 2581 (.leaf 1) (.node 2582 (.leaf 1) (.leaf 1))) (.node 2584 (.leaf 1) (.node 2585 (.leaf 1) (.leaf 1))))) (.node 2592 (.node 2589 (.node 2587 (.leaf 0) (.node 2588 (.leaf 0) (.leaf 0))) (.node 2590 (.leaf 0) (.node 2591 (.leaf 0) (.leaf 0)))) (.node 2595 (.node 2593 (.leaf 0) (.node 2594 (.leaf 0) (.leaf 0))) (.node 2596 (.leaf 0) (.node 2597 (.leaf 0) (.leaf 0)))))))) (.node 2646 (.node 2622 (.node 2610 (.node 2604 (.node 2601 (.node 2599 (.leaf 0) (.node 2600 (.leaf 0) (.leaf 0))) (.node 2602 (.leaf 0) (.node 2603 (.leaf 0) (.leaf 0)))) (.node 2607 (.node 2605 (.leaf 0) (.node 2606 (.leaf 0) (.leaf 0))) (.node 2608 (.leaf 0) (.node 2609 (.leaf 0) (.leaf 0))))) (.node 2616 (.node 2613 (.node 2611 (.leaf 0) (.node 2612 (.leaf 0) (.leaf 0))) (.node 2614 (.leaf 0) (.node 2615 (.leaf 0) (.leaf 0)))) (.node 2619 (.node 2617 (.leaf 0) (.node 2618 (.leaf 0) (.leaf 0))) (.node 2620 (.leaf 0) (.node 2621 (.leaf 0) (.leaf 0)))))) (.node 2634 (.node 2628 (.node 2625 (.node 2623 (.leaf 0) (.node 2624 (.leaf 0) (.leaf 0))) (.node 2626 (.leaf 0) (.node 2627 (.leaf 0) (.leaf 0)))) (.node 2631 (.node 2629 (.leaf 0) (.node 2630 (.leaf 0) (.leaf 0))) (.node 2632 (.leaf 0) (.node 2633 (.leaf 1) (.leaf 1))))) (.node 2640 (.node 2637 (.node 2635 (.leaf 1) (.node 2636 (.leaf 1) (.leaf 1))) (.node 2638 (.leaf 1) (.node 2639 (.leaf 1) (.leaf 1)))) (.node 2643 (.node 2641 (.leaf 1) (.node 2642 (.leaf 0) (.leaf 0))) (.node 2644 (.leaf 0) (.node 2645 (.leaf 0) (.leaf 0))))))) (.node 2670 (.node 2658 (.node 2652 (.node 2649 (.node 2647 (.leaf 0) (.node 2648 (.leaf 0) (.leaf 0))) (.node 2650 (.leaf 0) (.node 2651 (.leaf 0) (.leaf 0)))) (.node 2655 (.node 2653 (.leaf 0) (.node 2654 (.leaf 0) (.leaf 0))) (.node 2656 (.leaf 0) (.node 2657 (.leaf 0) (.leaf 0))))) (.node 2664 (.node 2661 (.node 2659 (.leaf 0) (.node 2660 (.leaf 0) (.leaf 0))) (.node 2662 (.leaf 0) (.node 2663 (.leaf 0) (.leaf 0)))) (.node 2667 (.node 2665 (.leaf 0) (.node 2666 (.leaf 0) (.leaf 0))) (.node 2668 (.leaf 0) (.node 2669 (.leaf 0) (.leaf 0)))))) (.node 2682 (.node 2676 (.node 2673 (.node 2671 (.leaf 0) (.node 2672 (.leaf 0) (.leaf 0))) (.node 2674 (.leaf 0) (.node 2675 (.leaf 0) (.leaf 0)))) (.node 2679 (.node 2677 (.leaf 0) (.node 2678 (.leaf 0) (.leaf 0))) (.node 2680 (.leaf 0) (.node 2681 (.leaf 0) (.leaf 0))))) (.node 2688 (.node 2685 (.node 2683 (.leaf 0) (.node 2684 (.leaf 0) (.leaf 0))) (.node 2686 (.leaf 0) (.node 2687 (.leaf 0) (.leaf 0)))) (.node 2691 (.node 2689 (.leaf 1) (.node 2690 (.leaf 1) (.leaf 1))) (.node 2693 (.node 2692 (.leaf 1) (.leaf 1)) (.node 2694 (.leaf 1) (.leaf 1))))))))))

def pGeKSub7 : NatTree :=
  (.node 2887 (.node 2791 (.node 2743 (.node 2719 (.node 2707 (.node 2701 (.node 2698 (.node 2696 (.leaf 1) (.node 2697 (.leaf 0) (.leaf 0))) (.node 2699 (.leaf 0) (.node 2700 (.leaf 0) (.leaf 0)))) (.node 2704 (.node 2702 (.leaf 0) (.node 2703 (.leaf 0) (.leaf 0))) (.node 2705 (.leaf 0) (.node 2706 (.leaf 0) (.leaf 0))))) (.node 2713 (.node 2710 (.node 2708 (.leaf 0) (.node 2709 (.leaf 0) (.leaf 0))) (.node 2711 (.leaf 0) (.node 2712 (.leaf 0) (.leaf 0)))) (.node 2716 (.node 2714 (.leaf 0) (.node 2715 (.leaf 0) (.leaf 0))) (.node 2717 (.leaf 0) (.node 2718 (.leaf 0) (.leaf 0)))))) (.node 2731 (.node 2725 (.node 2722 (.node 2720 (.leaf 0) (.node 2721 (.leaf 0) (.leaf 0))) (.node 2723 (.leaf 0) (.node 2724 (.leaf 0) (.leaf 0)))) (.node 2728 (.node 2726 (.leaf 0) (.node 2727 (.leaf 0) (.leaf 0))) (.node 2729 (.leaf 0) (.node 2730 (.leaf 0) (.leaf 0))))) (.node 2737 (.node 2734 (.node 2732 (.leaf 0) (.node 2733 (.leaf 0) (.leaf 0))) (.node 2735 (.leaf 0) (.node 2736 (.leaf 0) (.leaf 0)))) (.node 2740 (.node 2738 (.leaf 0) (.node 2739 (.leaf 0) (.leaf 0))) (.node 2741 (.leaf 0) (.node 2742 (.leaf 0) (.leaf 0))))))) (.node 2767 (.node 2755 (.node 2749 (.node 2746 (.node 2744 (.leaf 0) (.node 2745 (.leaf 1) (.leaf 1))) (.node 2747 (.leaf 1) (.node 2748 (.leaf 1) (.leaf 1)))) (.node 2752 (.node 2750 (.leaf 1) (.node 2751 (.leaf 1) (.leaf 0))) (.node 2753 (.leaf 0) (.node 2754 (.leaf 0) (.leaf 0))))) (.node 2761 (.node 2758 (.node 2756 (.leaf 0) (.node 2757 (.leaf 0) (.leaf 0))) (.node 2759 (.leaf 0) (.node 2760 (.leaf 0) (.leaf 0)))) (.node 2764 (.node 2762 (.leaf 0) (.node 2763 (.leaf 0) (.leaf 0))) (.node 2765 (.leaf 0) (.node 2766 (.leaf 0) (.leaf 0)))))) (.node 2779 (.node 2773 (.node 2770 (.node 2768 (.leaf 0) (.node 2769 (.leaf 0) (.leaf 0))) (.node 2771 (.leaf 0) (.node 2772 (.leaf 0) (.leaf 0)))) (.node 2776 (.node 2774 (.leaf 0) (.node 2775 (.leaf 0) (.leaf 0))) (.node 2777 (.leaf 0) (.node 2778 (.leaf 0) (.leaf 0))))) (.node 2785 (.node 2782 (.node 2780 (.leaf 0) (.node 2781 (.leaf 0) (.leaf 0))) (.node 2783 (.leaf 0) (.node 2784 (.leaf 0) (.leaf 0)))) (.node 2788 (.node 2786 (.leaf 0) (.node 2787 (.leaf 0) (.leaf 0))) (.node 2789 (.leaf 0) (.node 2790 (.leaf 0) (.leaf 0)))))))) (.node 2839 (.node 2815 (.node 2803 (.node 2797 (.node 2794 (.node 2792 (.leaf 0) (.node 2793 (.leaf 0) (.leaf 0))) (.node 2795 (.leaf 0) (.node 2796 (.leaf 0) (.leaf 0)))) (.node 2800 (.node 2798 (.leaf 0) (.node 2799 (.leaf 0) (.leaf 0))) (.node 2801 (.leaf 1) (.node 2802 (.leaf 1) (.leaf 1))))) (.node 2809 (.node 2806 (.node 2804 (.leaf 1) (.node 2805 (.leaf 1) (.leaf 1))) (.node 2807 (.leaf 0) (.node 2808 (.leaf 0) (.leaf 0)))) (.node 2812 (.node 2810 (.leaf 0) (.node 2811 (.leaf 0) (.leaf 0))) (.node 2813 (.leaf 0) (.node 2814 (.leaf 0) (.leaf 0)))))) (.node 2827 (.node 2821 (.node 2818 (.node 2816 (.leaf 0) (.node 2817 (.leaf 0) (.leaf 0))) (.node 2819 (.leaf 0) (.node 2820 (.leaf 0) (.leaf 0)))) (.node 2824 (.node 2822 (.leaf 0) (.node 2823 (.leaf 0) (.leaf 0))) (.node 2825 (.leaf 0) (.node 2826 (.leaf 0) (.leaf 0))))) (.node 2833 (.node 2830 (.node 2828 (.leaf 0) (.node 2829 (.leaf 0) (.leaf 0))) (.node 2831 (.leaf 0) (.node 2832 (.leaf 0) (.leaf 0)))) (.node 2836 (.node 2834 (.leaf 0) (.node 2835 (.leaf 0) (.leaf 0))) (.node 2837 (.leaf 0) (.node 2838 (.leaf 0) (.leaf 0))))))) (.node 2863 (.node 2851 (.node 2845 (.node 2842 (.node 2840 (.leaf 0) (.node 2841 (.leaf 0) (.leaf 0))) (.node 2843 (.leaf 0) (.node 2844 (.leaf 0) (.leaf 0)))) (.node 2848 (.node 2846 (.leaf 0) (.node 2847 (.leaf 0) (.leaf 0))) (.node 2849 (.leaf 0) (.node 2850 (.leaf 0) (.leaf 0))))) (.node 2857 (.node 2854 (.node 2852 (.leaf 0) (.node 2853 (.leaf 0) (.leaf 0))) (.node 2855 (.leaf 0) (.node 2856 (.leaf 0) (.leaf 1)))) (.node 2860 (.node 2858 (.leaf 1) (.node 2859 (.leaf 1) (.leaf 1))) (.node 2861 (.leaf 1) (.node 2862 (.leaf 0) (.leaf 0)))))) (.node 2875 (.node 2869 (.node 2866 (.node 2864 (.leaf 0) (.node 2865 (.leaf 0) (.leaf 0))) (.node 2867 (.leaf 0) (.node 2868 (.leaf 0) (.leaf 0)))) (.node 2872 (.node 2870 (.leaf 0) (.node 2871 (.leaf 0) (.leaf 0))) (.node 2873 (.leaf 0) (.node 2874 (.leaf 0) (.leaf 0))))) (.node 2881 (.node 2878 (.node 2876 (.leaf 0) (.node 2877 (.leaf 0) (.leaf 0))) (.node 2879 (.leaf 0) (.node 2880 (.leaf 0) (.leaf 0)))) (.node 2884 (.node 2882 (.leaf 0) (.node 2883 (.leaf 0) (.leaf 0))) (.node 2885 (.leaf 0) (.node 2886 (.leaf 0) (.leaf 0))))))))) (.node 2983 (.node 2935 (.node 2911 (.node 2899 (.node 2893 (.node 2890 (.node 2888 (.leaf 0) (.node 2889 (.leaf 0) (.leaf 0))) (.node 2891 (.leaf 0) (.node 2892 (.leaf 0) (.leaf 0)))) (.node 2896 (.node 2894 (.leaf 0) (.node 2895 (.leaf 0) (.leaf 0))) (.node 2897 (.leaf 0) (.node 2898 (.leaf 0) (.leaf 0))))) (.node 2905 (.node 2902 (.node 2900 (.leaf 0) (.node 2901 (.leaf 0) (.leaf 0))) (.node 2903 (.leaf 0) (.node 2904 (.leaf 0) (.leaf 0)))) (.node 2908 (.node 2906 (.leaf 0) (.node 2907 (.leaf 0) (.leaf 0))) (.node 2909 (.leaf 0) (.node 2910 (.leaf 0) (.leaf 0)))))) (.node 2923 (.node 2917 (.node 2914 (.node 2912 (.leaf 0) (.node 2913 (.leaf 1) (.leaf 1))) (.node 2915 (.leaf 1) (.node 2916 (.leaf 1) (.leaf 0)))) (.node 2920 (.node 2918 (.leaf 0) (.node 2919 (.leaf 0) (.leaf 0))) (.node 2921 (.leaf 0) (.node 2922 (.leaf 0) (.leaf 0))))) (.node 2929 (.node 2926 (.node 2924 (.leaf 0) (.node 2925 (.leaf 0) (.leaf 0))) (.node 2927 (.leaf 0) (.node 2928 (.leaf 0) (.leaf 0)))) (.node 2932 (.node 2930 (.leaf 0) (.node 2931 (.leaf 0) (.leaf 0))) (.node 2933 (.leaf 0) (.node 2934 (.leaf 0) (.leaf 0))))))) (.node 2959 (.node 2947 (.node 2941 (.node 2938 (.node 2936 (.leaf 0) (.node 2937 (.leaf 0) (.leaf 0))) (.node 2939 (.leaf 0) (.node 2940 (.leaf 0) (.leaf 0)))) (.node 2944 (.node 2942 (.leaf 0) (.node 2943 (.leaf 0) (.leaf 0))) (.node 2945 (.leaf 0) (.node 2946 (.leaf 0) (.leaf 0))))) (.node 2953 (.node 2950 (.node 2948 (.leaf 0) (.node 2949 (.leaf 0) (.leaf 0))) (.node 2951 (.leaf 0) (.node 2952 (.leaf 0) (.leaf 0)))) (.node 2956 (.node 2954 (.leaf 0) (.node 2955 (.leaf 0) (.leaf 0))) (.node 2957 (.leaf 0) (.node 2958 (.leaf 0) (.leaf 0)))))) (.node 2971 (.node 2965 (.node 2962 (.node 2960 (.leaf 0) (.node 2961 (.leaf 0) (.leaf 0))) (.node 2963 (.leaf 0) (.node 2964 (.leaf 0) (.leaf 0)))) (.node 2968 (.node 2966 (.leaf 0) (.node 2967 (.leaf 0) (.leaf 0))) (.node 2969 (.leaf 1) (.node 2970 (.leaf 1) (.leaf 1))))) (.node 2977 (.node 2974 (.node 2972 (.leaf 0) (.node 2973 (.leaf 0) (.leaf 0))) (.node 2975 (.leaf 0) (.node 2976 (.leaf 0) (.leaf 0)))) (.node 2980 (.node 2978 (.leaf 0) (.node 2979 (.leaf 0) (.leaf 0))) (.node 2981 (.leaf 0) (.node 2982 (.leaf 0) (.leaf 0)))))))) (.node 3031 (.node 3007 (.node 2995 (.node 2989 (.node 2986 (.node 2984 (.leaf 0) (.node 2985 (.leaf 0) (.leaf 0))) (.node 2987 (.leaf 0) (.node 2988 (.leaf 0) (.leaf 0)))) (.node 2992 (.node 2990 (.leaf 0) (.node 2991 (.leaf 0) (.leaf 0))) (.node 2993 (.leaf 0) (.node 2994 (.leaf 0) (.leaf 0))))) (.node 3001 (.node 2998 (.node 2996 (.leaf 0) (.node 2997 (.leaf 0) (.leaf 0))) (.node 2999 (.leaf 0) (.node 3000 (.leaf 0) (.leaf 0)))) (.node 3004 (.node 3002 (.leaf 0) (.node 3003 (.leaf 0) (.leaf 0))) (.node 3005 (.leaf 0) (.node 3006 (.leaf 0) (.leaf 0)))))) (.node 3019 (.node 3013 (.node 3010 (.node 3008 (.leaf 0) (.node 3009 (.leaf 0) (.leaf 0))) (.node 3011 (.leaf 0) (.node 3012 (.leaf 0) (.leaf 0)))) (.node 3016 (.node 3014 (.leaf 0) (.node 3015 (.leaf 0) (.leaf 0))) (.node 3017 (.leaf 0) (.node 3018 (.leaf 0) (.leaf 0))))) (.node 3025 (.node 3022 (.node 3020 (.leaf 0) (.node 3021 (.leaf 0) (.leaf 0))) (.node 3023 (.leaf 0) (.node 3024 (.leaf 0) (.leaf 1)))) (.node 3028 (.node 3026 (.leaf 1) (.node 3027 (.leaf 0) (.leaf 0))) (.node 3029 (.leaf 0) (.node 3030 (.leaf 0) (.leaf 0))))))) (.node 3055 (.node 3043 (.node 3037 (.node 3034 (.node 3032 (.leaf 0) (.node 3033 (.leaf 0) (.leaf 0))) (.node 3035 (.leaf 0) (.node 3036 (.leaf 0) (.leaf 0)))) (.node 3040 (.node 3038 (.leaf 0) (.node 3039 (.leaf 0) (.leaf 0))) (.node 3041 (.leaf 0) (.node 3042 (.leaf 0) (.leaf 0))))) (.node 3049 (.node 3046 (.node 3044 (.leaf 0) (.node 3045 (.leaf 0) (.leaf 0))) (.node 3047 (.leaf 0) (.node 3048 (.leaf 0) (.leaf 0)))) (.node 3052 (.node 3050 (.leaf 0) (.node 3051 (.leaf 0) (.leaf 0))) (.node 3053 (.leaf 0) (.node 3054 (.leaf 0) (.leaf 0)))))) (.node 3067 (.node 3061 (.node 3058 (.node 3056 (.leaf 0) (.node 3057 (.leaf 0) (.leaf 0))) (.node 3059 (.leaf 0) (.node 3060 (.leaf 0) (.leaf 0)))) (.node 3064 (.node 3062 (.leaf 0) (.node 3063 (.leaf 0) (.leaf 0))) (.node 3065 (.leaf 0) (.node 3066 (.leaf 0) (.leaf 0))))) (.node 3073 (.node 3070 (.node 3068 (.leaf 0) (.node 3069 (.leaf 0) (.leaf 0))) (.node 3071 (.leaf 0) (.node 3072 (.leaf 0) (.leaf 0)))) (.node 3076 (.node 3074 (.leaf 0) (.node 3075 (.leaf 0) (.leaf 0))) (.node 3078 (.node 3077 (.leaf 0) (.leaf 0)) (.node 3079 (.leaf 0) (.leaf 0))))))))))
def pGeKTree : NatTree :=
  .node 1540
    (.node 770 (.node 385 pGeKSub0 pGeKSub1) (.node 1155 pGeKSub2 pGeKSub3))
    (.node 2310 (.node 1925 pGeKSub4 pGeKSub5) (.node 2695 pGeKSub6 pGeKSub7))

def pGeKGet (k n : Nat) : Nat :=
  pGeKTree.get (k * 55 + n)

def pGeKRowCheck (k : Nat) : Bool :=
  checkRange 0 54 (fun n =>
    match Nat.beq n 0 with
    | true => Nat.beq (pGeKGet k n) 1
    | false =>
      match Nat.blt n k with
      | true => Nat.beq (pGeKGet k n) 0
      | false => Nat.beq (pGeKGet k n) (pGeKGet (k + 1) n + pGeKGet k (n - k)))

theorem pGeKTree_ok_1 : checkRange 1 28 pGeKRowCheck = true := rfl
theorem pGeKTree_ok_2 : checkRange 29 55 pGeKRowCheck = true := rfl

theorem pGeK_le_tree :
    ∀ d k n, 1 ≤ k → k ≤ 55 → n ≤ 54 → (55 - k) + n = d → partGeKCount k n ≤ pGeKGet k n := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro k n hk1 hk55 hn54 hd
    have hrow : pGeKRowCheck k = true := by
      by_cases h28 : k ≤ 28
      · exact checkRange_sound pGeKTree_ok_1 k hk1 h28
      · exact checkRange_sound pGeKTree_ok_2 k (by omega) hk55
    have hcell := checkRange_sound hrow n (Nat.zero_le n) hn54
    cases n with
    | zero =>
      simp only at hcell
      rw [Nat.beq_eq] at hcell
      have h0 := partGeKCount_zero k
      omega
    | succ n' =>
      have hne0 : Nat.beq (n' + 1) 0 = false := nat_beq_false (by omega)
      rw [hne0] at hcell; simp only at hcell
      by_cases hlt : n' + 1 < k
      · have hblt : Nat.blt (n' + 1) k = true := Nat.blt_eq.mpr hlt
        rw [hblt] at hcell; simp only at hcell
        rw [partGeKCount_gt k (n' + 1) (Nat.succ_pos n') hlt]
        exact Nat.zero_le _
      · have hblt : Nat.blt (n' + 1) k = false := nat_blt_false hlt
        rw [hblt] at hcell; simp only at hcell
        rw [Nat.beq_eq] at hcell
        have hrec := partGeKCount_rec k (n' + 1) hk1 (by omega)
        have hle2 := ih ((55 - k) + (n' + 1 - k)) (by omega) k (n' + 1 - k) hk1 hk55 (by omega) rfl
        have hle1 : partGeKCount (k + 1) (n' + 1) ≤ pGeKGet (k + 1) (n' + 1) := by
          by_cases hk54 : k + 1 ≤ 55
          · exact ih ((55 - (k + 1)) + (n' + 1)) (by omega) (k + 1) (n' + 1) (by omega) hk54 hn54 rfl
          · have : n' + 1 < k + 1 := by omega
            rw [partGeKCount_gt (k + 1) (n' + 1) (Nat.succ_pos n') this]
            exact Nat.zero_le _
        omega

/-! ### Section 4: Sharp Upper Bound on `qOdEuCount (2 * m)` for `1 ≤ m ≤ 54` -/

/-- Exact count for `t = 1` (two odd parts) bounded via `partGeKCount`. -/
theorem qOdEu_t1_bound (m : Nat) :
    ((enumQOdEuA (2 * m)).filter (fun l => decide ((oddParts l).length / 2 = 1))).length ≤
    sum1To m (fun a2 => sum1To a2 (fun a1 =>
      if a1 < a2 ∧ a1 + a2 + 1 ≤ m then partGeKCount (a2 + 1) (m - a1 - a2 - 1) else 0)) := by
  let L1 := (enumQOdEuA (2 * m)).filter (fun l => decide ((oddParts l).length / 2 = 1))
  have hodd_pair : ∀ l ∈ L1, ∃ a1 a2,
      1 ≤ a1 ∧ a1 < a2 ∧ a1 + a2 + 1 ≤ m ∧
      oddParts l = [2 * a2 + 1, 2 * a1 + 1] ∧
      (evenParts l).map (· / 2) ∈ enumPartGeK (a2 + 1) (m - a1 - a2 - 1) ∧
      l = (evenParts l) ++ [2 * a2 + 1, 2 * a1 + 1] := by
    intro l hl
    have ⟨hlQ, ht1⟩ := mem_filter_iff.mp hl
    simp only [decide_eq_true_eq] at ht1
    have hl' := hlQ
    rw [mem_enumQOdEuA] at hl'
    simp only [isQOdEuA, Bool.and_eq_true, decide_eq_true_eq] at hl'
    rcases hl' with ⟨⟨⟨⟨⟨hdec, hge2⟩, hsum⟩, hod_dec⟩, hod_ne⟩, hsep_opt⟩
    have hev_even : ∀ x ∈ evenParts l, x % 2 = 0 := fun x hx => (mem_evenParts.mp hx).2
    have hod_ge3 : ∀ x ∈ oddParts l, x % 2 = 1 ∧ 3 ≤ x := by
      intro x hx
      have ⟨hxl, hx1⟩ := mem_oddParts.mp hx
      exact ⟨hx1, by have := allGe_iff.mp hge2 x hxl; omega⟩
    have hlen2 : (oddParts l).length = 2 := by
      have h1 := listSum_even_add_odd l
      have h2 := listSum_mod2_even (evenParts l) hev_even
      have h3 := listSum_mod2_odd (oddParts l) (fun x hx => (hod_ge3 x hx).1)
      omega
    cases hod : oddParts l with
    | nil => rw [hod] at hlen2; simp at hlen2
    | cons o2 rest =>
      cases rest with
      | nil => rw [hod] at hlen2; simp at hlen2
      | cons o1 rest2 =>
        cases rest2 with
        | cons _ _ => rw [hod] at hlen2; simp at hlen2
        | nil =>
          have ho2 := hod_ge3 o2 (by rw [hod]; exact List.mem_cons_self)
          have ho1 := hod_ge3 o1 (by rw [hod]; exact List.mem_cons_of_mem _ List.mem_cons_self)
          rw [hod] at hod_dec
          simp only [isStrictlyDec, isStrictlyDecLt, Bool.and_eq_true, decide_eq_true_eq] at hod_dec
          let a1 := (o1 - 1) / 2
          let a2 := (o2 - 1) / 2
          have ho1_eq : o1 = 2 * a1 + 1 := by omega
          have ho2_eq : o2 = 2 * a2 + 1 := by omega
          have hsep : ∀ e ∈ evenParts l, ∀ o ∈ oddParts l, o < e := by
            intro e he o ho
            cases hev_last : (evenParts l).getLast? with
            | none => have := List.getLast?_eq_none_iff.mp hev_last; rw [this] at he; cases he
            | some eMin =>
              cases hod_head : (oddParts l).head? with
              | none => have := List.head?_eq_none_iff.mp hod_head; rw [this] at ho; cases ho
              | some oMax =>
                rw [hev_last, hod_head] at hsep_opt
                simp only [decide_eq_true_eq] at hsep_opt
                have h1 := getLast_le_of_isWeaklyDec (isWeaklyDec_filter hdec) hev_last he
                have h2 := le_head_of_isWeaklyDec (isWeaklyDec_of_isStrictlyDec (by rw [hod]; simp [isStrictlyDec, isStrictlyDecLt, hod_dec.1])) hod_head ho
                omega
          have hl_eq : l = evenParts l ++ [2 * a2 + 1, 2 * a1 + 1] := by
            have := eq_evenParts_append_oddParts hdec hsep
            rw [hod, ho2_eq, ho1_eq] at this
            exact this
          have hsum_bs : 2 * listSum ((evenParts l).map (· / 2)) = listSum (evenParts l) := by
            have : ∀ L : List Nat, (∀ x ∈ L, x % 2 = 0) → 2 * listSum (L.map (· / 2)) = listSum L := by
              intro L hL; induction L with
              | nil => rfl
              | cons x xs ih =>
                have hx := hL x List.mem_cons_self
                have ih' := ih (fun y hy => hL y (List.mem_cons_of_mem x hy))
                simp only [List.map_cons, listSum_cons]; omega
            exact this (evenParts l) hev_even
          have hsum_od : listSum (oddParts l) = 2 * a2 + 2 * a1 + 2 := by
            rw [hod, ho2_eq, ho1_eq]; simp [listSum]; omega
          have htot := listSum_even_add_odd l
          have hbs_dec : isWeaklyDec ((evenParts l).map (· / 2)) = true := by
            have hmap : ∀ (ub : Nat) (L : List Nat), isWeaklyDecLe ub L = true →
                isWeaklyDecLe (ub / 2) (L.map (· / 2)) = true := by
              intro ub L; induction L generalizing ub with
              | nil => intro _; rfl
              | cons x xs ih =>
                simp only [isWeaklyDecLe, List.map_cons, Bool.and_eq_true, decide_eq_true_eq]
                intro ⟨hx, hxs⟩; exact ⟨Nat.div_le_div_right hx, ih x hxs⟩
            have hev_dec : isWeaklyDec (evenParts l) = true := isWeaklyDec_filter hdec
            cases he : evenParts l with
            | nil => rfl
            | cons x xs => rw [he] at hev_dec; exact hmap x xs hev_dec
          have hbs_ge : ∀ b ∈ (evenParts l).map (· / 2), a2 + 1 ≤ b := by
            intro b hb
            rcases List.mem_map.mp hb with ⟨e, he, rfl⟩
            have hlt := hsep e he o2 (by rw [hod]; exact List.mem_cons_self)
            have he0 := hev_even e he
            omega
          refine ⟨a1, a2, by omega, by omega, by omega, by rw [ho2_eq, ho1_eq], ?_, hl_eq⟩
          rw [mem_enumPartGeK]
          refine ⟨?_, allGe_iff.mpr hbs_ge⟩
          simp only [isPartition, Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨⟨hbs_dec, allGe_iff.mpr (fun b hb => by have := hbs_ge b hb; omega)⟩, by omega⟩
  let getA2 : List Nat → Nat := fun l => ((oddParts l).headD 0 - 1) / 2
  let getA1 : List Nat → Nat := fun l => (((oddParts l).tail).headD 0 - 1) / 2
  have hb2 : ∀ l ∈ L1, 1 ≤ getA2 l ∧ getA2 l ≤ m := by
    intro l hl
    rcases hodd_pair l hl with ⟨a1, a2, ha1, ha12, hsum, hod, _, _⟩
    dsimp only [getA2]; rw [hod]; simp; omega
  refine Nat.le_trans (length_le_sum_filter L1 getA2 m hb2) (sum1To_le_sum1To ?_)
  intro a2 ha2_1 ha2_m
  let L1_a2 := L1.filter (fun l => decide (getA2 l = a2))
  have hb1 : ∀ l ∈ L1_a2, 1 ≤ getA1 l ∧ getA1 l ≤ a2 := by
    intro l hl
    have ⟨hl1, ha2_eq⟩ := mem_filter_iff.mp hl
    simp only [decide_eq_true_eq] at ha2_eq
    rcases hodd_pair l hl1 with ⟨a1, a2', ha1, ha12, _, hod, _, _⟩
    dsimp only [getA2] at ha2_eq; rw [hod] at ha2_eq; simp at ha2_eq
    dsimp only [getA1]; rw [hod]; simp; omega
  refine Nat.le_trans (length_le_sum_filter L1_a2 getA1 a2 hb1) (sum1To_le_sum1To ?_)
  intro a1 ha1_1 ha1_a2
  let L1_a2_a1 := L1_a2.filter (fun l => decide (getA1 l = a1))
  by_cases hcond : a1 < a2 ∧ a1 + a2 + 1 ≤ m
  · simp only [hcond]
    unfold partGeKCount
    apply length_le_of_inj L1_a2_a1 (enumPartGeK (a2 + 1) (m - a1 - a2 - 1)) (fun l => (evenParts l).map (· / 2))
    · exact (((nodup_enumQOdEuA (2 * m)).filter _).filter _).filter _
    · intro l hl
      have ⟨hl_a2, ha1_eq⟩ := mem_filter_iff.mp hl
      have ⟨hl1, ha2_eq⟩ := mem_filter_iff.mp hl_a2
      simp only [decide_eq_true_eq] at ha1_eq ha2_eq
      rcases hodd_pair l hl1 with ⟨a1', a2', _, _, _, hod, hmem, _⟩
      dsimp only [getA2] at ha2_eq; rw [hod] at ha2_eq; simp at ha2_eq
      dsimp only [getA1] at ha1_eq; rw [hod] at ha1_eq; simp at ha1_eq
      have : a2' = a2 := by omega
      have : a1' = a1 := by omega
      subst ‹a2' = a2›; subst ‹a1' = a1›
      exact hmem
    · intro l₁ hl₁ l₂ hl₂ heq
      have ⟨hl₁_a2, ha1_1⟩ := mem_filter_iff.mp hl₁
      have ⟨hl₁_1, ha2_1⟩ := mem_filter_iff.mp hl₁_a2
      have ⟨hl₂_a2, ha1_2⟩ := mem_filter_iff.mp hl₂
      have ⟨hl₂_1, ha2_2⟩ := mem_filter_iff.mp hl₂_a2
      simp only [decide_eq_true_eq] at ha1_1 ha2_1 ha1_2 ha2_2
      rcases hodd_pair l₁ hl₁_1 with ⟨a1₁, a2₁, _, _, _, hod₁, _, hl₁_eq⟩
      rcases hodd_pair l₂ hl₂_1 with ⟨a1₂, a2₂, _, _, _, hod₂, _, hl₂_eq⟩
      dsimp only [getA2] at ha2_1 ha2_2; rw [hod₁] at ha2_1; rw [hod₂] at ha2_2; simp at ha2_1 ha2_2
      dsimp only [getA1] at ha1_1 ha1_2; rw [hod₁] at ha1_1; rw [hod₂] at ha1_2; simp at ha1_1 ha1_2
      have hev_eq : evenParts l₁ = evenParts l₂ := by
        have hmap : ∀ L : List Nat, (∀ x ∈ L, x % 2 = 0) → (L.map (· / 2)).map (fun b => 2 * b) = L := by
          intro L hL; induction L with
          | nil => rfl
          | cons x xs ih =>
            have hx := hL x List.mem_cons_self
            simp only [List.map_cons, List.cons.injEq]
            exact ⟨by omega, ih (fun y hy => hL y (List.mem_cons_of_mem x hy))⟩
        have h1 := hmap (evenParts l₁) (fun x hx => (mem_evenParts.mp hx).2)
        have h2 := hmap (evenParts l₂) (fun x hx => (mem_evenParts.mp hx).2)
        rw [← h1, ← h2, heq]
      rw [hl₁_eq, hl₂_eq, hev_eq]
      have : a2₁ = a2₂ := by omega
      have : a1₁ = a1₂ := by omega
      rw [‹a2₁ = a2₂›, ‹a1₁ = a1₂›]
  · simp only [hcond, ↓reduceIte]
    cases hL : L1_a2_a1 with
    | nil => change L1_a2_a1.length ≤ 0; rw [hL]; exact Nat.le_refl 0
    | cons l _ =>
      have hl : l ∈ L1_a2_a1 := by rw [hL]; exact List.mem_cons_self
      have ⟨hl_a2, ha1_eq⟩ := mem_filter_iff.mp hl
      have ⟨hl1, ha2_eq⟩ := mem_filter_iff.mp hl_a2
      simp only [decide_eq_true_eq] at ha1_eq ha2_eq
      rcases hodd_pair l hl1 with ⟨a1', a2', _, ha12', hsum', hod, _, _⟩
      dsimp only [getA2] at ha2_eq; rw [hod] at ha2_eq; simp at ha2_eq
      dsimp only [getA1] at ha1_eq; rw [hod] at ha1_eq; simp at ha1_eq
      omega

/-- Tighter existence bound for `t ≥ 2`: any `l ∈ enumQOdEuA (2 * m)` with `2 * t` odd parts
    satisfies `2 * t * (t + 1) ≤ m`. -/
theorem odd_len_ge_bound {m t : Nat} {l : List Nat}
    (hl : l ∈ enumQOdEuA (2 * m)) (ht : (oddParts l).length = 2 * t) :
    2 * t * (t + 1) ≤ m := by
  rw [mem_enumQOdEuA] at hl
  simp only [isQOdEuA, Bool.and_eq_true, decide_eq_true_eq] at hl
  rcases hl with ⟨⟨⟨⟨⟨_, hge2⟩, hsum⟩, hod_dec⟩, _⟩, _⟩
  have hod_ge3 : ∀ x ∈ oddParts l, x % 2 = 1 ∧ 3 ≤ x := by
    intro x hx
    have ⟨hxl, hx1⟩ := mem_oddParts.mp hx
    exact ⟨hx1, by have := allGe_iff.mp hge2 x hxl; omega⟩
  have hsum_od_ge : ∀ (L : List Nat), isStrictlyDec L = true → (∀ x ∈ L, x % 2 = 1 ∧ 3 ≤ x) →
      L.length * (L.length + 2) ≤ listSum L := by
    intro L
    induction L with
    | nil => intro _ _; simp [listSum]
    | cons x xs ih =>
      intro hL hodd
      cases xs with
      | nil =>
        have := (hodd x List.mem_cons_self).2
        simp [listSum]; omega
      | cons y ys =>
        simp only [isStrictlyDec, isStrictlyDecLt, Bool.and_eq_true, decide_eq_true_eq] at hL
        have ih' := ih hL.2 (fun z hz => hodd z (List.mem_cons_of_mem x hz))
        have hhead_ge : ∀ (M : List Nat) (a : Nat), isStrictlyDec (a :: M) = true →
            (∀ z ∈ a :: M, z % 2 = 1 ∧ 3 ≤ z) → 2 * M.length + 3 ≤ a := by
          intro M; induction M with
          | nil => intro a _ h; have := (h a List.mem_cons_self).2; simp; omega
          | cons b bs ihM =>
            intro a hM hoddM
            simp only [isStrictlyDec, isStrictlyDecLt, Bool.and_eq_true, decide_eq_true_eq] at hM
            have hrec := ihM b hM.2 (fun z hz => hoddM z (List.mem_cons_of_mem a hz))
            have ha1 := (hoddM a List.mem_cons_self).1
            have hb1 := (hoddM b (List.mem_cons_of_mem a List.mem_cons_self)).1
            simp only [List.length_cons]; omega
        have hxge := hhead_ge (y :: ys) x (by simp [isStrictlyDec, isStrictlyDecLt, hL.1, hL.2]) hodd
        simp only [List.length_cons, listSum_cons] at ih' hxge ⊢
        have hmul1 : (ys.length + 1 + 1) * (ys.length + 1 + 1 + 2) =
            (ys.length + 1) * (ys.length + 1 + 2) + 2 * (ys.length + 1) + 3 := by
          have ha : (ys.length + 1 + 1) * (ys.length + 1 + 1 + 2) =
              (ys.length + 1) * (ys.length + 1 + 1 + 2) + 1 * (ys.length + 1 + 1 + 2) := Nat.add_mul _ _ _
          have hb : (ys.length + 1) * (ys.length + 1 + 1 + 2) =
              (ys.length + 1) * (ys.length + 1 + 2) + (ys.length + 1) * 1 := by
            have : ys.length + 1 + 1 + 2 = (ys.length + 1 + 2) + 1 := by omega
            rw [this, Nat.mul_add]
          rw [ha, hb, Nat.one_mul, Nat.mul_one]; omega
        omega
  have h1 := hsum_od_ge (oddParts l) hod_dec hod_ge3
  rw [ht] at h1
  have htot := listSum_even_add_odd l
  have h2 : (2 * t) * (2 * t + 2) = 2 * (2 * t * (t + 1)) := by
    have ha : 2 * t + 2 = 2 * (t + 1) := by omega
    rw [ha, Nat.mul_left_comm (2 * t) 2 (t + 1)]
  omega

/-- Combined bound for `1 ≤ m ≤ 54`: `qOdEuCount (2 * m) ≤ t1_bound + ∑_{t=2}^m (if 2t(t+1) ≤ m then p2(m - 2t(t-1)) else 0)`. -/
theorem qOdEuCount_le_sharp (m : Nat) (hm : 1 ≤ m) :
    qOdEuCount (2 * m) ≤
      sum1To m (fun a2 => sum1To a2 (fun a1 =>
        if a1 < a2 ∧ a1 + a2 + 1 ≤ m then partGeKCount (a2 + 1) (m - a1 - a2 - 1) else 0)) +
      sum1To m (fun t => if 2 ≤ t ∧ 2 * t * (t + 1) ≤ m then partGe2Count (m - 2 * t * (t - 1)) else 0) := by
  unfold qOdEuCount
  let L := enumQOdEuA (2 * m)
  have hbound : ∀ l ∈ L, 1 ≤ (oddParts l).length / 2 ∧ (oddParts l).length / 2 ≤ m := by
    intro l hl
    have hl' := hl
    rw [mem_enumQOdEuA] at hl'
    simp only [isQOdEuA, Bool.and_eq_true, decide_eq_true_eq] at hl'
    rcases hl' with ⟨⟨⟨⟨⟨_, hge2⟩, hsum⟩, _⟩, hod_ne⟩, _⟩
    have h1 := listSum_even_add_odd l
    have h2 := listSum_mod2_even (evenParts l) (fun x hx => (mem_evenParts.mp hx).2)
    have h3 := listSum_mod2_odd (oddParts l) (fun x hx => (mem_oddParts.mp hx).2)
    have hlen_pos : 0 < (oddParts l).length := by
      cases h : oddParts l with | nil => rw [h] at hod_ne; simp at hod_ne | cons _ _ => simp
    have hlen_le : 3 * (oddParts l).length ≤ listSum (oddParts l) := by
      have : ∀ xs : List Nat, (∀ x ∈ xs, 3 ≤ x) → 3 * xs.length ≤ listSum xs := by
        intro xs hxs; induction xs with
        | nil => simp
        | cons x rest ihr =>
          have hx := hxs x List.mem_cons_self
          have hr := ihr (fun y hy => hxs y (List.mem_cons_of_mem x hy))
          simp only [List.length_cons, listSum_cons]; omega
      exact this (oddParts l) (fun x hx => by
        have ⟨hxl, hx1⟩ := mem_oddParts.mp hx
        have hx2 := allGe_iff.mp hge2 x hxl; omega)
    omega
  have hsplit := length_le_sum_filter L (fun l => (oddParts l).length / 2) m hbound
  have hpull1 : ∀ k (f : Nat → Nat), 1 ≤ k →
      sum1To k f = f 1 + sum1To k (fun t => if 2 ≤ t then f t else 0) := by
    intro k f hk
    induction k with
    | zero => omega
    | succ k' ih =>
      cases k' with
      | zero => simp [sum1To]
      | succ k'' =>
        have ih' := ih (Nat.succ_pos k'')
        simp only [sum1To] at ih' ⊢
        have hge2 : 2 ≤ k'' + 2 := by omega
        simp only [hge2, ↓reduceIte]
        omega
  rw [hpull1 m _ hm] at hsplit
  have ht1 := qOdEu_t1_bound m
  have ht2 : sum1To m (fun t => if 2 ≤ t then (L.filter (fun x => decide ((oddParts x).length / 2 = t))).length else 0) ≤
      sum1To m (fun t => if 2 ≤ t ∧ 2 * t * (t + 1) ≤ m then partGe2Count (m - 2 * t * (t - 1)) else 0) := by
    apply sum1To_le_sum1To
    intro t ht1_le _
    by_cases ht2_ge : 2 ≤ t
    · simp only [ht2_ge, true_and, ↓reduceIte]
      let Lt := L.filter (fun l => decide ((oddParts l).length / 2 = t))
      have heven_len : ∀ l ∈ L, (oddParts l).length % 2 = 0 := by
        intro l hlL
        rw [mem_enumQOdEuA] at hlL
        simp only [isQOdEuA, Bool.and_eq_true, decide_eq_true_eq] at hlL
        have h1 := listSum_even_add_odd l
        have h2 := listSum_mod2_even (evenParts l) (fun x hx => (mem_evenParts.mp hx).2)
        have h3 := listSum_mod2_odd (oddParts l) (fun x hx => (mem_oddParts.mp hx).2)
        omega
      by_cases h2tt : 2 * t * (t + 1) ≤ m
      · simp only [h2tt, ↓reduceIte]
        unfold partGe2Count
        apply length_le_of_inj Lt (enumPartitionsGe2 (m - 2 * t * (t - 1))) phiShift
        · exact (nodup_enumQOdEuA (2 * m)).filter _
        · intro l hl
          have ⟨hlL, hlt⟩ := mem_filter_iff.mp hl
          simp only [decide_eq_true_eq] at hlt
          have hlen_eq : (oddParts l).length = 2 * t := by have := heven_len l hlL; omega
          exact (phiShift_props hlL hlen_eq).2.2.1
        · intro l₁ hl₁ l₂ hl₂ heq
          have ⟨hl₁L, hlt₁⟩ := mem_filter_iff.mp hl₁
          have ⟨hl₂L, hlt₂⟩ := mem_filter_iff.mp hl₂
          simp only [decide_eq_true_eq] at hlt₁ hlt₂
          have hlen₁ : (oddParts l₁).length = 2 * t := by have := heven_len l₁ hl₁L; omega
          have hlen₂ : (oddParts l₂).length = 2 * t := by have := heven_len l₂ hl₂L; omega
          have hinv₁ := (phiShift_props hl₁L hlen₁).2.2.2
          have hinv₂ := (phiShift_props hl₂L hlen₂).2.2.2
          rw [← hinv₁, ← hinv₂, heq]
      · simp only [h2tt, ↓reduceIte]
        cases hLt : Lt with
        | nil => change Lt.length ≤ 0; rw [hLt]; exact Nat.le_refl 0
        | cons l _ =>
          have hl : l ∈ Lt := by rw [hLt]; exact List.mem_cons_self
          have ⟨hlL, hlt⟩ := mem_filter_iff.mp hl
          simp only [decide_eq_true_eq] at hlt
          have hlen_eq : (oddParts l).length = 2 * t := by have := heven_len l hlL; omega
          exact absurd (odd_len_ge_bound hlL hlen_eq) h2tt
    · simp only [ht2_ge, false_and, ↓reduceIte]; exact Nat.le_refl 0
  dsimp only [L] at hsplit ht2; omega

/-! ### Section 5: Kernel-Verified Check for `1 ≤ m ≤ 54` and Combined `base_1_113` -/

def sharpUBCheck (m : Nat) : Bool :=
  let t1 := sumRange 1 m (fun a2 => sumRange 1 a2 (fun a1 =>
    match Nat.blt a1 a2 with
    | true =>
      match Nat.ble (a1 + a2 + 1) m with
      | true => pGeKGet (a2 + 1) (m - a1 - a2 - 1)
      | false => 0
    | false => 0))
  let t2 := sumRange 2 5 (fun t =>
    match Nat.ble (2 * t * (t + 1)) m with
    | true => p2Tree.get (m - 2 * t * (t - 1))
    | false => 0)
  Nat.blt (4 * (t1 + t2)) (pTree.get m)

theorem base_1_35_ok : checkRange 1 35 sharpUBCheck = true := rfl
theorem base_36_54_ok : checkRange 36 54 sharpUBCheck = true := rfl

theorem base_1_54 (m : Nat) (h1 : 1 ≤ m) (h2 : m ≤ 54) :
    4 * qOdEuCount (2 * m) < partCount m := by
  have hc : sharpUBCheck m = true := by
    by_cases h35 : m ≤ 35
    · exact checkRange_sound base_1_35_ok m h1 h35
    · exact checkRange_sound base_36_54_ok m (by omega) h2
  unfold sharpUBCheck at hc
  rw [Nat.blt_eq, pTree_eq m (by omega)] at hc
  have hB := qOdEuCount_le_sharp m h1
  have ht1_le : sum1To m (fun a2 => sum1To a2 (fun a1 =>
        if a1 < a2 ∧ a1 + a2 + 1 ≤ m then partGeKCount (a2 + 1) (m - a1 - a2 - 1) else 0)) ≤
      sumRange 1 m (fun a2 => sumRange 1 a2 (fun a1 =>
        match Nat.blt a1 a2 with
        | true =>
          match Nat.ble (a1 + a2 + 1) m with
          | true => pGeKGet (a2 + 1) (m - a1 - a2 - 1)
          | false => 0
        | false => 0)) := by
    rw [sumRange_1_eq_sum1To m (by omega)]
    apply sum1To_le_sum1To
    intro a2 ha2_1 ha2_m
    rw [sumRange_1_eq_sum1To a2 (by omega)]
    apply sum1To_le_sum1To
    intro a1 ha1_1 ha1_a2
    by_cases hlt : a1 < a2
    · rw [Nat.blt_eq.mpr hlt]; simp only
      by_cases hle : a1 + a2 + 1 ≤ m
      · rw [Nat.ble_eq.mpr hle]; simp only [hlt, hle, and_self, ↓reduceIte]
        exact pGeK_le_tree ((55 - (a2 + 1)) + (m - a1 - a2 - 1)) (a2 + 1) (m - a1 - a2 - 1)
          (by omega) (by omega) (by omega) rfl
      · have hbf : Nat.ble (a1 + a2 + 1) m = false := by
          cases hb : Nat.ble (a1 + a2 + 1) m with
          | false => rfl
          | true => exact absurd (Nat.ble_eq.mp hb) hle
        rw [hbf]; simp only [hlt, hle, and_false, ↓reduceIte]; exact Nat.le_refl 0
    · rw [nat_blt_false hlt]; simp only [hlt, false_and, ↓reduceIte]; exact Nat.le_refl 0
  have ht2_le : sum1To m (fun t => if 2 ≤ t ∧ 2 * t * (t + 1) ≤ m then partGe2Count (m - 2 * t * (t - 1)) else 0) ≤
      sumRange 2 5 (fun t =>
        match Nat.ble (2 * t * (t + 1)) m with
        | true => p2Tree.get (m - 2 * t * (t - 1))
        | false => 0) := by
    have hsr : sumRange 2 5 (fun t =>
        match Nat.ble (2 * t * (t + 1)) m with
        | true => p2Tree.get (m - 2 * t * (t - 1))
        | false => 0) =
        sum1To 5 (fun t => if 2 ≤ t ∧ 2 * t * (t + 1) ≤ m then partGe2Count (m - 2 * t * (t - 1)) else 0) := by
      let g := fun t =>
        match Nat.ble (2 * t * (t + 1)) m with
        | true => p2Tree.get (m - 2 * t * (t - 1))
        | false => 0
      have hdiff := sumRangeFuel_eq_sum1To_diff g 10 2 5 (by omega) (by omega) (by decide)
      change sumRange 2 5 g + sum1To 1 g = sum1To 5 g at hdiff
      have hg1 : sum1To 1 g = g 1 := by simp [sum1To]
      have h5 : sum1To 5 g = g 1 + sum1To 5 (fun t => if 2 ≤ t then g t else 0) := by
        simp [sum1To]; omega
      have hsum_eq : sumRange 2 5 g = sum1To 5 (fun t => if 2 ≤ t then g t else 0) := by omega
      rw [hsum_eq]
      apply sum1To_congr
      intro t ht1 ht5
      by_cases ht2 : 2 ≤ t
      · simp only [ht2, true_and, ↓reduceIte, g]
        by_cases hle : 2 * t * (t + 1) ≤ m
        · rw [Nat.ble_eq.mpr hle]; simp only [hle, ↓reduceIte]
          exact p2Tree_eq _ (by omega)
        · have hbf : Nat.ble (2 * t * (t + 1)) m = false := by
            cases hb : Nat.ble (2 * t * (t + 1)) m with
            | false => rfl
            | true => exact absurd (Nat.ble_eq.mp hb) hle
          rw [hbf]; simp only [hle, ↓reduceIte]
      · simp only [ht2, false_and, ↓reduceIte]
    rw [hsr]
    by_cases hm5 : m ≤ 5
    · have hmono : ∀ a b (f : Nat → Nat), a ≤ b → sum1To a f ≤ sum1To b f := by
        intro a b f hab; induction b with
        | zero =>
          have ha0 : a = 0 := by omega
          rw [ha0]; exact Nat.le_refl 0
        | succ b' ihb =>
          by_cases h : a ≤ b'
          · have := ihb h; simp only [sum1To]; omega
          · have hab' : a = b' + 1 := by omega
            rw [hab']; exact Nat.le_refl _
      exact hmono m 5 _ hm5
    · have hsplit : ∀ k, 5 ≤ k →
          sum1To k (fun t => if 2 ≤ t ∧ 2 * t * (t + 1) ≤ m then partGe2Count (m - 2 * t * (t - 1)) else 0) =
          sum1To 5 (fun t => if 2 ≤ t ∧ 2 * t * (t + 1) ≤ m then partGe2Count (m - 2 * t * (t - 1)) else 0) := by
        intro k hk
        induction k with
        | zero => omega
        | succ k' ih =>
          by_cases hk5 : 5 ≤ k'
          · have hstep : sum1To (k' + 1) (fun t => if 2 ≤ t ∧ 2 * t * (t + 1) ≤ m then partGe2Count (m - 2 * t * (t - 1)) else 0) =
                sum1To k' (fun t => if 2 ≤ t ∧ 2 * t * (t + 1) ≤ m then partGe2Count (m - 2 * t * (t - 1)) else 0) +
                (if 2 ≤ k' + 1 ∧ 2 * (k' + 1) * (k' + 1 + 1) ≤ m then partGe2Count (m - 2 * (k' + 1) * (k' + 1 - 1)) else 0) := rfl
            rw [hstep, ih hk5]
            have hgt : ¬ (2 ≤ k' + 1 ∧ 2 * (k' + 1) * (k' + 1 + 1) ≤ m) := by
              have hmul : 6 * 7 ≤ (k' + 1) * (k' + 1 + 1) := Nat.mul_le_mul (by omega) (by omega)
              have hmul2 : 2 * (k' + 1) * (k' + 1 + 1) = 2 * ((k' + 1) * (k' + 1 + 1)) := Nat.mul_assoc 2 _ _
              omega
            simp only [hgt, ↓reduceIte, Nat.add_zero]
          · have : k' + 1 = 5 := by omega
            rw [this]
      rw [hsplit m (by omega)]
      exact Nat.le_refl _
  omega

/-- Combined finite base case: for all `1 ≤ m ≤ 113`, `4 * qOdEuCount (2 * m) < partCount m`. -/
theorem base_1_113 (m : Nat) (h1 : 1 ≤ m) (h2 : m ≤ 113) :
    4 * qOdEuCount (2 * m) < partCount m := by
  by_cases h54 : m ≤ 54
  · exact base_1_54 m h1 h54
  · exact base_55_113 m (by omega) h2

end AlanaziPart1
