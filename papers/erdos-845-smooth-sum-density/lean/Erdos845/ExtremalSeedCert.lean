import Erdos845.SeedCert

/-!
# Erdős Problem #845: Kernel-Verified Seed Certificates for Spread `8192 / 2187` (`extremal.tex`, v1.3.0)

Provides pure kernel-verified (`decide`, zero `native_decide`, zero custom axioms) finite
exclusion certificates for the base level of the v1.3.0 extremal infinite family:

- `n0Ext = 591400663683884607830`
- `aExt = 7487812485248974848 = 2^31 * 3^20`
- `bExt = 28047626830891450368 = 2^44 * 3^13` (`bExt / aExt = 8192 / 2187`)
- `AExt = 9349208943630483456 = bExt / 3 = 2^44 * 3^12`
- `PExt = 12157665459056928801 = 3^40`
- `s0Ext = 18446744073709551616 = 2^64`

Certificates proved:
1. `ext_total_smooth_le_A_lt_n0`: Sum of all `3`-smooth integers `≤ AExt` is `< n0Ext`.
2. `ext_cutoff_sound`: No distinct `3`-smooth subset of `(AExt, bExt]` has sum `≤ n0Ext`
   and `≡ n0Ext (mod 2^64)` (119 nodes via 2-adic gcd pruning).
3. `ext_lower_ratio_sound`: No distinct `3`-smooth subset of `[1, bExt]` with pairwise
   ratio `< 8192 / 2187` and least term `> aExt / 3` has sum `≥ n0Ext` and `≡ n0Ext (mod 3^40)`
   (141 windows via exact 3-adic row-carry interval propagation `ucLoop`).
4. `ext_upper_ratio_sound`: No distinct `3`-smooth subset of `(aExt, highMaxExt]` with pairwise
   ratio `< 8192 / 2187` has sum `≡ n0Ext (mod 3^40)` (90 windows via `ucLoop`).
-/

namespace Erdos845

def n0Ext : Nat := 591400663683884607830
def aExt : Nat := 7487812485248974848
def bExt : Nat := 28047626830891450368
def AExt : Nat := 9349208943630483456
def PExt : Nat := 12157665459056928801
def s0Ext : Nat := 18446744073709551616
def highMaxExt : Nat := 35019990702432976895

/-! ### Complete enumeration of `3`-smooth numbers `≤ highMaxExt` (row-structured for low recursion depth) -/

/-- Row `i` of `3`-smooth numbers `2^i * 3^j ≤ bound` (`j < 42`). -/
def smoothRowExt (bound i : Nat) : List Nat :=
  (List.range 42).filterMap (fun j =>
    let w := 2 ^ i * 3 ^ j
    if w ≤ bound then some w else none)

/-- All 65 rows of `3`-smooth numbers `≤ bound`. -/
def smoothRowsExt (bound : Nat) : List (List Nat) :=
  (List.range 65).map (smoothRowExt bound)

/-- Flat list of all `3`-smooth numbers `≤ bound` (for `bound ≤ highMaxExt`). -/
def smoothUpToExt (bound : Nat) : List Nat :=
  (smoothRowsExt bound).flatten

theorem mem_smoothRowsExt {bound w : Nat} (hb : bound ≤ highMaxExt) (hs : Is3Smooth w)
    (hw : w ≤ bound) : ∃ row ∈ smoothRowsExt bound, w ∈ row := by
  obtain ⟨i, j, rfl⟩ := hs
  have hi : i < 65 := by
    apply Classical.byContradiction
    intro hge
    have h1 : 2 ^ 65 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 1 ≤ 3 ^ j := Nat.pow_pos (by omega)
    have h3 : 2 ^ 65 * 1 ≤ 2 ^ i * 3 ^ j := Nat.mul_le_mul h1 h2
    have h4 : 2 ^ 65 = 36893488147419103232 := by decide
    dsimp only [highMaxExt] at hb
    omega
  have hj : j < 42 := by
    apply Classical.byContradiction
    intro hge
    have h1 : 3 ^ 42 ≤ 3 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 1 ≤ 2 ^ i := Nat.pow_pos (by omega)
    have h3 : 1 * 3 ^ 42 ≤ 2 ^ i * 3 ^ j := Nat.mul_le_mul h2 h1
    have h4 : 3 ^ 42 = 109418989131512359209 := by decide
    dsimp only [highMaxExt] at hb
    omega
  refine ⟨smoothRowExt bound i, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩, ?_⟩
  exact List.mem_filterMap.mpr ⟨j, List.mem_range.mpr hj, by simp [hw]⟩

theorem mem_smoothUpToExt {bound w : Nat} (hb : bound ≤ highMaxExt) (hs : Is3Smooth w)
    (hw : w ≤ bound) : w ∈ smoothUpToExt bound :=
  List.mem_flatten.mpr (mem_smoothRowsExt hb hs hw)

theorem sum_flatten_eq (LL : List (List Nat)) : LL.flatten.sum = (LL.map List.sum).sum := by
  induction LL with
  | nil => simp
  | cons L Ls ih => simp [List.sum_append, ih]

/-! ### Certificate 1: Sum of all `3`-smooth integers `≤ AExt` is `< n0Ext` -/

theorem smoothRowsExt_A_sum_lt : ((smoothRowsExt AExt).map List.sum).sum < n0Ext := by decide

theorem ext_total_smooth_le_A_lt_n0 {S : List Nat} (hnd : S.Nodup)
    (hs : ∀ w ∈ S, Is3Smooth w) (hle : ∀ w ∈ S, w ≤ AExt) : S.sum < n0Ext := by
  have hsub : ∀ w ∈ S, w ∈ smoothUpToExt AExt :=
    fun w hw => mem_smoothUpToExt (by decide) (hs w hw) (hle w hw)
  have hle_sum := sum_le_of_nodup_subset hnd hsub
  rw [smoothUpToExt, sum_flatten_eq] at hle_sum
  exact Nat.lt_of_le_of_lt hle_sum smoothRowsExt_A_sum_lt

/-! ### Certificate 2: Cutoff exclusion `(AExt, bExt]` mod `2^64` (119 nodes) -/

/-- All 65 `3`-smooth numbers in `(AExt, bExt]` ordered by increasing `2`-adic valuation. -/
def cutoffPoolExt : List Nat :=
  [ 12157665459056928801, 24315330918113857602, 16210220612075905068,
    10806813741383936712, 21613627482767873424, 14409084988511915616,
    9606056659007943744,  19212113318015887488, 12808075545343924992,
    25616151090687849984, 17077434060458566656, 11384956040305711104,
    22769912080611422208, 15179941387074281472, 10119960924716187648,
    20239921849432375296, 13493281232954916864, 26986562465909833728,
    17991041643939889152, 11994027762626592768, 23988055525253185536,
    15992037016835457024, 10661358011223638016, 21322716022447276032,
    14215144014964850688, 9476762676643233792,  18953525353286467584,
    12635683568857645056, 25271367137715290112, 16847578091810193408,
    11231718727873462272, 22463437455746924544, 14975624970497949696,
    9983749980331966464,  19967499960663932928, 13311666640442621952,
    26623333280885243904, 17748888853923495936, 11832592569282330624,
    23665185138564661248, 15776790092376440832, 10517860061584293888,
    21035720123168587776, 14023813415445725184, 28047626830891450368,
    18698417887260966912, 12465611924840644608, 24931223849681289216,
    16620815899787526144, 11080543933191684096, 22161087866383368192,
    14774058577588912128, 9849372385059274752,  19698744770118549504,
    13132496513412366336, 26264993026824732672, 17509995351216488448,
    11673330234144325632, 23346660468288651264, 15564440312192434176,
    10376293541461622784, 20752587082923245568, 13835058055282163712,
    27670116110564327424, 18446744073709551616 ]

theorem cutoffPoolExt_complete :
    (smoothRowsExt bExt).all (fun row =>
      row.all (fun w => if AExt < w then decide (w ∈ cutoffPoolExt) else true)) = true := by
  decide

theorem cutoffPoolExt_check : checkNoLeMod s0Ext n0Ext n0Ext cutoffPoolExt 0 = true := by
  decide

theorem ext_cutoff_sound {S : List Nat} (hnd : S.Nodup) (hs : ∀ w ∈ S, Is3Smooth w)
    (hlo : ∀ w ∈ S, AExt < w) (hhi : ∀ w ∈ S, w ≤ bExt) :
    ¬ (S.sum ≤ n0Ext ∧ S.sum % s0Ext = n0Ext % s0Ext) := by
  have hsub : ∀ w ∈ S, w ∈ cutoffPoolExt := by
    intro w hw
    obtain ⟨row, hrow, hwr⟩ := mem_smoothRowsExt (bound := bExt) (by decide) (hs w hw) (hhi w hw)
    have hall1 := List.all_eq_true.mp cutoffPoolExt_complete row hrow
    have hall2 := List.all_eq_true.mp hall1 w hwr
    simp [hlo w hw] at hall2
    exact hall2
  simpa using checkNoLeMod_sound s0Ext n0Ext n0Ext cutoffPoolExt 0 cutoffPoolExt_check S hnd hsub

/-! ### Exact 3-adic Row-Carry Interval Propagation (`ucLoop`) and Soundness -/

/-- Exact `3`-adic valuation up to `fuel`. -/
def v3Aux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n % 3 == 0 then 1 + v3Aux fuel (n / 3) else 0

theorem pow2_mod3_ne_zero (i : Nat) : 2 ^ i % 3 ≠ 0 := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [Nat.pow_succ, Nat.mul_mod]
    have hlt := Nat.mod_lt (2 ^ i) (by omega : 0 < 3)
    omega

theorem v3Aux_pow2_mul_pow3 (i : Nat) : ∀ fuel j : Nat, j ≤ fuel →
    v3Aux fuel (2 ^ i * 3 ^ j) = j := by
  intro fuel
  induction fuel with
  | zero =>
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0; rfl
  | succ fuel ih =>
    intro j hj
    cases j with
    | zero =>
      unfold v3Aux
      simp only [Nat.pow_zero, Nat.mul_one]
      have hne := pow2_mod3_ne_zero i
      have hbeq : (2 ^ i % 3 == 0) = false := beq_false_of_ne hne
      simp [hbeq]
    | succ j =>
      unfold v3Aux
      have hdiv : 2 ^ i * 3 ^ (j + 1) = (2 ^ i * 3 ^ j) * 3 := by
        rw [Nat.pow_succ, Nat.mul_assoc]
      have hmod0 : (2 ^ i * 3 ^ (j + 1)) % 3 = 0 := by
        rw [hdiv]; exact Nat.mul_mod_left _ 3
      have hq : (2 ^ i * 3 ^ (j + 1)) / 3 = 2 ^ i * 3 ^ j := by
        rw [hdiv, Nat.mul_div_cancel _ (by omega : 0 < 3)]
      simp only [hmod0, beq_self_eq_true, ↓reduceIte, hq]
      have := ih j (by omega)
      omega

theorem v3Aux_mul_pow3_self : ∀ f q : Nat, v3Aux f (q * 3 ^ f) = f := by
  intro f
  induction f with
  | zero => intro _; rfl
  | succ f ihf =>
    intro q
    unfold v3Aux
    have hre : q * 3 ^ (f + 1) = (q * 3 ^ f) * 3 := by rw [Nat.pow_succ, Nat.mul_assoc]
    have hmod : (q * 3 ^ (f + 1)) % 3 = 0 := by rw [hre]; exact Nat.mul_mod_left _ 3
    have hq : (q * 3 ^ (f + 1)) / 3 = q * 3 ^ f := by
      rw [hre, Nat.mul_div_cancel _ (by omega : 0 < 3)]
    simp only [hmod, beq_self_eq_true, ↓reduceIte, hq]
    rw [ihf q]; omega

/-- Smallest exponent `e' ≤ e` such that `2^e' * p ≥ a`. -/
def shrinkExp : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | e + 1, p, a => if 2 ^ e * p ≥ a then shrinkExp e p a else e + 1

theorem shrinkExp_le (e p a : Nat) : shrinkExp e p a ≤ e := by
  induction e with
  | zero => exact Nat.le_refl 0
  | succ e ih =>
    unfold shrinkExp
    split
    · exact Nat.le_trans ih (Nat.le_succ e)
    · exact Nat.le_refl (e + 1)

theorem shrinkExp_min (e p a : Nat) :
    ∀ k < shrinkExp e p a, 2 ^ k * p < a := by
  induction e with
  | zero =>
    intro k hk; simp [shrinkExp] at hk
  | succ e ih =>
    intro k hk
    unfold shrinkExp at hk
    split at hk
    · exact ih k hk
    · rename_i hlt
      have hkle : k ≤ e := by omega
      have hpow : 2 ^ k ≤ 2 ^ e := Nat.pow_le_pow_right (by omega) hkle
      have hmul : 2 ^ k * p ≤ 2 ^ e * p := Nat.mul_le_mul_right p hpow
      omega

/-- Number of powers `2^k * g ≤ b` (for `k < fuel`). -/
def countDoublings : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, g, b => if g ≤ b then 1 + countDoublings fuel (2 * g) b else 0

theorem countDoublings_spec : ∀ fuel g b k : Nat,
    b < g * 2 ^ fuel → g * 2 ^ k ≤ b → k < countDoublings fuel g b := by
  intro fuel
  induction fuel with
  | zero =>
    intro g b k hgt hle
    simp only [Nat.pow_zero, Nat.mul_one] at hgt
    have h1 : 1 ≤ 2 ^ k := Nat.pow_pos (by omega)
    have h2 : g * 1 ≤ g * 2 ^ k := Nat.mul_le_mul_left g h1
    omega
  | succ fuel ih =>
    intro g b k hgt hle
    unfold countDoublings
    by_cases hgb : g ≤ b
    · simp only [hgb, ↓reduceIte]
      cases k with
      | zero => omega
      | succ k =>
        have hgt' : b < (2 * g) * 2 ^ fuel := by
          have : (2 * g) * 2 ^ fuel = g * 2 ^ (fuel + 1) := by
            rw [Nat.pow_succ, Nat.mul_comm (2 ^ fuel) 2, ← Nat.mul_assoc, Nat.mul_comm g 2]
          omega
        have hle' : (2 * g) * 2 ^ k ≤ b := by
          have : (2 * g) * 2 ^ k = g * 2 ^ (k + 1) := by
            rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, ← Nat.mul_assoc, Nat.mul_comm g 2]
          omega
        have := ih (2 * g) b k hgt' hle'
        omega
    · have h1 : 1 ≤ 2 ^ k := Nat.pow_pos (by omega)
      have h2 : g * 1 ≤ g * 2 ^ k := Nat.mul_le_mul_left g h1
      omega

theorem sum_pow2_range (m : Nat) : ((List.range m).map (2 ^ ·)).sum = 2 ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    rw [ih, Nat.pow_succ]
    have hpos : 1 ≤ 2 ^ m := Nat.pow_pos (by omega)
    omega

/-- Build row descriptors `(p, s, w, B)` for `3^j ≤ b` (`j = j0, ..., j0 + fuel - 1`). -/
def buildRowsAux : Nat → Nat → Nat → Nat → Nat → List (Nat × Nat × Nat × Nat)
  | 0, _, _, _, _ => []
  | fuel + 1, p, e, a, b =>
    if p > b then []
    else
      let e' := shrinkExp e p a
      let s' := 2 ^ e'
      let w := s' * p
      let m := countDoublings 66 w b
      let B := 2 ^ m - 1
      (p, s', w, B) :: buildRowsAux fuel (3 * p) e' a b

def buildRows (a b : Nat) : List (Nat × Nat × Nat × Nat) :=
  buildRowsAux 42 1 65 a b

/-- Sum of `B * w` across all rows (upper bound on any subset sum in `[a, b]`). -/
def rowsMass : List (Nat × Nat × Nat × Nat) → Nat
  | [] => 0
  | (_, _, w, B) :: rest => B * w + rowsMass rest

/-- Necessary 3-adic carry-interval check for `n` to be a distinct `3`-smooth sum in `[a, b]`. -/
def ucLoop (n : Nat) : List (Nat × Nat × Nat × Nat) → Nat → Nat → Bool
  | [], u, v => decide (u ≤ n) && decide (n ≤ v)
  | (p, s, w, B) :: rest, u, v =>
    let inv := if s % 3 == 1 then 1 else 2
    let d := (((n - u) / p) * inv) % 3
    let u' := u + d * w
    let v0 := v + B * w
    if u' > n || u' > v0 then false
    else
      let rem := ((v0 - u') / w) % 3
      let v' := v0 - rem * w
      if u' > v' then false
      else ucLoop n rest u' v'

/-! ### Soundness of `ucLoop` -/

theorem rowSub_sum_eq_mul {S : List Nat} {j e a b : Nat}
    (hnd : S.Nodup) (hsm : ∀ w ∈ S, Is3Smooth w)
    (hlo : ∀ w ∈ S, a ≤ w) (hhi : ∀ w ∈ S, w ≤ b)
    (hj42 : j < 42)
    (hb_lt : b < (2 ^ shrinkExp e (3 ^ j) a * 3 ^ j) * 2 ^ 66) :
    let e' := shrinkExp e (3 ^ j) a
    let w0 := 2 ^ e' * 3 ^ j
    let m := countDoublings 66 w0 b
    ∃ c : Nat, c ≤ 2 ^ m - 1 ∧
      (S.filter (fun w => v3Aux 42 w == j)).sum = c * w0 := by
  intro e' w0 m
  let R := S.filter (fun w => v3Aux 42 w == j)
  have hR_nd : R.Nodup := by
    have haux : ∀ L : List Nat, L.Nodup → (L.filter (fun w => v3Aux 42 w == j)).Nodup := by
      intro L; induction L with
      | nil => intro _; simp
      | cons x xs ih =>
        intro h; rw [List.nodup_cons] at h; rw [List.filter_cons]
        split
        · rw [List.nodup_cons]; exact ⟨fun hm => h.1 (List.mem_filter.mp hm).1, ih h.2⟩
        · exact ih h.2
    exact haux S hnd
  have hw0_pos : 0 < w0 := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  have hR_form : ∀ u ∈ R, ∃ k < m, u = 2 ^ k * w0 := by
    intro u hu
    obtain ⟨huS, hv3⟩ := List.mem_filter.mp hu
    simp only [beq_iff_eq] at hv3
    obtain ⟨i, j', rfl⟩ := hsm u huS
    have hj'_le : j' ≤ 42 := by
      apply Classical.byContradiction
      intro hgt
      have hsplit : 2 ^ i * 3 ^ j' = (2 ^ i * 3 ^ (j' - 42)) * 3 ^ 42 := by
        rw [Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
      have h42 : v3Aux 42 (2 ^ i * 3 ^ j') = 42 := by
        rw [hsplit]; exact v3Aux_mul_pow3_self 42 _
      omega
    rw [v3Aux_pow2_mul_pow3 i 42 j' hj'_le] at hv3
    subst hv3
    have hi_ge : e' ≤ i := by
      apply Classical.byContradiction
      intro hlt
      have := shrinkExp_min e (3 ^ j') a i (by omega)
      have := hlo (2 ^ i * 3 ^ j') huS
      omega
    have hu_eq : 2 ^ i * 3 ^ j' = 2 ^ (i - e') * w0 := by
      dsimp only [w0]
      rw [← Nat.mul_assoc, ← Nat.pow_add]
      congr 2; omega
    have hle_b : w0 * 2 ^ (i - e') ≤ b := by
      rw [Nat.mul_comm, ← hu_eq]; exact hhi _ huS
    have hk_lt : i - e' < m := countDoublings_spec 66 w0 b (i - e') hb_lt hle_b
    exact ⟨i - e', hk_lt, hu_eq⟩
  let Q := R.map (· / w0)
  have hR_sum : R.sum = Q.sum * w0 := by
    have haux : ∀ L : List Nat, (∀ u ∈ L, w0 ∣ u) → L.sum = (L.map (· / w0)).sum * w0 := by
      intro L; induction L with
      | nil => intro _; simp
      | cons x xs ih =>
        intro hd
        have hx := hd x (List.mem_cons_self ..)
        have hxs := ih (fun u hu => hd u (List.mem_cons_of_mem x hu))
        rw [List.sum_cons, List.map_cons, List.sum_cons, Nat.add_mul, ← hxs]
        obtain ⟨k, rfl⟩ := hx
        rw [Nat.mul_comm w0 k, Nat.mul_div_cancel _ hw0_pos]
    exact haux R (fun u hu => by obtain ⟨k, _, rfl⟩ := hR_form u hu; exact ⟨2 ^ k, Nat.mul_comm _ _⟩)
  have hQ_nd : Q.Nodup := by
    have haux : ∀ L : List Nat, L.Nodup → (∀ u ∈ L, w0 ∣ u) → (L.map (· / w0)).Nodup := by
      intro L; induction L with
      | nil => intro _ _; simp
      | cons x xs ih =>
        intro hL hd
        rw [List.nodup_cons] at hL
        rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih hL.2 (fun u hu => hd u (List.mem_cons_of_mem x hu))⟩
        intro hmem
        obtain ⟨y, hy, hyeq⟩ := List.mem_map.mp hmem
        obtain ⟨kx, hkx⟩ := hd x (List.mem_cons_self ..)
        obtain ⟨ky, hky⟩ := hd y (List.mem_cons_of_mem x hy)
        rw [hkx, hky, Nat.mul_comm w0 kx, Nat.mul_comm w0 ky,
            Nat.mul_div_cancel _ hw0_pos, Nat.mul_div_cancel _ hw0_pos] at hyeq
        have hxy : y = x := by rw [hkx, hky, hyeq]
        exact hL.1 (hxy ▸ hy)
    exact haux R hR_nd (fun u hu => by obtain ⟨k, _, rfl⟩ := hR_form u hu; exact ⟨2 ^ k, Nat.mul_comm _ _⟩)
  have hQ_sub : ∀ q ∈ Q, q ∈ (List.range m).map (2 ^ ·) := by
    intro q hq
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hq
    obtain ⟨k, hkm, rfl⟩ := hR_form u hu
    rw [Nat.mul_div_cancel _ hw0_pos]
    exact List.mem_map.mpr ⟨k, List.mem_range.mpr hkm, rfl⟩
  have hQ_le : Q.sum ≤ 2 ^ m - 1 := by
    have := sum_le_of_nodup_subset hQ_nd hQ_sub
    rwa [sum_pow2_range m] at this
  exact ⟨Q.sum, hQ_le, hR_sum⟩

theorem pow2_mul_inv3_mod3 (e : Nat) :
    (2 ^ e * (if 2 ^ e % 3 == 1 then 1 else 2)) % 3 = 1 := by
  have hne := pow2_mod3_ne_zero e
  have hlt := Nat.mod_lt (2 ^ e) (by omega : 0 < 3)
  by_cases h1 : 2 ^ e % 3 = 1
  · simp [h1]
  · have h2 : 2 ^ e % 3 = 2 := by omega
    have hbeq : (2 ^ e % 3 == 1) = false := beq_false_of_ne h1
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    rw [Nat.mul_mod, h2]

theorem coprime_pow2_pow3 (e j : Nat) : Nat.Coprime (2 ^ e) (3 ^ j) :=
  Nat.Coprime.pow_left e (Nat.Coprime.pow_right j (by decide))

/-- Core step lemma for `ucLoop` carry-interval propagation. -/
theorem ucLoop_step_inv {n p e w B u U v c : Nat}
    (hp_pos : 0 < p) (hcop : Nat.Coprime (2 ^ e) p) (hw_eq : w = 2 ^ e * p)
    (hu_le_U : u ≤ U) (hU_le_v : U ≤ v) (hU'_le_n : U + c * w ≤ n)
    (hc_le : c ≤ B)
    (hs_u : 2 ^ e ∣ u) (hs_U : 2 ^ e ∣ U) (hs_v : 2 ^ e ∣ v)
    (hp_nu : p ∣ n - u) (hp_vu : p ∣ v - u) (hp_nU : p ∣ n - U)
    (hp3_nU' : 3 * p ∣ n - (U + c * w)) :
    let s := 2 ^ e
    let inv := if s % 3 == 1 then 1 else 2
    let d := (((n - u) / p) * inv) % 3
    let u' := u + d * w
    let v0 := v + B * w
    let rem := ((v0 - u') / w) % 3
    let v' := v0 - rem * w
    u' ≤ U + c * w ∧ U + c * w ≤ v' ∧ u' ≤ n ∧ u' ≤ v0 ∧
    2 ^ e ∣ u' ∧ 2 ^ e ∣ (U + c * w) ∧ 2 ^ e ∣ v' ∧
    3 * p ∣ n - u' ∧ 3 * p ∣ v' - u' := by
  intro s inv d u' v0 rem v'
  have hs_pos : 0 < s := Nat.pow_pos (by omega)
  have hw_pos : 0 < w := by rw [hw_eq]; exact Nat.mul_pos hs_pos hp_pos
  have hu_le_n : u ≤ n := by omega
  have hp_Uu : p ∣ U - u := by
    have h1 : (n - u) - (n - U) = U - u := by omega
    rw [← h1]; exact Nat.dvd_sub hp_nu hp_nU
  have hs_Uu : s ∣ U - u := Nat.dvd_sub hs_U hs_u
  have hw_Uu : w ∣ U - u := by rw [hw_eq]; exact hcop.mul_dvd_of_dvd_of_dvd hs_Uu hp_Uu
  obtain ⟨q, hq⟩ := hw_Uu
  have hU_eq : U = u + q * w := by rw [Nat.mul_comm] at hq; omega
  have hp_vU : p ∣ v - U := by
    have h1 : (v - u) - (U - u) = v - U := by omega
    rw [← h1]; exact Nat.dvd_sub hp_vu hp_Uu
  have hs_vU : s ∣ v - U := Nat.dvd_sub hs_v hs_U
  have hw_vU : w ∣ v - U := by rw [hw_eq]; exact hcop.mul_dvd_of_dvd_of_dvd hs_vU hp_vU
  obtain ⟨r, hr⟩ := hw_vU
  have hv_eq : v = U + r * w := by rw [Nat.mul_comm] at hr; omega
  obtain ⟨K, hK⟩ := hp_nu
  have hdiv_nu : (n - u) / p = K := by
    rw [hK, Nat.mul_comm p K, Nat.mul_div_cancel _ hp_pos]
  obtain ⟨M, hM⟩ := hp3_nU'
  have hK_eq : K = (q + c) * s + 3 * M := by
    have h1 : n - u = (q + c) * w + (n - (U + c * w)) := by
      rw [hU_eq, Nat.add_mul]; omega
    rw [hK, hM, hw_eq] at h1
    have h2 : p * K = p * ((q + c) * s + 3 * M) := by
      have ha : (q + c) * (s * p) = (q + c) * s * p := (Nat.mul_assoc ..).symm
      have hb : 3 * p * M = 3 * M * p := by rw [Nat.mul_assoc, Nat.mul_comm p M, ← Nat.mul_assoc]
      calc p * K = (q + c) * (s * p) + 3 * p * M := h1
        _ = (q + c) * s * p + 3 * M * p := by rw [ha, hb]
        _ = ((q + c) * s + 3 * M) * p := (Nat.add_mul ..).symm
        _ = p * ((q + c) * s + 3 * M) := Nat.mul_comm _ _
    exact Nat.eq_of_mul_eq_mul_left hp_pos h2
  have hqc_mod3 : (q + c) % 3 = d := by
    have hd_eq : d = (K * inv) % 3 := by dsimp only [d]; rw [hdiv_nu]
    rw [hd_eq, hK_eq, Nat.add_mul, Nat.mul_assoc 3 M inv]
    rw [Nat.add_mod ((q + c) * s * inv), Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod]
    rw [Nat.mul_assoc (q + c) s inv, Nat.mul_mod (q + c), pow2_mul_inv3_mod3 e, Nat.mul_one, Nat.mod_mod]
  have hd_le_qc : d ≤ q + c := by
    rw [← hqc_mod3]; exact Nat.mod_le (q + c) 3
  have hu'_le_U' : u' ≤ U + c * w := by
    dsimp only [u']
    rw [hU_eq, Nat.add_assoc, ← Nat.add_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right w hd_le_qc) u
  have hu'_le_n : u' ≤ n := Nat.le_trans hu'_le_U' hU'_le_n
  have hU'_le_v0 : U + c * w ≤ v0 := by
    dsimp only [v0]
    have := Nat.mul_le_mul_right w hc_le
    omega
  have hu'_le_v0 : u' ≤ v0 := Nat.le_trans hu'_le_U' hU'_le_v0
  have hv0_sub_u' : v0 - u' = (r + (B - c) + (q + c - d)) * w := by
    dsimp only [v0, u']
    rw [hv_eq, hU_eq]
    have h1 : B * w = c * w + (B - c) * w := by rw [← Nat.add_mul]; congr 1; omega
    have h2 : q * w + c * w = d * w + (q + c - d) * w := by
      rw [← Nat.add_mul, ← Nat.add_mul]; congr 1; omega
    rw [Nat.add_mul, Nat.add_mul]; omega
  have hdiv_vu : (v0 - u') / w = r + (B - c) + (q + c - d) := by
    rw [hv0_sub_u', Nat.mul_div_cancel _ hw_pos]
  have h3_dvd_qcd : 3 ∣ (q + c - d) := by
    have : (q + c) % 3 = d % 3 := by
      rw [hqc_mod3, Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega : 0 < 3))]
    exact dvd_sub_of_mod_eq hd_le_qc this
  have hrem_eq : rem = (r + (B - c)) % 3 := by
    dsimp only [rem]
    rw [hdiv_vu, Nat.add_mod, Nat.mod_eq_zero_of_dvd h3_dvd_qcd, Nat.add_zero, Nat.mod_mod]
  have hrem_le : rem ≤ r + (B - c) := by
    rw [hrem_eq]; exact Nat.mod_le _ 3
  have hU'_le_v' : U + c * w ≤ v' := by
    dsimp only [v', v0]
    rw [hv_eq]
    have h1 : B * w = c * w + (B - c) * w := by rw [← Nat.add_mul]; congr 1; omega
    have h2 : rem * w ≤ (r + (B - c)) * w := Nat.mul_le_mul_right w hrem_le
    rw [Nat.add_mul] at h2
    omega
  have hs_w : s ∣ w := ⟨p, hw_eq⟩
  have hs_u' : s ∣ u' := Nat.dvd_add hs_u (Nat.dvd_trans hs_w (Nat.dvd_mul_left w d))
  have hs_U' : s ∣ U + c * w := Nat.dvd_add hs_U (Nat.dvd_trans hs_w (Nat.dvd_mul_left w c))
  have hs_v0 : s ∣ v0 := Nat.dvd_add hs_v (Nat.dvd_trans hs_w (Nat.dvd_mul_left w B))
  have hs_v' : s ∣ v' := Nat.dvd_sub hs_v0 (Nat.dvd_trans hs_w (Nat.dvd_mul_left w rem))
  have hp3_nu' : 3 * p ∣ n - u' := by
    have h1 : n - u' = (n - (U + c * w)) + (q + c - d) * w := by
      dsimp only [u']; rw [hU_eq]
      have h2 : q * w + c * w = d * w + (q + c - d) * w := by
        rw [← Nat.add_mul, ← Nat.add_mul]; congr 1; omega
      omega
    rw [h1]
    apply Nat.dvd_add ⟨M, hM⟩
    obtain ⟨t, ht⟩ := h3_dvd_qcd
    refine ⟨t * s, ?_⟩
    rw [ht, hw_eq]
    calc 3 * t * (s * p) = 3 * (t * (s * p)) := Nat.mul_assoc ..
      _ = 3 * (p * (t * s)) := by rw [Nat.mul_comm s p, Nat.mul_left_comm t p s]
      _ = 3 * p * (t * s) := (Nat.mul_assoc ..).symm
  have hp3_v'u' : 3 * p ∣ v' - u' := by
    have h1 : v' - u' = (v0 - u') - rem * w := by
      have : rem * w ≤ v0 - u' := by
        rw [hv0_sub_u']; exact Nat.mul_le_mul_right w (by omega)
      omega
    rw [h1, hv0_sub_u', ← Nat.sub_mul]
    have h3_dvd_tot : 3 ∣ (r + (B - c) + (q + c - d) - rem) := by
      have hrem_mod : rem % 3 = (r + (B - c) + (q + c - d)) % 3 := by
        rw [hrem_eq, Nat.add_mod (r + (B - c)), Nat.mod_eq_zero_of_dvd h3_dvd_qcd,
            Nat.add_zero, Nat.mod_mod]
      exact dvd_sub_of_mod_eq (by omega) hrem_mod.symm
    obtain ⟨t, ht⟩ := h3_dvd_tot
    refine ⟨t * s, ?_⟩
    rw [ht, hw_eq]
    calc 3 * t * (s * p) = 3 * (t * (s * p)) := Nat.mul_assoc ..
      _ = 3 * (p * (t * s)) := by rw [Nat.mul_comm s p, Nat.mul_left_comm t p s]
      _ = 3 * p * (t * s) := (Nat.mul_assoc ..).symm
  exact ⟨hu'_le_U', hU'_le_v', hu'_le_n, hu'_le_v0, hs_u', hs_U', hs_v', hp3_nu', hp3_v'u'⟩

/-- Filter `S` to elements with `v3Aux 42 w < j` (partial sum `U_j`). -/
def prefSum (S : List Nat) (j : Nat) : Nat :=
  (S.filter (fun w => decide (v3Aux 42 w < j))).sum

/-- Filter `S` to elements with `j ≤ v3Aux 42 w` (remaining sum `R_j`). -/
def suffSum (S : List Nat) (j : Nat) : Nat :=
  (S.filter (fun w => decide (j ≤ v3Aux 42 w))).sum

theorem prefSum_add_suffSum (S : List Nat) (j : Nat) :
    prefSum S j + suffSum S j = S.sum := by
  unfold prefSum suffSum
  induction S with
  | nil => simp
  | cons a as ih =>
    rw [List.filter_cons, List.filter_cons, List.sum_cons]
    by_cases h : v3Aux 42 a < j
    · have hnot : ¬ (j ≤ v3Aux 42 a) := by omega
      simp only [h, hnot, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, List.sum_cons]
      omega
    · have hge : j ≤ v3Aux 42 a := by omega
      simp only [h, hge, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, List.sum_cons]
      omega

theorem prefSum_succ (S : List Nat) (j : Nat) :
    prefSum S (j + 1) = prefSum S j + (S.filter (fun w => v3Aux 42 w == j)).sum := by
  unfold prefSum
  induction S with
  | nil => simp
  | cons a as ih =>
    rw [List.filter_cons, List.filter_cons, List.filter_cons]
    by_cases hlt : v3Aux 42 a < j
    · have hlt1 : v3Aux 42 a < j + 1 := by omega
      have hne : (v3Aux 42 a == j) = false := beq_false_of_ne (by omega)
      simp only [hlt, hlt1, hne, decide_true, Bool.false_eq_true, ↓reduceIte, List.sum_cons]
      omega
    · by_cases heq : v3Aux 42 a = j
      · have hlt1 : v3Aux 42 a < j + 1 := by omega
        have hbeq : (v3Aux 42 a == j) = true := by simp [heq]
        simp only [hlt, hlt1, hbeq, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, List.sum_cons]
        omega
      · have hnot1 : ¬ (v3Aux 42 a < j + 1) := by omega
        have hne : (v3Aux 42 a == j) = false := beq_false_of_ne heq
        simp only [hlt, hnot1, hne, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact ih

theorem pow3_dvd_suffSum {S : List Nat} (hsm : ∀ w ∈ S, Is3Smooth w) {j : Nat} (hj : j ≤ 42) :
    3 ^ j ∣ suffSum S j := by
  unfold suffSum
  induction S with
  | nil => simp
  | cons a as ih =>
    rw [List.filter_cons]
    split
    · rename_i hge
      simp only [decide_eq_true_eq] at hge
      rw [List.sum_cons]
      apply Nat.dvd_add _ (ih (fun w hw => hsm w (List.mem_cons_of_mem a hw)))
      obtain ⟨i, j', rfl⟩ := hsm a (List.mem_cons_self ..)
      have hj'_ge : j ≤ j' := by
        by_cases h42 : j' ≤ 42
        · rw [v3Aux_pow2_mul_pow3 i 42 j' h42] at hge; exact hge
        · omega
      refine ⟨2 ^ i * 3 ^ (j' - j), ?_⟩
      rw [Nat.mul_left_comm, ← Nat.pow_add]; congr 2; omega
    · exact ih (fun w hw => hsm w (List.mem_cons_of_mem a hw))

theorem suffSum_eq_zero_of_pow3_gt {S : List Nat} {b j : Nat}
    (hsm : ∀ w ∈ S, Is3Smooth w) (hhi : ∀ w ∈ S, w ≤ b)
    (hj : j ≤ 42) (hgt : b < 3 ^ j) :
    suffSum S j = 0 := by
  unfold suffSum
  induction S with
  | nil => simp
  | cons a as ih =>
    rw [List.filter_cons]
    have hnot : ¬ (j ≤ v3Aux 42 a) := by
      intro hge
      obtain ⟨i, j', rfl⟩ := hsm a (List.mem_cons_self ..)
      have hj'_ge : j ≤ j' := by
        by_cases h42 : j' ≤ 42
        · rw [v3Aux_pow2_mul_pow3 i 42 j' h42] at hge; exact hge
        · omega
      have h1 : 3 ^ j ≤ 3 ^ j' := Nat.pow_le_pow_right (by omega) hj'_ge
      have h2 : 1 ≤ 2 ^ i := Nat.pow_pos (by omega)
      have h3 : 1 * 3 ^ j ≤ 2 ^ i * 3 ^ j' := Nat.mul_le_mul h2 h1
      have h4 := hhi (2 ^ i * 3 ^ j') (List.mem_cons_self ..)
      omega
    simp only [hnot, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact ih (fun w hw => hsm w (List.mem_cons_of_mem a hw))
      (fun w hw => hhi w (List.mem_cons_of_mem a hw))

/-- Inductive soundness of `buildRowsAux` for both `ucLoop` and `rowsMass`. -/
theorem buildRowsAux_sound {S : List Nat} {a b : Nat}
    (hnd : S.Nodup) (hsm : ∀ w ∈ S, Is3Smooth w)
    (hlo : ∀ w ∈ S, a ≤ w) (hhi : ∀ w ∈ S, w ≤ b)
    (hb_max : b ≤ highMaxExt) :
    ∀ fuel j e u v : Nat,
      j + fuel = 42 →
      u ≤ prefSum S j → prefSum S j ≤ v →
      2 ^ e ∣ u → 2 ^ e ∣ prefSum S j → 2 ^ e ∣ v →
      3 ^ j ∣ S.sum - u → 3 ^ j ∣ v - u →
      ucLoop S.sum (buildRowsAux fuel (3 ^ j) e a b) u v = true ∧
      suffSum S j ≤ rowsMass (buildRowsAux fuel (3 ^ j) e a b) := by
  intro fuel
  induction fuel with
  | zero =>
    intro j e u v hjf huU hUv _ _ _ _ _
    have hj42 : j = 42 := by omega
    subst hj42
    have hgt : b < 3 ^ 42 := by
      have h42 : 3 ^ 42 = 109418989131512359209 := by decide
      dsimp only [highMaxExt] at hb_max; omega
    have hsuff0 : suffSum S 42 = 0 := suffSum_eq_zero_of_pow3_gt hsm hhi (Nat.le_refl 42) hgt
    have hpref : prefSum S 42 = S.sum := by
      have := prefSum_add_suffSum S 42; omega
    rw [hpref] at huU hUv
    simp [buildRowsAux, ucLoop, rowsMass, hsuff0, huU, hUv]
  | succ fuel ih =>
    intro j e u v hjf huU hUv hsu hsU hsv hpu hpvu
    unfold buildRowsAux
    by_cases hgt : 3 ^ j > b
    · simp only [hgt, ↓reduceIte]
      have hsuff0 : suffSum S j = 0 := suffSum_eq_zero_of_pow3_gt hsm hhi (by omega) hgt
      have hpref : prefSum S j = S.sum := by
        have := prefSum_add_suffSum S j; omega
      rw [hpref] at huU hUv
      simp [ucLoop, rowsMass, hsuff0, huU, hUv]
    · simp only [hgt, ↓reduceIte]
      let e' := shrinkExp e (3 ^ j) a
      let s' := 2 ^ e'
      let w0 := s' * 3 ^ j
      let m := countDoublings 66 w0 b
      let B := 2 ^ m - 1
      have he'_le : e' ≤ e := shrinkExp_le e (3 ^ j) a
      have hs'_dvd : s' ∣ 2 ^ e := ⟨2 ^ (e - e'), by
        show 2 ^ e = 2 ^ e' * 2 ^ (e - e'); rw [← Nat.pow_add]; congr 1; omega⟩
      have hb_lt : b < w0 * 2 ^ 66 := by
        have hw0_pos : 1 ≤ w0 := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
        have h66 : 2 ^ 66 = 73786976294838206464 := by decide
        have hmul : 1 * 2 ^ 66 ≤ w0 * 2 ^ 66 := Nat.mul_le_mul_right _ hw0_pos
        dsimp only [highMaxExt] at hb_max; omega
      obtain ⟨c, hc_le, hrow_sum⟩ :=
        rowSub_sum_eq_mul (e := e) hnd hsm hlo hhi (by omega) hb_lt
      have hpref_next : prefSum S (j + 1) = prefSum S j + c * w0 := by
        rw [prefSum_succ, hrow_sum]
      have hU'_le_n : prefSum S j + c * w0 ≤ S.sum := by
        rw [← hpref_next]; have := prefSum_add_suffSum S (j + 1); omega
      have hp_nU : 3 ^ j ∣ S.sum - prefSum S j := by
        have h1 : S.sum - prefSum S j = suffSum S j := by
          have := prefSum_add_suffSum S j; omega
        rw [h1]; exact pow3_dvd_suffSum hsm (by omega)
      have hp3_nU' : 3 * 3 ^ j ∣ S.sum - (prefSum S j + c * w0) := by
        rw [← hpref_next]
        have h1 : S.sum - prefSum S (j + 1) = suffSum S (j + 1) := by
          have := prefSum_add_suffSum S (j + 1); omega
        rw [h1, show 3 * 3 ^ j = 3 ^ (j + 1) by rw [Nat.pow_succ, Nat.mul_comm]]
        exact pow3_dvd_suffSum hsm (by omega)
      have hstep := ucLoop_step_inv (n := S.sum) (p := 3 ^ j) (e := e') (w := w0) (B := B)
        (u := u) (U := prefSum S j) (v := v) (c := c)
        (Nat.pow_pos (by omega)) (coprime_pow2_pow3 e' j) rfl
        huU hUv hU'_le_n hc_le
        (Nat.dvd_trans hs'_dvd hsu) (Nat.dvd_trans hs'_dvd hsU) (Nat.dvd_trans hs'_dvd hsv)
        hpu hpvu hp_nU hp3_nU'
      obtain ⟨hu'_le_U', hU'_le_v', hu'_le_n, hu'_le_v0, hs_u', hs_U', hs_v', hp3_nu', hp3_v'u'⟩ := hstep
      have hpow3_next : 3 * 3 ^ j = 3 ^ (j + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow3_next] at hp3_nu' hp3_v'u'
      rw [← hpref_next] at hu'_le_U' hU'_le_v' hs_U'
      let inv := if s' % 3 == 1 then 1 else 2
      let d := (((S.sum - u) / 3 ^ j) * inv) % 3
      let u' := u + d * w0
      let v0 := v + B * w0
      let rem := ((v0 - u') / w0) % 3
      let v' := v0 - rem * w0
      have hrec := ih (j + 1) e' u' v' (by omega)
        hu'_le_U' hU'_le_v' hs_u' hs_U' hs_v' hp3_nu' hp3_v'u'
      rw [← hpow3_next] at hrec
      constructor
      · show ucLoop S.sum ((3 ^ j, s', w0, B) :: buildRowsAux fuel (3 * 3 ^ j) e' a b) u v = true
        unfold ucLoop
        have hnot1 : ¬ (u' > S.sum) := Nat.not_lt.mpr hu'_le_n
        have hnot2 : ¬ (u' > v0) := Nat.not_lt.mpr hu'_le_v0
        have hnot3 : ¬ (u' > v') := Nat.not_lt.mpr (Nat.le_trans hu'_le_U' hU'_le_v')
        change (if (decide (u' > S.sum) || decide (u' > v0)) = true then false
          else if u' > v' then false
          else ucLoop S.sum (buildRowsAux fuel (3 * 3 ^ j) e' a b) u' v') = true
        simp only [hnot1, hnot2, hnot3, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        exact hrec.1
      · show suffSum S j ≤ rowsMass ((3 ^ j, s', w0, B) :: buildRowsAux fuel (3 * 3 ^ j) e' a b)
        unfold rowsMass
        have hsuff_step : suffSum S j = c * w0 + suffSum S (j + 1) := by
          have h1 := prefSum_add_suffSum S j
          have h2 := prefSum_add_suffSum S (j + 1)
          omega
        have hcB : c * w0 ≤ B * w0 := Nat.mul_le_mul_right w0 hc_le
        rw [hsuff_step]; exact Nat.add_le_add hcB hrec.2

/-- Top-level soundness of `ucLoop` and `rowsMass` for `buildRows a b`. -/
theorem buildRows_sound {S : List Nat} {a b : Nat}
    (hnd : S.Nodup) (hsm : ∀ w ∈ S, Is3Smooth w)
    (hlo : ∀ w ∈ S, a ≤ w) (hhi : ∀ w ∈ S, w ≤ b)
    (hb_max : b ≤ highMaxExt) :
    ucLoop S.sum (buildRows a b) 0 0 = true ∧ S.sum ≤ rowsMass (buildRows a b) := by
  have hpref0 : prefSum S 0 = 0 := by
    unfold prefSum
    have hnil : S.filter (fun w => decide (v3Aux 42 w < 0)) = [] := by
      induction S with
      | nil => simp
      | cons x xs _ => simp
    rw [hnil]; simp
  have hsuff0 : suffSum S 0 = S.sum := by
    have := prefSum_add_suffSum S 0; omega
  have h := buildRowsAux_sound hnd hsm hlo hhi hb_max 42 0 65 0 0 rfl
    (by omega) (by omega) (Nat.dvd_zero _) (by rw [hpref0]; exact Nat.dvd_zero _)
    (Nat.dvd_zero _) (by simp) (by simp)
  simpa [buildRows, hsuff0] using h

/-! ### Binary-tree modular range checker (`checkRangeTree`) and window checker -/

def checkRangeTree (rows : List (Nat × Nat × Nat × Nat)) (rem0 P : Nat) : Nat → Nat → Nat → Bool
  | 0, _, len => len == 0
  | fuel + 1, kLo, len =>
    if len == 0 then true
    else if len == 1 then !ucLoop (rem0 + kLo * P) rows 0 0
    else
      let half := len / 2
      checkRangeTree rows rem0 P fuel kLo half &&
      checkRangeTree rows rem0 P fuel (kLo + half) (len - half)

theorem checkRangeTree_sound (rows : List (Nat × Nat × Nat × Nat)) (rem0 P : Nat) :
    ∀ fuel kLo len : Nat,
      checkRangeTree rows rem0 P fuel kLo len = true →
      ∀ k : Nat, kLo ≤ k → k < kLo + len → ucLoop (rem0 + k * P) rows 0 0 = false := by
  intro fuel
  induction fuel with
  | zero =>
    intro kLo len hchk k hk1 hk2
    unfold checkRangeTree at hchk
    simp only [beq_iff_eq] at hchk
    omega
  | succ fuel ih =>
    intro kLo len hchk k hk1 hk2
    unfold checkRangeTree at hchk
    by_cases h0 : len = 0
    · omega
    · have h0b : (len == 0) = false := beq_false_of_ne h0
      simp only [h0b, Bool.false_eq_true, ↓reduceIte] at hchk
      by_cases h1 : len = 1
      · have h1b : (len == 1) = true := by simp [h1]
        simp only [h1b, ↓reduceIte, Bool.not_eq_true'] at hchk
        have hkeq : k = kLo := by omega
        rwa [hkeq]
      · have h1b : (len == 1) = false := beq_false_of_ne h1
        simp only [h1b, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
        by_cases hside : k < kLo + len / 2
        · exact ih kLo (len / 2) hchk.1 k hk1 hside
        · exact ih (kLo + len / 2) (len - len / 2) hchk.2 k (by omega) (by omega)

def checkWindow (upperW lowerSum a : Nat) : Bool :=
  let b := min upperW ((8192 * a - 1) / 2187)
  let rows := buildRows a b
  let mass := rowsMass rows
  let lo := max a lowerSum
  let rem0 := n0Ext % PExt
  let kLo := if rem0 ≥ lo then 0 else (lo - rem0 + PExt - 1) / PExt
  if rem0 + kLo * PExt > mass then true
  else
    let kHi := (mass - rem0) / PExt
    let len := kHi + 1 - kLo
    checkRangeTree rows rem0 PExt 12 kLo len

theorem checkWindow_sound {upperW lowerSum a : Nat} {S : List Nat}
    (hupper_le : upperW ≤ highMaxExt)
    (hchk : checkWindow upperW lowerSum a = true)
    (hnd : S.Nodup) (hsm : ∀ w ∈ S, Is3Smooth w)
    (hlo : ∀ w ∈ S, a ≤ w) (hhi : ∀ w ∈ S, w ≤ min upperW ((8192 * a - 1) / 2187))
    (ha_le_sum : a ≤ S.sum) (hsum_ge : lowerSum ≤ S.sum)
    (hmod : S.sum % PExt = n0Ext % PExt) : False := by
  let b := min upperW ((8192 * a - 1) / 2187)
  have hb_max : b ≤ highMaxExt := Nat.le_trans (Nat.min_le_left ..) hupper_le
  obtain ⟨huc, hmass⟩ := buildRows_sound (b := b) hnd hsm hlo hhi hb_max
  let rem0 := n0Ext % PExt
  let k := S.sum / PExt
  have hS_eq : S.sum = rem0 + k * PExt := by
    have hdiv := Nat.div_add_mod S.sum PExt
    rw [Nat.mul_comm PExt] at hdiv
    dsimp only [rem0, k]
    rw [← hmod]
    omega
  let lo := max a lowerSum
  have hS_ge_lo : lo ≤ S.sum := Nat.max_le.mpr ⟨ha_le_sum, hsum_ge⟩
  let kLo := if rem0 ≥ lo then 0 else (lo - rem0 + PExt - 1) / PExt
  have hk_ge_kLo : kLo ≤ k := by
    change (if rem0 ≥ lo then 0 else (lo - rem0 + PExt - 1) / PExt) ≤ k
    split
    · exact Nat.zero_le k
    · rename_i hlt
      have hPpos : 0 < PExt := by decide
      have h1 : lo - rem0 ≤ k * PExt := by omega
      have h2 : lo - rem0 + PExt - 1 < (k + 1) * PExt := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have h3 : (lo - rem0 + PExt - 1) / PExt < k + 1 :=
        (Nat.div_lt_iff_lt_mul hPpos).mpr h2
      omega
  unfold checkWindow at hchk
  change (if rem0 + kLo * PExt > rowsMass (buildRows a b) then true
    else checkRangeTree (buildRows a b) rem0 PExt 12 kLo
      ((rowsMass (buildRows a b) - rem0) / PExt + 1 - kLo)) = true at hchk
  by_cases hgt : rem0 + kLo * PExt > rowsMass (buildRows a b)
  · have : rem0 + kLo * PExt ≤ rem0 + k * PExt :=
      Nat.add_le_add_left (Nat.mul_le_mul_right PExt hk_ge_kLo) rem0
    omega
  · simp only [hgt, ↓reduceIte] at hchk
    have hPpos : 0 < PExt := by decide
    have hk_le_kHi : k ≤ (rowsMass (buildRows a b) - rem0) / PExt := by
      apply (Nat.le_div_iff_mul_le hPpos).mpr
      omega
    have hfalse := checkRangeTree_sound (buildRows a b) rem0 PExt 12 kLo
      ((rowsMass (buildRows a b) - rem0) / PExt + 1 - kLo) hchk k hk_ge_kLo (by omega)
    rw [← hS_eq] at hfalse
    rw [huc] at hfalse
    exact Bool.noConfusion hfalse

/-! ### Certificate 3: Lower-regime ratio exclusion (`aExt / 3 < a ≤ bExt`, 141 windows in 2 chunks) -/

def extLowerSplit : Nat := 10000000000000000000

def lowerCandsExt1 : List Nat :=
  (smoothUpToExt bExt).filter (fun a => aExt / 3 < a && a ≤ extLowerSplit)
def lowerCandsExt2 : List Nat :=
  (smoothUpToExt bExt).filter (fun a => extLowerSplit < a)

theorem lowerWindows_check_1 : lowerCandsExt1.all (checkWindow bExt n0Ext) = true := by decide
theorem lowerWindows_check_2 : lowerCandsExt2.all (checkWindow bExt n0Ext) = true := by decide

/-- **Lower-Regime Seed Ratio Exclusion (Condition 4 of `extremal.tex`)**:
    No distinct `3`-smooth subset `S` of `[1, bExt]` with least term `> aExt / 3` and
    pairwise ratio `< 8192 / 2187` has `S.sum ≥ n0Ext` and `S.sum ≡ n0Ext (mod 3^40)`. -/
theorem ext_lower_ratio_sound {S : List Nat} (hnd : S.Nodup) (hs : ∀ w ∈ S, Is3Smooth w)
    (hlo : ∀ w ∈ S, aExt / 3 < w) (hhi : ∀ w ∈ S, w ≤ bExt)
    (hratio : ∀ u ∈ S, ∀ v ∈ S, 2187 * v < 8192 * u) :
    ¬ (n0Ext ≤ S.sum ∧ S.sum % PExt = n0Ext % PExt) := by
  rintro ⟨hge, hmod⟩
  have hne : S ≠ [] := by
    intro h; subst h; simp [n0Ext] at hge
  obtain ⟨a, haS, hamin⟩ := exists_min_mem hne
  have ha_in : a ∈ smoothUpToExt bExt :=
    mem_smoothUpToExt (by decide) (hs a haS) (hhi a haS)
  have hchk : checkWindow bExt n0Ext a = true := by
    by_cases h1 : a ≤ extLowerSplit
    · exact List.all_eq_true.mp lowerWindows_check_1 a
        (List.mem_filter.mpr ⟨ha_in, by simp [hlo a haS, h1]⟩)
    · exact List.all_eq_true.mp lowerWindows_check_2 a
        (List.mem_filter.mpr ⟨ha_in, by simp [show extLowerSplit < a by omega]⟩)
  have hhi' : ∀ w ∈ S, w ≤ min bExt ((8192 * a - 1) / 2187) := by
    intro w hw
    apply Nat.le_min.mpr
    refine ⟨hhi w hw, ?_⟩
    have h1 := hratio a haS w hw
    omega
  exact checkWindow_sound (by decide) hchk hnd hs hamin hhi' (le_sum_of_mem haS) hge hmod

/-! ### Certificate 4: Upper-regime ratio exclusion (`aExt < a ≤ highMaxExt`, 90 windows in 4 chunks) -/

def extSplit1 : Nat := 10806813741383936712
def extSplit2 : Nat := 15992037016835457024
def extSplit3 : Nat := 23346660468288651264

def upperCandsExt1 : List Nat :=
  (smoothUpToExt highMaxExt).filter (fun a => aExt < a && a ≤ extSplit1)
def upperCandsExt2 : List Nat :=
  (smoothUpToExt highMaxExt).filter (fun a => extSplit1 < a && a ≤ extSplit2)
def upperCandsExt3 : List Nat :=
  (smoothUpToExt highMaxExt).filter (fun a => extSplit2 < a && a ≤ extSplit3)
def upperCandsExt4 : List Nat :=
  (smoothUpToExt highMaxExt).filter (fun a => extSplit3 < a)

theorem upperWindows_check_1 : upperCandsExt1.all (checkWindow highMaxExt 0) = true := by decide
theorem upperWindows_check_2 : upperCandsExt2.all (checkWindow highMaxExt 0) = true := by decide
theorem upperWindows_check_3 : upperCandsExt3.all (checkWindow highMaxExt 0) = true := by decide
theorem upperWindows_check_4 : upperCandsExt4.all (checkWindow highMaxExt 0) = true := by decide

/-- **Upper-Regime Seed Ratio Exclusion (Condition 5 of `extremal.tex`)**:
    No distinct `3`-smooth subset `S` of `(aExt, highMaxExt]` with pairwise ratio `< 8192 / 2187`
    can satisfy `S.sum ≡ n0Ext (mod 3^40)`. -/
theorem ext_upper_ratio_sound {S : List Nat} (hnd : S.Nodup) (hs : ∀ w ∈ S, Is3Smooth w)
    (hlo : ∀ w ∈ S, aExt < w) (hhi : ∀ w ∈ S, w ≤ highMaxExt)
    (hratio : ∀ u ∈ S, ∀ v ∈ S, 2187 * v < 8192 * u) :
    S.sum % PExt ≠ n0Ext % PExt := by
  intro hmod
  have hne : S ≠ [] := by
    intro h; subst h; simp [PExt, n0Ext] at hmod
  obtain ⟨a, haS, hamin⟩ := exists_min_mem hne
  have ha_in : a ∈ smoothUpToExt highMaxExt :=
    mem_smoothUpToExt (Nat.le_refl _) (hs a haS) (hhi a haS)
  have hchk : checkWindow highMaxExt 0 a = true := by
    by_cases h1 : a ≤ extSplit1
    · exact List.all_eq_true.mp upperWindows_check_1 a
        (List.mem_filter.mpr ⟨ha_in, by simp [hlo a haS, h1]⟩)
    · by_cases h2 : a ≤ extSplit2
      · exact List.all_eq_true.mp upperWindows_check_2 a
          (List.mem_filter.mpr ⟨ha_in, by simp [show extSplit1 < a by omega, h2]⟩)
      · by_cases h3 : a ≤ extSplit3
        · exact List.all_eq_true.mp upperWindows_check_3 a
            (List.mem_filter.mpr ⟨ha_in, by simp [show extSplit2 < a by omega, h3]⟩)
        · exact List.all_eq_true.mp upperWindows_check_4 a
            (List.mem_filter.mpr ⟨ha_in, by simp [show extSplit3 < a by omega]⟩)
  have hhi' : ∀ w ∈ S, w ≤ min highMaxExt ((8192 * a - 1) / 2187) := by
    intro w hw
    apply Nat.le_min.mpr
    refine ⟨hhi w hw, ?_⟩
    have h1 := hratio a haS w hw
    omega
  exact checkWindow_sound (Nat.le_refl _) hchk hnd hs hamin hhi' (le_sum_of_mem haS)
    (Nat.zero_le _) hmod

end Erdos845
