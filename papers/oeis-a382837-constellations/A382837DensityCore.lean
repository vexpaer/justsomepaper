import Std
set_option maxRecDepth 10000
namespace A382837Density

def alt : List Int → Int
  | [] => 0
  | a :: as => a - alt as

theorem alt_nonneg : ∀ {l : List Int}, l.Pairwise (· ≥ ·) → (∀ a ∈ l, 0 ≤ a) → 0 ≤ alt l
  | [], _, _ => by simp [alt]
  | [a], _, hn => by simpa [alt] using hn a (by simp)
  | a :: b :: t, hp, hn => by
    have hab : b ≤ a := (List.pairwise_cons.mp hp).1 b (by simp)
    have hpt := (List.pairwise_cons.mp (List.pairwise_cons.mp hp).2).2
    have hnt : ∀ x ∈ t, 0 ≤ x := by
      intro x hx
      exact hn x (by simp [hx])
    have h := alt_nonneg hpt hnt
    simp only [alt]
    omega

theorem alt_le_bound {l : List Int} (hp : l.Pairwise (· ≥ ·))
    (hn : ∀ a ∈ l, 0 ≤ a) {cap : Int} (hc : 0 ≤ cap)
    (hb : ∀ a ∈ l, a ≤ cap) : alt l ≤ cap := by
  cases l with
  | nil => simpa [alt] using hc
  | cons a t =>
    have h := alt_nonneg (List.pairwise_cons.mp hp).2 (by
      intro x hx
      exact hn x (by simp [hx]))
    have ha := hb a (by simp)
    simp only [alt]
    omega

theorem alt_append (p t : List Int) :
    alt (p ++ t) = alt p + (if p.length % 2 = 0 then alt t else -alt t) := by
  induction p with
  | nil => simp [alt]
  | cons a p ih =>
    simp only [List.cons_append, List.length_cons, alt, ih]
    by_cases h : p.length % 2 = 0
    · have h' : (p.length + 1) % 2 ≠ 0 := by omega
      simp [h,h']
      omega
    · have h' : (p.length + 1) % 2 = 0 := by omega
      simp [h,h']
      omega

/-- The exact finite alternating-prefix lower bound used in the density certificate.
The tail is nonnegative and decreasing; every tail summand is at most cap. -/
theorem prefix_lower (p t : List Int) (hp : t.Pairwise (· ≥ ·))
    (hn : ∀ a ∈ t, 0 ≤ a) {cap : Int} (hc : 0 ≤ cap)
    (hb : ∀ a ∈ t, a ≤ cap) :
    alt p - (if p.length % 2 = 0 then 0 else cap) ≤ alt (p ++ t) := by
  rw [alt_append]
  by_cases he : p.length % 2 = 0
  · simp [he]
    have h := alt_nonneg hp hn
    omega
  · simp [he]
    have hh := alt_le_bound hp hn hc hb
    omega

/-- If these exact certificate inequalities hold for n and a gcd-class g, the
integer membership inequality is strict. No primality or numerical assumption. -/
theorem membership_from_certificate {n g D C phig phin gap : Int}
    (hn : 0 < n) (hg : 0 < g) (hD : 0 < D)
    (hcert : D * phig < g * C)
    (hphi : g * phin ≤ n * phig)
    (hgap : n * C ≤ D * gap) : phin < gap := by
  have h1 := Int.mul_le_mul_of_nonneg_left hphi (by omega : 0 ≤ D)
  have h2 := Int.mul_lt_mul_of_pos_left hcert hn
  have h3 := Int.mul_le_mul_of_nonneg_left hgap (by omega : 0 ≤ g)
  have h4 : (g*D)*phin < (g*D)*gap := by
    -- Reassociate the three comparisons in the same product order.
    calc
      (g*D)*phin = D*(g*phin) := by ac_rfl
      _ ≤ D*(n*phig) := h1
      _ = n*(D*phig) := by ac_rfl
      _ < n*(g*C) := h2
      _ = g*(n*C) := by ac_rfl
      _ ≤ g*(D*gap) := h3
      _ = (g*D)*gap := by ac_rfl
  by_cases h : phin < gap
  · exact h
  · 
    have hnlt : gap ≤ phin := by omega
    have hmul := Int.mul_le_mul_of_nonneg_left hnlt
      (Int.le_of_lt (Int.mul_pos hg hD))
    omega

#print axioms prefix_lower
#print axioms membership_from_certificate
end A382837Density

namespace A382837Density

/-- Counts true predicate values on [0,N). Apply to f(n+1) for positive integers. -/
def count (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => count f n + if f n then 1 else 0

theorem count_add_period (f : Nat → Bool) (m : Nat)
    (hp : ∀ n, f (n+m) = f n) (n : Nat) :
    count f (n+m) = count f n + count f m := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [Nat.succ_add]
    simp only [count, hp n, ih]
    omega

theorem count_mul_period (f : Nat → Bool) (m : Nat)
    (hp : ∀ n, f (n+m) = f n) (k : Nat) :
    count f (k*m) = k*count f m := by
  induction k with
  | zero => simp [count]
  | succ k ih =>
    rw [Nat.succ_mul, count_add_period f m hp, ih, Nat.succ_mul]

theorem count_mono (f : Nat → Bool) {n N : Nat} (h : n ≤ N) :
    count f n ≤ count f N := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.add_succ]
    simp only [count]
    omega

theorem count_le_of_imp (f target : Nat → Bool)
    (h : ∀ n, f n = true → target n = true) (N : Nat) :
    count f N ≤ count target N := by
  induction N with
  | zero => simp [count]
  | succ n ih =>
    simp only [count]
    cases hf : f n with
    | false => simp; omega
    | true => have ht := h n hf; simp [ht]; omega

/-- Exact finite-prefix lower bound underlying a periodic lower-density certificate. -/
theorem periodic_certificate_count (f target : Nat → Bool) (m N : Nat)
    (hp : ∀ n, f (n+m) = f n)
    (himp : ∀ n, f n = true → target n = true) :
    (N/m)*count f m ≤ count target N := by
  have hmul : (N/m)*m ≤ N := Nat.div_mul_le_self N m
  calc
    (N/m)*count f m = count f ((N/m)*m) :=
      (count_mul_period f m hp (N/m)).symm
    _ ≤ count f N := count_mono f hmul
    _ ≤ count target N := count_le_of_imp f target himp N

#print axioms periodic_certificate_count
end A382837Density

namespace A382837Density

def cofactorsUpTo (B n : Nat) : List Nat :=
  ((List.range (B-1)).map (·+2)).filter fun d => n % d == 0

theorem cofactorsUpTo_gcd (B n L : Nat)
    (hL : ∀ d, 2 ≤ d → d ≤ B → d ∣ L) :
    cofactorsUpTo B n = cofactorsUpTo B (Nat.gcd n L) := by
  unfold cofactorsUpTo
  apply List.filter_congr
  intro d hd
  rcases List.mem_map.mp hd with ⟨i,hi,rfl⟩
  have hi' := List.mem_range.mp hi
  have hdiv := hL (i+2) (by omega) (by omega)
  have h : i+2 ∣ n ↔ i+2 ∣ Nat.gcd n L :=
    ⟨fun h => Nat.dvd_gcd h hdiv, fun h => Nat.dvd_trans h (Nat.gcd_dvd_left n L)⟩
  by_cases hn : i+2 ∣ n
  · have hg := h.mp hn
    rw [Nat.mod_eq_zero_of_dvd hn,Nat.mod_eq_zero_of_dvd hg]
  · have hg : ¬ i+2 ∣ Nat.gcd n L := fun hg => hn (h.mpr hg)
    have h1 : n % (i+2) ≠ 0 := fun hz => hn (Nat.dvd_of_mod_eq_zero hz)
    have h2 : Nat.gcd n L % (i+2) ≠ 0 := fun hz => hg (Nat.dvd_of_mod_eq_zero hz)
    have b1 : (n % (i+2) == 0) = false := by
      cases hb : (_ == (0 : Nat)) with
      | false => rfl
      | true =>
        exfalso
        exact h1 (beq_iff_eq.mp hb)
    have b2 : (Nat.gcd n L % (i+2) == 0) = false := by
      cases hb : (_ == (0 : Nat)) with
      | false => rfl
      | true =>
        exfalso
        exact h2 (beq_iff_eq.mp hb)
    rw [b1,b2]

theorem gcd_class_period (L : Nat) (good : Nat → Bool) (n : Nat) :
    good (Nat.gcd (n+L) L) = good (Nat.gcd n L) := by
  rw [Nat.gcd_comm (n+L) L, Nat.gcd_add_self_right, Nat.gcd_comm L n]

theorem reciprocal_scale {D n d : Nat} (hD : d ∣ D) (hn : d ∣ n) :
    D * (n/d) = n * (D/d) := by
  calc
    D * (n/d) = ((D/d)*d)*(n/d) := by rw [Nat.div_mul_cancel hD]
    _ = (D/d)*(d*(n/d)) := by ac_rfl
    _ = n*(D/d) := by rw [Nat.mul_comm d (n/d), Nat.div_mul_cancel hn, Nat.mul_comm]

theorem alt_map_mul (l : List Int) (k : Int) :
    alt (l.map (fun x => k*x)) = k * alt l := by
  induction l with
  | nil => simp [alt]
  | cons a l ih =>
    simp only [List.map_cons,alt,ih,Int.mul_sub]

#print axioms cofactorsUpTo_gcd
#print axioms gcd_class_period
#print axioms reciprocal_scale
#print axioms alt_map_mul
end A382837Density

namespace A382837Density

def certCoeff (B D g : Nat) : Int :=
  let l := (cofactorsUpTo B g).map fun d => Int.ofNat (D/d)
  alt l - if l.length % 2 = 0 then 0 else Int.ofNat (D/(B+1))

theorem tail_scale_bound {B D n d : Nat} (hd : B+1 ≤ d) (hD : B+1 ∣ D) :
    D * (n/d) ≤ n * (D/(B+1)) := by
  have h : (B+1)*(n/d) ≤ n := calc
    (B+1)*(n/d) ≤ d*(n/d) := Nat.mul_le_mul_right _ hd
    _ = (n/d)*d := Nat.mul_comm .. 
    _ ≤ n := Nat.div_mul_le_self n d
  calc
    D*(n/d) = (D/(B+1))*((B+1)*(n/d)) := by rw [←Nat.mul_assoc, Nat.div_mul_cancel hD]
    _ ≤ (D/(B+1))*n := Nat.mul_le_mul_left _ h
    _ = n*(D/(B+1)) := Nat.mul_comm ..

theorem prefix_mem_bounds {B n d : Nat} (h : d ∈ cofactorsUpTo B n) :
    2 ≤ d ∧ d ≤ B ∧ d ∣ n := by
  unfold cofactorsUpTo at h
  obtain ⟨hm,hb⟩ := List.mem_filter.mp h
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
  have hi' := List.mem_range.mp hi
  exact ⟨by omega,by omega,Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hb)⟩

/-- Scaled alternating cofactor gap is bounded below by the gcd-class certificate.
The remaining cofactor list must be increasing and consist only of cofactors > B.
The connection between the full divisor list of n and this split is the separate
number-theoretic input in the manuscript. -/
theorem scaled_cofactor_gap_lower (B D L n : Nat) (tail : List Nat)
    (hL : ∀ d, 2 ≤ d → d ≤ B → d ∣ L)
    (hD : ∀ d, 2 ≤ d → d ≤ B → d ∣ D) (hcap : B+1 ∣ D)
    (ht : tail.Pairwise (· ≤ ·)) (htd : ∀ d ∈ tail, B+1 ≤ d) :
    Int.ofNat n * certCoeff B D (Nat.gcd n L) ≤
    Int.ofNat D * alt (((cofactorsUpTo B n) ++ tail).map (fun d => Int.ofNat (n/d))) := by
  let p := (cofactorsUpTo B n).map fun d => Int.ofNat (D*(n/d))
  let t := tail.map fun d => Int.ofNat (D*(n/d))
  let cap := Int.ofNat (n*(D/(B+1)))
  have hpair : t.Pairwise (· ≥ ·) := by
    unfold t
    rw [List.pairwise_map]
    exact ht.imp_of_mem (by
      intro x y hx _ hxy
      have hxpos : 0 < x := by have := htd x hx; omega
      exact Int.ofNat_le.mpr (Nat.mul_le_mul_left D (Nat.div_le_div_left hxy hxpos)))
  have hnon : ∀ z ∈ t, 0 ≤ z := by
    intro z hz
    rcases List.mem_map.mp hz with ⟨d,_,rfl⟩
    exact Int.natCast_nonneg _
  have hb : ∀ z ∈ t, z ≤ cap := by
    intro z hz
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hz
    exact Int.ofNat_le.mpr (tail_scale_bound (htd d hd) hcap)
  have hc : 0 ≤ cap := Int.natCast_nonneg _
  have h := prefix_lower p t hpair hnon hc hb
  have hpm : p = ((cofactorsUpTo B (Nat.gcd n L)).map (fun d => Int.ofNat (D/d))).map (fun z => Int.ofNat n*z) := by
    unfold p
    rw [←cofactorsUpTo_gcd B n L hL, List.map_map]
    apply List.map_congr_left
    intro d hd
    obtain ⟨h1,h2,h3⟩ := prefix_mem_bounds hd
    rw [reciprocal_scale (hD d h1 h2) h3]
    change (↑(n * (D/d)) : Int) = (↑n : Int) * (↑(D/d) : Int)
    exact Int.natCast_mul ..
  have ha : alt (p++t) = Int.ofNat D * alt (((cofactorsUpTo B n) ++ tail).map (fun d => Int.ofNat (n/d))) := by
    unfold p t
    rw [← List.map_append]
    have hm : ((cofactorsUpTo B n ++ tail).map (fun d => Int.ofNat (D*(n/d)))) =
        (((cofactorsUpTo B n ++ tail).map (fun d => Int.ofNat (n/d))).map (fun z => Int.ofNat D*z)) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro d _
      change (↑(D * (n/d)) : Int) = (↑D : Int) * (↑(n/d) : Int)
      exact Int.natCast_mul ..
    rw [hm, alt_map_mul]
  rw [ha, hpm, alt_map_mul, List.length_map] at h
  unfold certCoeff
  have hcapEq : cap = Int.ofNat n * Int.ofNat (D/(B+1)) := Int.natCast_mul ..
  rw [hcapEq] at h
  rw [Int.mul_sub]
  by_cases hh : (cofactorsUpTo B (Nat.gcd n L)).length % 2 = 0
  · simp [hh] at h ⊢
    exact h
  · simp [hh] at h ⊢
    exact h

end A382837Density

namespace A382837Density

theorem range_pairwise_le : ∀ k : Nat, (List.range k).Pairwise (· ≤ ·)
  | 0 => by simp
  | k+1 => by
    rw [List.range_succ, List.pairwise_append]
    refine ⟨range_pairwise_le k, List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb
    have ha' := List.mem_range.mp ha
    have hb' := List.mem_singleton.mp hb
    omega

def remainingCofactors (B n : Nat) : List Nat :=
  ((List.range (n-B)).map (fun i => i+B+1)).filter fun d => n % d == 0

theorem cofactor_split {B n : Nat} (hB : 1 ≤ B) (hn : B ≤ n) :
    cofactorsUpTo n n = cofactorsUpTo B n ++ remainingCofactors B n := by
  unfold cofactorsUpTo remainingCofactors
  have h : n-1=(B-1)+(n-B) := by omega
  rw [h,List.range_add,List.map_append,List.filter_append]
  congr 1
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply]
  omega

theorem remaining_pairwise (B n : Nat) : (remainingCofactors B n).Pairwise (· ≤ ·) := by
  unfold remainingCofactors
  apply List.Pairwise.filter
  rw [List.pairwise_map]
  apply (range_pairwise_le (n-B)).imp
  intro a b h
  omega

theorem remaining_bound {B n d : Nat} (h : d ∈ remainingCofactors B n) : B+1 ≤ d := by
  unfold remainingCofactors at h
  obtain ⟨hm,_⟩ := List.mem_filter.mp h
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
  omega

/-- Cofactor form of n - chi(n), for n≥1, used in the manuscript.
Equivalence to the published descending-divisor definition uses the
bijection d ↦ n/d. -/
def gapCofactor (n : Nat) : Int :=
  alt ((cofactorsUpTo n n).map fun d => Int.ofNat (n/d))

theorem actual_cofactor_bound (B D L n : Nat) (hB : 1 ≤ B) (hn : B ≤ n)
    (hL : ∀ d, 2 ≤ d → d ≤ B → d ∣ L)
    (hD : ∀ d, 2 ≤ d → d ≤ B → d ∣ D) (hcap : B+1 ∣ D) :
    Int.ofNat n * certCoeff B D (Nat.gcd n L) ≤ Int.ofNat D * gapCofactor n := by
  unfold gapCofactor
  rw [cofactor_split hB hn]
  apply scaled_cofactor_gap_lower B D L n _ hL hD hcap
  · exact remaining_pairwise B n
  · intro d hd
    exact remaining_bound hd

#print axioms scaled_cofactor_gap_lower
#print axioms actual_cofactor_bound
end A382837Density

namespace A382837Density

/-- The class test becomes a strict cofactor-gap membership inequality, using
the totient ratio monotonicity as an explicit number-theoretic input. -/
theorem cofactor_class_membership
    (B D L n : Nat) (phi : Nat → Nat) (hB : 1 ≤ B) (hn : B ≤ n) (hDpos : 0 < D)
    (hL : ∀ d, 2 ≤ d → d ≤ B → d ∣ L)
    (hD : ∀ d, 2 ≤ d → d ≤ B → d ∣ D) (hcap : B+1 ∣ D)
    (hphi : (Nat.gcd n L) * phi n ≤ n * phi (Nat.gcd n L))
    (hcert : Int.ofNat D * Int.ofNat (phi (Nat.gcd n L)) <
       Int.ofNat (Nat.gcd n L) * certCoeff B D (Nat.gcd n L)) :
    Int.ofNat (phi n) < gapCofactor n := by
  have hnpos : 0 < n := by omega
  have hgpos := Nat.gcd_pos_of_pos_left L hnpos
  have hphi' : Int.ofNat (Nat.gcd n L) * Int.ofNat (phi n) ≤
      Int.ofNat n * Int.ofNat (phi (Nat.gcd n L)) := by
    change (↑(Nat.gcd n L) : Int) * ↑(phi n) ≤ ↑n * ↑(phi (Nat.gcd n L))
    rw [←Int.natCast_mul,←Int.natCast_mul]
    exact Int.ofNat_le.mpr hphi
  exact membership_from_certificate (Int.natCast_pos.mpr hnpos)
    (Int.natCast_pos.mpr hgpos) (Int.natCast_pos.mpr hDpos) hcert hphi'
    (actual_cofactor_bound B D L n hB hn hL hD hcap)

def goodClass (B D : Nat) (phi : Nat → Nat) (g : Nat) : Bool :=
  decide (Int.ofNat D * Int.ofNat (phi g) < Int.ofNat g * certCoeff B D g)

/-- A general finite count bound on [B,B+N), requiring only the totient ratio
inequality and the computed number of certified residues in one period.
The lists, membership implication and periodic counting are kernel-checked. -/
theorem cofactor_periodic_bound (B D L N : Nat) (phi : Nat → Nat)
    (hB : 1 ≤ B) (hDpos : 0 < D)
    (hL : ∀ d, 2 ≤ d → d ≤ B → d ∣ L)
    (hD : ∀ d, 2 ≤ d → d ≤ B → d ∣ D) (hcap : B+1 ∣ D)
    (hphi : ∀ n, (Nat.gcd n L) * phi n ≤ n * phi (Nat.gcd n L)) :
    (N/L)*count (fun k => goodClass B D phi (Nat.gcd (B+k) L)) L ≤
      count (fun k => decide (Int.ofNat (phi (B+k)) < gapCofactor (B+k))) N := by
  apply periodic_certificate_count
  · intro k
    rw [←Nat.add_assoc]
    exact gcd_class_period L (goodClass B D phi) (B+k)
  · intro k hk
    unfold goodClass at hk
    have hcert := of_decide_eq_true hk
    rw [decide_eq_true_eq]
    exact cofactor_class_membership B D L (B+k) phi hB (by omega) hDpos hL hD hcap
      (hphi (B+k)) hcert

#print axioms cofactor_class_membership
#print axioms cofactor_periodic_bound
end A382837Density

namespace A382837Density
def signedStep (st : Int × Int) (x : Int) : Int × Int :=
  (st.1 + st.2*x, -st.2)

theorem signed_fold_alt (l : List Int) (a s : Int) :
    l.foldl signedStep (a,s) =
      (a+s*alt l, if l.length % 2 = 0 then s else -s) := by
  induction l generalizing a s with
  | nil => simp [alt]
  | cons x l ih =>
    simp only [List.foldl_cons, signedStep]
    rw [ih]
    simp only [alt, List.length_cons, Int.mul_sub, Int.neg_mul]
    by_cases h : l.length % 2 = 0
    · have h' : (l.length+1)%2 ≠ 0 := by omega
      simp [h,h',Int.sub_eq_add_neg,Int.add_assoc]
    · have h' : (l.length+1)%2 = 0 := by omega
      simp [h,h',Int.sub_eq_add_neg,Int.add_assoc]
#print axioms signed_fold_alt
end A382837Density

namespace A382837Density
def coeffFold (B D g : Nat) : Int :=
  let (a,sign) := (List.range (B-1)).foldl (fun (a,s) i =>
    let d := i+2
    if g % d == 0 then (a+s*(Int.ofNat (D/d)), -s) else (a,s)) (0,1)
  if sign == -1 then a - Int.ofNat (D/(B+1)) else a

theorem filtered_fold (l : List Nat) (g D : Nat) (st : Int × Int) :
    l.foldl (fun (a,s) d =>
      if g%d == 0 then (a+s*(Int.ofNat (D/d)), -s) else (a,s)) st =
    ((l.filter fun d => g%d == 0).map fun d => Int.ofNat (D/d)).foldl signedStep st := by
  induction l generalizing st with
  | nil => simp
  | cons d l ih =>
    rcases st with ⟨a,s⟩
    cases h : (g%d == 0) with
    | false =>
      simp only [List.foldl_cons,List.filter_cons,h,Bool.false_eq_true,if_false]
      exact ih (a,s)
    | true =>
      simp only [List.foldl_cons,List.filter_cons,h,if_true,List.map_cons,signedStep]
      exact ih (a+s*Int.ofNat (D/d),-s)

theorem coeffFold_eq_certCoeff (B D g : Nat) :
    coeffFold B D g = certCoeff B D g := by
  unfold coeffFold certCoeff cofactorsUpTo
  have h := filtered_fold ((List.range (B-1)).map (·+2)) g D (0,1)
  rw [List.foldl_map] at h
  rw [h,signed_fold_alt]
  by_cases hp : (((List.range (B-1)).map (·+2)).filter (fun d => g%d == 0)).length % 2 = 0
  · simp [hp]
  · simp [hp]
#print axioms coeffFold_eq_certCoeff
end A382837Density
