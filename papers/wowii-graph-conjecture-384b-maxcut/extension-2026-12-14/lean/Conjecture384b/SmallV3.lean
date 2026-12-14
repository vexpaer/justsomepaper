/-
Conjecture384b.SmallV3: Theorem 5 — Unconditional closure of Conjecture 384b
for all connected graphs `G` on `n > 2` vertices with `|V_3| <= 4`.
-/
import Conjecture384b.VertexRemoval
namespace Conjecture384b
namespace SGraph
private theorem sumV_add_split' {n : Nat} (f g : Fin n → Nat) :
    sumV n (fun v => f v + g v) = sumV n f + sumV n g := by
  unfold sumV
  suffices ∀ l : List (Fin n),
      (l.map (fun v => f v + g v)).sum = (l.map f).sum + (l.map g).sum from
    this (List.finRange n)
  intro l
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega
private theorem sumV_comm {n : Nat} (f : Fin n → Fin n → Nat) :
    sumV n (fun a => sumV n (fun b => f a b)) = sumV n (fun b => sumV n (fun a => f a b)) := by
  unfold sumV
  suffices ∀ la : List (Fin n),
      (la.map (fun a => ((List.finRange n).map (fun b => f a b)).sum)).sum =
      ((List.finRange n).map (fun b => (la.map (fun a => f a b)).sum)).sum from
    this (List.finRange n)
  intro la
  induction la with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    induction (List.finRange n) with
    | nil => rfl
    | cons b bs ih =>
      simp only [List.map_cons, List.sum_cons, Nat.zero_add]
      exact ih
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    clear ih
    induction (List.finRange n) with
    | nil => simp
    | cons b bs ihb =>
      simp only [List.map_cons, List.sum_cons]
      omega
private theorem sumV_single' {n : Nat} (x : Fin n) (val : Nat) :
    sumV n (fun w => if w = x then val else 0) = val := by
  unfold sumV
  have hmem : x ∈ List.finRange n := List.mem_finRange x
  have hnd : (List.finRange n).Nodup := List.nodup_finRange n
  suffices ∀ l : List (Fin n), l.Nodup → x ∈ l →
      (l.map (fun w => if w = x then val else 0)).sum = val from
    this (List.finRange n) hnd hmem
  intro l hlnd hxl
  induction l with
  | nil => cases hxl
  | cons y ys ih =>
    simp only [List.nodup_cons] at hlnd
    simp only [List.mem_cons] at hxl
    simp only [List.map_cons, List.sum_cons]
    by_cases hyx : y = x
    · subst hyx
      have hnot : y ∉ ys := hlnd.1
      have hzero : ∀ zs : List (Fin n), y ∉ zs → (zs.map (fun w => if w = y then val else 0)).sum = 0 := by
        intro zs hnz
        induction zs with
        | nil => simp
        | cons z zs' ihz =>
          simp only [List.mem_cons, not_or] at hnz
          have hzy : z ≠ y := Ne.symm hnz.1
          simp only [List.map_cons, List.sum_cons, hzy, ↓reduceIte]
          rw [Nat.zero_add]; exact ihz hnz.2
      rw [hzero ys hnot]
      simp
    · have hxys : x ∈ ys := hxl.resolve_left (Ne.symm hyx)
      rw [ih hlnd.2 hxys]
      simp [hyx]
private theorem countV_beq_self' {n : Nat} (x : Fin n) : countV n (fun v => v == x) = 1 := by
  rw [← sumV_bool_eq_countV]
  have heq : (fun v : Fin n => if (v == x) = true then 1 else 0) = (fun v => if v = x then 1 else 0) := by
    funext v; by_cases hv : v = x <;> simp [hv]
  rw [heq]
  exact sumV_single' x 1
private theorem list_length_filter_eq_countP {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p).length = l.countP p := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons, List.countP_cons]
    cases p x <;> simp [ih]
private theorem sumV_fiber {n : Nat} (phi : Fin n → Fin n) (g : Fin n → Nat) :
    sumV n g = sumV n (fun w => sumV n (fun b => if phi b = w then g b else 0)) := by
  rw [sumV_comm]
  congr 1; funext b
  have h : (fun w => if phi b = w then g b else 0) = (fun w => if w = phi b then g b else 0) := by
    funext w; by_cases h' : phi b = w
    · simp [h']
    · simp [h', Ne.symm h']
  rw [h, sumV_single']
/-- Generic helper: if two distinct elements of a list satisfy `p`, then `l.countP p ≥ 2`. -/
private theorem countP_ge_two_of_two_mem {α : Type} (p : α → Bool) {x y : α}
    (hxy : x ≠ y) (hx : p x = true) (hy : p y = true) :
    ∀ l : List α, x ∈ l → y ∈ l → 2 ≤ l.countP p := by
  intro l hlx hly
  induction l with
  | nil => cases hlx
  | cons a as ih =>
    simp only [List.mem_cons] at hlx hly
    simp only [List.countP_cons]
    by_cases hax : a = x
    · subst hax
      have hya : y ∈ as := hly.resolve_left (Ne.symm hxy)
      have h1 : 1 ≤ as.countP p := Nat.succ_le_of_lt (List.countP_pos_iff.mpr ⟨y, hya, hy⟩)
      simp only [hx, ↓reduceIte]; omega
    · by_cases hay : a = y
      · subst hay
        have hxa : x ∈ as := hlx.resolve_left hxy
        have h1 : 1 ≤ as.countP p := Nat.succ_le_of_lt (List.countP_pos_iff.mpr ⟨x, hxa, hx⟩)
        simp only [hy, ↓reduceIte]; omega
      · have hxa : x ∈ as := hlx.resolve_left (fun h => hax h.symm)
        have hya : y ∈ as := hly.resolve_left (fun h => hay h.symm)
        have := ih hxa hya
        exact Nat.le_trans this (Nat.le_add_right _ _)
/-- Generic helper: if three distinct elements of a list satisfy `p`, then `l.countP p ≥ 3`. -/
private theorem countP_ge_three_of_three_mem {α : Type} (p : α → Bool) {x y z : α}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : p x = true) (hy : p y = true) (hz : p z = true) :
    ∀ l : List α, x ∈ l → y ∈ l → z ∈ l → 3 ≤ l.countP p := by
  intro l hlx hly hlz
  induction l with
  | nil => cases hlx
  | cons a as ih =>
    simp only [List.mem_cons] at hlx hly hlz
    simp only [List.countP_cons]
    by_cases hax : a = x
    · subst hax
      have hya := hly.resolve_left (Ne.symm hxy)
      have hza := hlz.resolve_left (Ne.symm hxz)
      have h2 := countP_ge_two_of_two_mem p hyz hy hz as hya hza
      simp only [hx, ↓reduceIte]; omega
    · by_cases hay : a = y
      · subst hay
        have hxa := hlx.resolve_left hxy
        have hza := hlz.resolve_left (Ne.symm hyz)
        have h2 := countP_ge_two_of_two_mem p hxz hx hz as hxa hza
        simp only [hy, ↓reduceIte]; omega
      · by_cases haz : a = z
        · subst haz
          have hxa := hlx.resolve_left hxz
          have hya := hly.resolve_left hyz
          have h2 := countP_ge_two_of_two_mem p hxy hx hy as hxa hya
          simp only [hz, ↓reduceIte]; omega
        · have hxa := hlx.resolve_left (fun h => hax h.symm)
          have hya := hly.resolve_left (fun h => hay h.symm)
          have hza := hlz.resolve_left (fun h => haz h.symm)
          have := ih hxa hya hza
          exact Nat.le_trans this (Nat.le_add_right _ _)
private theorem countV_ge_two_of_two {n : Nat} (p : Fin n → Bool) {x y : Fin n}
    (hxy : x ≠ y) (hx : p x = true) (hy : p y = true) : 2 ≤ countV n p :=
  countP_ge_two_of_two_mem p hxy hx hy (List.finRange n) (List.mem_finRange x) (List.mem_finRange y)
private theorem countV_ge_three_of_three {n : Nat} (p : Fin n → Bool) {x y z : Fin n}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : p x = true) (hy : p y = true) (hz : p z = true) : 3 ≤ countV n p :=
  countP_ge_three_of_three_mem p hxy hxz hyz hx hy hz (List.finRange n)
    (List.mem_finRange x) (List.mem_finRange y) (List.mem_finRange z)
private theorem walkLe_of_all_deg_le_one {n : Nat} (G : SGraph n)
    (hle : ∀ x : Fin n, G.deg x ≤ 1) :
    ∀ k (u v : Fin n), G.WalkLe k u v → v = u ∨ G.adj u v = true := by
  intro k
  induction k with
  | zero =>
    intro u v hv
    exact Or.inl hv.symm
  | succ k ih =>
    intro u v hv
    rcases hv with rfl | ⟨w, huw, hwk⟩
    · exact Or.inl rfl
    · rcases ih w v hwk with rfl | hwv
      · exact Or.inr huw
      · have hwu : G.adj w u = true := by rw [G.symm]; exact huw
        have hvu : v = u := Decidable.byContradiction fun hne => by
          have h2 : 2 ≤ G.deg w :=
            countV_ge_two_of_two (fun x => G.adj w x) (Ne.symm hne) hwu hwv
          have := hle w
          omega
        exact Or.inl hvu
/-- If `n > 2` and `G` is connected, then some vertex has degree `>= 2`. -/
theorem exists_deg_ge_two_of_connected {n : Nat} (G : SGraph n) (hn : 2 < n)
    (hconn : G.Connected) : ∃ v : Fin n, 2 ≤ G.deg v := by
  let p : Fin n → Bool := fun v => decide (2 ≤ G.deg v)
  cases hfind : (List.finRange n).find? p with
  | some v =>
    exact ⟨v, decide_eq_true_eq.mp (List.find?_some (p := p) hfind)⟩
  | none =>
    exfalso
    have hle : ∀ x : Fin n, G.deg x ≤ 1 := by
      intro x
      have hnone := List.find?_eq_none.mp hfind x (List.mem_finRange x)
      have hp : p x = false := by cases h : p x <;> simp_all
      dsimp [p] at hp
      have hnot : ¬(2 ≤ G.deg x) := fun h => by
        have : decide (2 ≤ G.deg x) = true := decide_eq_true h
        rw [this] at hp; cases hp
      omega
    let v0 : Fin n := ⟨0, by omega⟩
    let v1 : Fin n := ⟨1, by omega⟩
    let v2 : Fin n := ⟨2, by omega⟩
    obtain ⟨k1, hk1⟩ := hconn v0 v1
    obtain ⟨k2, hk2⟩ := hconn v0 v2
    have h1 := walkLe_of_all_deg_le_one G hle k1 v0 v1 hk1
    have h2 := walkLe_of_all_deg_le_one G hle k2 v0 v2 hk2
    have hne1 : v1 ≠ v0 := fun h => by have := congrArg Fin.val h; dsimp [v1, v0] at this; omega
    have hne2 : v2 ≠ v0 := fun h => by have := congrArg Fin.val h; dsimp [v2, v0] at this; omega
    have hne12 : v1 ≠ v2 := fun h => by have := congrArg Fin.val h; dsimp [v1, v2] at this; omega
    have ha1 : G.adj v0 v1 = true := h1.resolve_left hne1
    have ha2 : G.adj v0 v2 = true := h2.resolve_left hne2
    have hdeg2 : 2 ≤ G.deg v0 :=
      countV_ge_two_of_two (fun x => G.adj v0 x) hne12 ha1 ha2
    have := hle v0
    omega
/-- Case `|V_3| = 0`. -/
theorem conjecture_of_countV3_zero {n : Nat} (G : SGraph n) (hn : 2 < n)
    (hconn : G.Connected) (h0 : G.countV3 = 0) :
    ∃ D : Fin n → Bool, G.IsTwoDom D ∧ 2 * countV n D + G.numDistinctTri ≤ 2 * n := by
  obtain ⟨v, hv⟩ := exists_deg_ge_two_of_connected G hn hconn
  let D : Fin n → Bool := fun x => !(x == v)
  have hdom : G.IsTwoDom D := by
    intro x hx
    have hxv : x = v := by
      cases h : (x == v)
      · simp [D, h] at hx
      · exact beq_iff_eq.mp h
    subst hxv
    have heq : (fun u => G.adj x u && D u) = (fun u => G.adj x u) := by
      funext u
      by_cases hux : u = x
      · subst hux; have hll := G.loopless u; rw [hll]; rfl
      · have hf : (u == x) = false := beq_false_of_ne hux
        simp [D, hf]
    unfold degIn
    rw [heq]
    exact hv
  have hcnt : countV n D + 1 = n := by
    have hc := countV_add_compl n (fun x => x == v)
    have h1 : countV n (fun x => x == v) = 1 := by
      rw [← sumV_bool_eq_countV]
      have heq : (fun x : Fin n => if (x == v) = true then 1 else 0) = (fun x => if x = v then 1 else 0) := by
        funext x; by_cases hx : x = v <;> simp [hx]
      rw [heq]
      exact sumV_single' v 1
    have hD : countV n (fun x => !(x == v)) = countV n D := rfl
    omega
  have htri := numDistinctTri_le_two_add_V3 G
  exact ⟨D, hdom, by omega⟩
/-- Chosen `V_2`-vertices in triangles with `u`. -/
def triV2Choice {n : Nat} (G : SGraph n) (u w : Fin n) : Bool :=
  !G.V3 w && G.adj u w &&
    (List.finRange n).any (fun z => G.adj u z && G.adj w z && (G.V3 z || decide (w.val < z.val)))
/-- Every `w` with `G.triV2Choice u w = true` has `G.deg w = 2` and `G.adj u w = true`. -/
theorem triV2Choice_le_deg2Neighbors {n : Nat} (G : SGraph n) (u : Fin n) :
    countV n (G.triV2Choice u) ≤ countV n (G.deg2Neighbors u) := by
  apply countV_mono
  intro w hw
  unfold triV2Choice at hw
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true] at hw
  rcases hw with ⟨⟨hV3w, huw⟩, ⟨z, _, ⟨⟨huz, hwz⟩, _⟩⟩⟩
  have hwu : G.adj w u = true := by rw [G.symm]; exact huw
  have hne : u ≠ z := by intro h; subst h; have hll := G.loopless u; rw [hll] at huz; cases huz
  have hdeg2 : 2 ≤ G.deg w :=
    countV_ge_two_of_two (fun x => G.adj w x) hne hwu hwz
  have hdeg_le2 : G.deg w ≤ 2 := by
    unfold V3 at hV3w
    have hnot : ¬(3 ≤ G.deg w) := fun h => by
      have : decide (3 ≤ G.deg w) = true := decide_eq_true h
      rw [this] at hV3w; cases hV3w
    omega
  unfold deg2Neighbors
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨huw, by omega⟩
/-- `D := fun x => !G.triV2Choice u x` is a 2-dominating set when `G.V3 u = true`. -/
theorem isTwoDom_compl_triV2Choice {n : Nat} (G : SGraph n) (u : Fin n)
    (hu : G.V3 u = true) :
    G.IsTwoDom (fun x => !G.triV2Choice u x) := by
  intro w hw
  have hCw : G.triV2Choice u w = true := by
    cases h : G.triV2Choice u w <;> simp_all
  have hCw' := hCw
  unfold triV2Choice at hCw'
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true] at hCw'
  rcases hCw' with ⟨⟨hV3w, huw⟩, ⟨z, _, ⟨⟨huz, hwz⟩, hcond⟩⟩⟩
  have hwu : G.adj w u = true := by rw [G.symm]; exact huw
  have hne_uz : u ≠ z := by intro h; subst h; have hll := G.loopless u; rw [hll] at huz; cases huz
  have hCu : G.triV2Choice u u = false := by
    unfold triV2Choice; simp [hu]
  have hCz : G.triV2Choice u z = false := by
    cases hV3z : G.V3 z
    · cases hCz_val : G.triV2Choice u z
      · rfl
      · exfalso
        have hCz' := hCz_val
        unfold triV2Choice at hCz'
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true] at hCz'
        rcases hCz' with ⟨⟨_, _⟩, ⟨z', _, ⟨⟨huz', hzz'⟩, hcond'⟩⟩⟩
        have hdeg_z : G.deg z ≤ 2 := by
          unfold V3 at hV3z
          have hnot : ¬(3 ≤ G.deg z) := fun h => by
            have : decide (3 ≤ G.deg z) = true := decide_eq_true h
            rw [this] at hV3z; cases hV3z
          omega
        have hne_uw : u ≠ w := by intro h; subst h; simp [G.loopless] at huw
        have hzu : G.adj z u = true := by rw [G.symm]; exact huz
        have hzw_adj : G.adj z w = true := by rw [G.symm]; exact hwz
        have hz'_mem : z' = u ∨ z' = w := Decidable.byContradiction fun hnot => by
          have h1 : z' ≠ u := fun h => hnot (Or.inl h)
          have h2 : z' ≠ w := fun h => hnot (Or.inr h)
          have h3 : 3 ≤ G.deg z :=
            countV_ge_three_of_three (fun x => G.adj z x) hne_uw h1.symm h2.symm hzu hzw_adj hzz'
          omega
        rcases hz'_mem with rfl | rfl
        · have hll := G.loopless z'; rw [hll] at huz'; cases huz'
        · rw [hV3z] at hcond
          simp only [Bool.false_or, decide_eq_true_eq] at hcond
          rw [hV3w] at hcond'
          simp only [Bool.false_or, decide_eq_true_eq] at hcond'
          omega
    · unfold triV2Choice; simp [hV3z]
  exact countV_ge_two_of_two (fun x => G.adj w x && !G.triV2Choice u x) hne_uz
    (by simp [hwu, hCu]) (by simp [hwz, hCz])
/-- Number of triangles containing `u` whose other two vertices are both in `V_3`. -/
def triCountInV3 {n : Nat} (G : SGraph n) (u : Fin n) : Nat :=
  sumV n (fun a => countV n (fun b =>
    decide (a.val < b.val) && G.adj u a && G.adj u b && G.adj a b && G.V3 a && G.V3 b))
/-- Triangle-picking decomposition: `G.triCount u ≤ countV n (G.triV2Choice u) + G.triCountInV3 u`. -/
theorem triCount_le_triV2Choice_add_V3 {n : Nat} (G : SGraph n) (u : Fin n) :
    G.triCount u ≤ countV n (G.triV2Choice u) + G.triCountInV3 u := by
  let Q : Fin n → Fin n → Bool := fun a b =>
    decide (a.val < b.val) && G.adj u a && G.adj u b && G.adj a b && !(G.V3 a && G.V3 b)
  have hsplit : G.triCount u ≤ sumV n (fun a => countV n (Q a)) + G.triCountInV3 u := by
    unfold triCount triCountInV3
    have hpt : ∀ a,
        countV n (fun b => decide (a.val < b.val) && G.adj u a && G.adj u b && G.adj a b) ≤
        countV n (Q a) +
        countV n (fun b => decide (a.val < b.val) && G.adj u a && G.adj u b && G.adj a b && G.V3 a && G.V3 b) := by
      intro a
      rw [countV_split n (fun b => decide (a.val < b.val) && G.adj u a && G.adj u b && G.adj a b)
        (fun _ => !(G.V3 a && G.V3 _))]
      have h1 : (fun b => (decide (a.val < b.val) && G.adj u a && G.adj u b && G.adj a b) && !(G.V3 a && G.V3 b)) = Q a := by
        funext b; rfl
      have h2 : (fun b => (decide (a.val < b.val) && G.adj u a && G.adj u b && G.adj a b) && !(!(G.V3 a && G.V3 b))) =
          (fun b => decide (a.val < b.val) && G.adj u a && G.adj u b && G.adj a b && G.V3 a && G.V3 b) := by
        funext b; cases decide (a.val < b.val) <;> cases G.adj u a <;> cases G.adj u b <;> cases G.adj a b <;> cases G.V3 a <;> cases G.V3 b <;> rfl
      rw [h1, h2]
      exact Nat.le_refl _
    have hsum := sumV_le_sumV hpt
    rw [sumV_add_split'] at hsum
    exact hsum
  let phi : Fin n → Fin n → Fin n := fun a b => if !G.V3 a then a else b
  have hphi_choice : ∀ a b, Q a b = true → G.triV2Choice u (phi a b) = true := by
    intro a b hQ
    dsimp [Q] at hQ
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hQ
    rcases hQ with ⟨⟨⟨⟨hab, hua⟩, hub⟩, hab_adj⟩, hnotV3⟩
    dsimp [phi]
    cases hV3a : G.V3 a
    · simp only [Bool.not_false, ↓reduceIte]
      unfold triV2Choice
      simp only [hV3a, Bool.not_false, Bool.true_and, hua, Bool.and_true, List.any_eq_true]
      refine ⟨b, List.mem_finRange b, ?_⟩
      simp [hub, hab_adj, hab]
    · have hV3b : G.V3 b = false := by cases h : G.V3 b <;> simp_all
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      unfold triV2Choice
      simp only [hV3b, Bool.not_false, Bool.true_and, hub, Bool.and_true, List.any_eq_true]
      refine ⟨a, List.mem_finRange a, ?_⟩
      have hba : G.adj b a = true := by rw [G.symm]; exact hab_adj
      simp [hua, hba, hV3a]
  have hphi_inj : ∀ a1 b1 a2 b2, Q a1 b1 = true → Q a2 b2 = true →
      phi a1 b1 = phi a2 b2 → a1 = a2 ∧ b1 = b2 := by
    intro a1 b1 a2 b2 hQ1 hQ2 heq
    dsimp [Q] at hQ1 hQ2
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hQ1 hQ2
    rcases hQ1 with ⟨⟨⟨⟨hab1, hua1⟩, hub1⟩, hab_adj1⟩, hnotV3_1⟩
    rcases hQ2 with ⟨⟨⟨⟨hab2, hua2⟩, hub2⟩, hab_adj2⟩, hnotV3_2⟩
    let w := phi a1 b1
    have hV3w : G.V3 w = false := by
      dsimp [w, phi]
      cases hV3a1 : G.V3 a1
      · exact hV3a1
      · cases h : G.V3 b1 <;> simp_all
    have hdeg_w : G.deg w ≤ 2 := by
      unfold V3 at hV3w
      have hnot : ¬(3 ≤ G.deg w) := fun h => by
        have : decide (3 ≤ G.deg w) = true := decide_eq_true h
        rw [this] at hV3w; cases hV3w
      omega
    let z1 := if !G.V3 a1 then b1 else a1
    let z2 := if !G.V3 a2 then b2 else a2
    have hw_z1 : G.adj w z1 = true := by
      dsimp [w, phi, z1]; cases G.V3 a1 <;> simp [hab_adj1, G.symm]
    have hw_z2 : G.adj w z2 = true := by
      dsimp [w]; rw [heq]; dsimp [phi, z2]; cases G.V3 a2 <;> simp [hab_adj2, G.symm]
    have hw_u : G.adj w u = true := by
      dsimp [w, phi]
      cases hV3a1 : G.V3 a1
      · simp only [Bool.not_false, ↓reduceIte]; rw [G.symm]; exact hua1
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rw [G.symm]; exact hub1
    have hne_uz1 : u ≠ z1 := fun h => by
      dsimp [z1] at h; cases hV3a1 : G.V3 a1 <;> simp [hV3a1] at h
      · subst h; rw [G.loopless] at hub1; cases hub1
      · subst h; rw [G.loopless] at hua1; cases hua1
    have hne_uz2 : u ≠ z2 := fun h => by
      dsimp [z2] at h; cases hV3a2 : G.V3 a2 <;> simp [hV3a2] at h
      · subst h; rw [G.loopless] at hub2; cases hub2
      · subst h; rw [G.loopless] at hua2; cases hua2
    have hz12 : z2 = z1 := Decidable.byContradiction fun hne => by
      have h3 : 3 ≤ G.deg w :=
        countV_ge_three_of_three (fun x => G.adj w x) hne_uz1 hne_uz2 (Ne.symm hne) hw_u hw_z1 hw_z2
      omega
    dsimp [w, phi, z1, z2] at heq hz12
    cases h1 : G.V3 a1 <;> cases h2 : G.V3 a2 <;> simp [h1, h2] at heq hz12
    · exact ⟨heq, hz12.symm⟩
    · subst heq; subst hz12; omega
    · subst heq; subst hz12; omega
    · exact ⟨hz12.symm, heq⟩
  have hreord : sumV n (fun a => countV n (Q a)) ≤ countV n (G.triV2Choice u) := by
    have hstep1 : sumV n (fun a => countV n (Q a)) =
        sumV n (fun a => sumV n (fun b => if Q a b then 1 else 0)) := by
      congr 1; funext a; rw [← sumV_bool_eq_countV]
    have hstep2 : sumV n (fun a => sumV n (fun b => if Q a b then 1 else 0)) =
        sumV n (fun w => sumV n (fun a => sumV n (fun b => if phi a b = w then (if Q a b then 1 else 0) else 0))) := by
      have hinner : sumV n (fun a => sumV n (fun b => if Q a b then 1 else 0)) =
          sumV n (fun a => sumV n (fun w => sumV n (fun b => if phi a b = w then (if Q a b then 1 else 0) else 0))) := by
        congr 1; funext a; exact sumV_fiber (phi a) (fun b => if Q a b then 1 else 0)
      rw [hinner, sumV_comm]
    have hstep3 : sumV n (fun w => sumV n (fun a => sumV n (fun b => if phi a b = w then (if Q a b then 1 else 0) else 0))) ≤
        sumV n (fun w => if G.triV2Choice u w then 1 else 0) := by
      apply sumV_le_sumV
      intro w
      let R : Fin n → Fin n → Bool := fun a b => decide (phi a b = w) && Q a b
      have heq_R : sumV n (fun a => sumV n (fun b => if phi a b = w then (if Q a b then 1 else 0) else 0)) =
          sumV n (fun a => countV n (R a)) := by
        congr 1; funext a
        rw [← sumV_bool_eq_countV]
        congr 1; funext b
        dsimp [R]; by_cases h : phi a b = w <;> by_cases hq : Q a b = true
        · simp [h, hq]
        · have hqf : Q a b = false := by cases h' : Q a b <;> simp_all
          simp [h, hqf]
        · simp [h, hq]
        · have hqf : Q a b = false := by cases h' : Q a b <;> simp_all
          simp [h, hqf]
      rw [heq_R]
      cases hCw : G.triV2Choice u w
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hzero : ∀ a, countV n (R a) = 0 := by
          intro a
          unfold countV
          rw [List.countP_eq_zero]
          intro b _ hb
          dsimp [R] at hb
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
          have htrue := hphi_choice a b hb.2
          rw [hb.1, hCw] at htrue
          cases htrue
        rw [Nat.le_zero]
        unfold sumV
        suffices ∀ l : List (Fin n), (l.map (fun a => countV n (R a))).sum = 0 from this (List.finRange n)
        intro l; induction l with | nil => simp | cons x xs ih => simp [hzero x, ih]
      · simp only [↓reduceIte]
        have hrow : ∀ a, countV n (R a) ≤ 1 := by
          intro a
          apply countV_le_one_of_unique
          intro b1 b2 hb1 hb2
          dsimp [R] at hb1 hb2
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hb1 hb2
          exact (hphi_inj a b1 a b2 hb1.2 hb2.2 (hb1.1.trans hb2.1.symm)).2
        have hcol : ∀ a1 a2, 0 < countV n (R a1) → 0 < countV n (R a2) → a1 = a2 := by
          intro a1 a2 h1 h2
          obtain ⟨b1, hb1⟩ := exists_of_countV_pos h1
          obtain ⟨b2, hb2⟩ := exists_of_countV_pos h2
          dsimp [R] at hb1 hb2
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hb1 hb2
          exact (hphi_inj a1 b1 a2 b2 hb1.2 hb2.2 (hb1.1.trans hb2.1.symm)).1
        calc sumV n (fun a => countV n (R a))
            ≤ sumV n (fun a => if decide (0 < countV n (R a)) then 1 else 0) := by
              apply sumV_le_sumV
              intro a
              have hr := hrow a
              cases hpos : decide (0 < countV n (R a))
              · have h0 : ¬(0 < countV n (R a)) := fun hlt => by
                  have : decide (0 < countV n (R a)) = true := decide_eq_true hlt
                  rw [this] at hpos; cases hpos
                simp; omega
              · simp; omega
          _ = countV n (fun a => decide (0 < countV n (R a))) := sumV_bool_eq_countV n _
          _ ≤ 1 := by
              apply countV_le_one_of_unique
              intro a1 a2 h1 h2
              exact hcol a1 a2 (decide_eq_true_eq.mp h1) (decide_eq_true_eq.mp h2)
    rw [sumV_bool_eq_countV] at hstep3
    omega
  omega
/-- Helper: if every `triCount G v` is `≤ 1` or in `{c1, c2}`, then `numDistinctTri G ≤ 4`. -/
theorem numDistinctTri_le_four_of_range {n : Nat} (G : SGraph n) (c1 c2 : Nat)
    (h : ∀ v : Fin n, G.triCount v ≤ 1 ∨ G.triCount v = c1 ∨ G.triCount v = c2) :
    G.numDistinctTri ≤ 4 := by
  unfold numDistinctTri
  let hit : Fin (n * n) → Bool := fun k => (List.finRange n).any (fun v => decide (G.triCount v = k.val))
  have hsp1 := countV_split (n * n) hit (fun k => decide (k.val ≤ 1))
  have hlow : countV (n * n) (fun k => hit k && decide (k.val ≤ 1)) ≤ 2 := by
    have hsp2 := countV_split (n * n) (fun k => hit k && decide (k.val ≤ 1)) (fun k => decide (k.val = 0))
    have ha : countV (n * n) (fun k => hit k && decide (k.val ≤ 1) && decide (k.val = 0)) ≤ 1 := by
      apply countV_le_one_of_unique
      intro k1 k2 hk1 hk2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hk1 hk2
      ext; omega
    have hb : countV (n * n) (fun k => hit k && decide (k.val ≤ 1) && !decide (k.val = 0)) ≤ 1 := by
      apply countV_le_one_of_unique
      intro k1 k2 hk1 hk2
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at hk1 hk2
      ext; omega
    omega
  have hhigh : countV (n * n) (fun k => hit k && !decide (k.val ≤ 1)) ≤ 2 := by
    have hsp3 := countV_split (n * n) (fun k => hit k && !decide (k.val ≤ 1)) (fun k => decide (k.val = c1))
    have hc1 : countV (n * n) (fun k => hit k && !decide (k.val ≤ 1) && decide (k.val = c1)) ≤ 1 := by
      apply countV_le_one_of_unique
      intro k1 k2 hk1 hk2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hk1 hk2
      ext; omega
    have hc2 : countV (n * n) (fun k => hit k && !decide (k.val ≤ 1) && !decide (k.val = c1)) ≤ 1 := by
      apply countV_le_one_of_unique
      intro k1 k2 hk1 hk2
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hk1 hk2
      obtain ⟨⟨hhit1, hgt1⟩, hne1⟩ := hk1
      obtain ⟨⟨hhit2, hgt2⟩, hne2⟩ := hk2
      dsimp [hit] at hhit1 hhit2
      rw [List.any_eq_true] at hhit1 hhit2
      obtain ⟨v1, _, hv1⟩ := hhit1
      obtain ⟨v2, _, hv2⟩ := hhit2
      have hv1' := decide_eq_true_eq.mp hv1
      have hv2' := decide_eq_true_eq.mp hv2
      rcases h v1 with hle1 | hc1_1 | hc2_1
      · omega
      · omega
      · rcases h v2 with hle2 | hc1_2 | hc2_2
        · omega
        · omega
        · ext; omega
    omega
  change countV (n * n) hit ≤ 4
  omega
/-- Helper: if every `triCount G v ≤ 1`, then `numDistinctTri G ≤ 2`. -/
private theorem numDistinctTri_le_two_of_all_le_one {n : Nat} (G : SGraph n)
    (hall : ∀ v : Fin n, G.triCount v ≤ 1) : G.numDistinctTri ≤ 2 := by
  unfold numDistinctTri
  have hsp := countV_split (n * n) (fun k => (List.finRange n).any (fun v => decide (G.triCount v = k.val)))
    (fun k => decide (k.val ≤ 1))
  have h0 : countV (n * n) (fun k => (List.finRange n).any (fun v => decide (G.triCount v = k.val)) && !decide (k.val ≤ 1)) = 0 := by
    unfold countV; rw [List.countP_eq_zero]
    intro k _ hk
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.any_eq_true, decide_eq_true_eq] at hk
    obtain ⟨⟨v, _, hv⟩, hk2⟩ := hk
    have := hall v; omega
  have hlow : countV (n * n) (fun k => (List.finRange n).any (fun v => decide (G.triCount v = k.val)) && decide (k.val ≤ 1)) ≤ 2 := by
    have hsp2 := countV_split (n * n) (fun k => (List.finRange n).any (fun v => decide (G.triCount v = k.val)) && decide (k.val ≤ 1))
      (fun k => decide (k.val = 0))
    have ha : countV (n * n) (fun k => (List.finRange n).any (fun v => decide (G.triCount v = k.val)) && decide (k.val ≤ 1) && decide (k.val = 0)) ≤ 1 := by
      apply countV_le_one_of_unique; intro k1 k2 hk1 hk2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hk1 hk2; ext; omega
    have hb : countV (n * n) (fun k => (List.finRange n).any (fun v => decide (G.triCount v = k.val)) && decide (k.val ≤ 1) && !decide (k.val = 0)) ≤ 1 := by
      apply countV_le_one_of_unique; intro k1 k2 hk1 hk2
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at hk1 hk2; ext; omega
    omega
  change countV (n * n) (fun k => (List.finRange n).any (fun v => decide (G.triCount v = k.val))) ≤ 2
  omega
/-- Helper: bound `triCountInV3 G u = 0` when `G.countV3 ≤ 2`. -/
theorem triCountInV3_eq_zero_of_countV3_le_two {n : Nat} (G : SGraph n) (u : Fin n)
    (hu : G.V3 u = true) (h2 : G.countV3 ≤ 2) : G.triCountInV3 u = 0 := by
  unfold triCountInV3
  apply Nat.eq_zero_of_le_zero
  have hzero : ∀ a, countV n (fun b => decide (a.val < b.val) && G.adj u a && G.adj u b && G.adj a b && G.V3 a && G.V3 b) = 0 := by
    intro a
    unfold countV
    rw [List.countP_eq_zero]
    intro b _ hb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    rcases hb with ⟨⟨⟨⟨⟨hab, hua⟩, hub⟩, _⟩, hV3a⟩, hV3b⟩
    have hne_ab : a ≠ b := fun h => by subst h; omega
    have hne_ua : u ≠ a := fun h => by subst h; simp [G.loopless] at hua
    have hne_ub : u ≠ b := fun h => by subst h; simp [G.loopless] at hub
    have h3 : 3 ≤ G.countV3 :=
      countV_ge_three_of_three (V3 G) hne_ua hne_ub hne_ab hu hV3a hV3b
    omega
  unfold sumV
  suffices ∀ l : List (Fin n),
      (l.map (fun a => countV n (fun b => decide (a.val < b.val) && G.adj u a && G.adj u b && G.adj a b && G.V3 a && G.V3 b))).sum ≤ 0 from
    this (List.finRange n)
  intro l
  induction l with
  | nil => simp
  | cons x xs ih => simp [hzero x, ih]
/-- Helper: `triCountInV3 G u ≤ 1` when `G.countV3 ≤ 3`. -/
theorem triCountInV3_le_one_of_countV3_le_three {n : Nat} (G : SGraph n) (u : Fin n)
    (hu : G.V3 u = true) (h3 : G.countV3 ≤ 3) : G.triCountInV3 u ≤ 1 := by
  unfold triCountInV3
  let P : Fin n → Fin n → Bool := fun a b =>
    decide (a.val < b.val) && G.adj u a && G.adj u b && G.adj a b && G.V3 a && G.V3 b
  have huniq : ∀ a1 b1 a2 b2, P a1 b1 = true → P a2 b2 = true → a1 = a2 ∧ b1 = b2 := by
    intro a1 b1 a2 b2 h1 h2
    dsimp [P] at h1 h2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2
    rcases h1 with ⟨⟨⟨⟨⟨hab1, hua1⟩, hub1⟩, _⟩, hV3a1⟩, hV3b1⟩
    rcases h2 with ⟨⟨⟨⟨⟨hab2, hua2⟩, hub2⟩, _⟩, hV3a2⟩, hV3b2⟩
    have hne_ua1 : u ≠ a1 := fun h => by subst h; simp [G.loopless] at hua1
    have hne_ub1 : u ≠ b1 := fun h => by subst h; simp [G.loopless] at hub1
    have hne_ab1 : a1 ≠ b1 := fun h => by subst h; omega
    have hnot4 : ∀ x : Fin n, G.V3 x = true → x = u ∨ x = a1 ∨ x = b1 := by
      intro x hx
      exact Decidable.byContradiction fun hnot => by
        have hxu : u ≠ x := fun h => hnot (Or.inl h.symm)
        have hxa : a1 ≠ x := fun h => hnot (Or.inr (Or.inl h.symm))
        have hxb : b1 ≠ x := fun h => hnot (Or.inr (Or.inr h.symm))
        have h4 : 4 ≤ G.countV3 := by
          -- Four distinct vertices in V3: u, a1, b1, x
          have hsp := countV_split n (V3 G) (fun y => y == x)
          have hx1 : countV n (fun y => G.V3 y && (y == x)) = 1 := by
            have heq : (fun y => G.V3 y && (y == x)) = (fun y => y == x) := by
              funext y; by_cases hy : y = x
              · subst hy; simp [hx]
              · have hf : (y == x) = false := beq_false_of_ne hy
                simp [hf]
            rw [heq]; exact countV_beq_self' x
          have h3' : 3 ≤ countV n (fun y => G.V3 y && !(y == x)) :=
            countV_ge_three_of_three (fun y => G.V3 y && !(y == x)) hne_ua1 hne_ub1 hne_ab1
              (by simp [hu]; exact hxu)
              (by simp [hV3a1]; exact hxa)
              (by simp [hV3b1]; exact hxb)
          change countV n (V3 G) ≤ 3 at h3
          omega
        omega
    rcases hnot4 a2 hV3a2 with rfl | rfl | rfl
    · simp [G.loopless] at hua2
    · rcases hnot4 b2 hV3b2 with rfl | rfl | rfl
      · simp [G.loopless] at hub2
      · omega
      · exact ⟨rfl, rfl⟩
    · rcases hnot4 b2 hV3b2 with rfl | rfl | rfl
      · simp [G.loopless] at hub2
      · omega
      · omega
  have hrow : ∀ a, countV n (P a) ≤ 1 := by
    intro a; apply countV_le_one_of_unique
    intro b1 b2 hb1 hb2
    exact (huniq a b1 a b2 hb1 hb2).2
  have hcol : ∀ a1 a2, 0 < countV n (P a1) → 0 < countV n (P a2) → a1 = a2 := by
    intro a1 a2 h1 h2
    obtain ⟨b1, hb1⟩ := exists_of_countV_pos h1
    obtain ⟨b2, hb2⟩ := exists_of_countV_pos h2
    exact (huniq a1 b1 a2 b2 hb1 hb2).1
  calc sumV n (fun a => countV n (P a))
      ≤ sumV n (fun a => if decide (0 < countV n (P a)) then 1 else 0) := by
        apply sumV_le_sumV
        intro a
        have hr := hrow a
        cases hpos : decide (0 < countV n (P a))
        · have h0 : ¬(0 < countV n (P a)) := fun hlt => by
            have : decide (0 < countV n (P a)) = true := decide_eq_true hlt
            rw [this] at hpos; cases hpos
          simp; omega
        · simp; omega
    _ = countV n (fun a => decide (0 < countV n (P a))) := sumV_bool_eq_countV n _
    _ ≤ 1 := by
        apply countV_le_one_of_unique
        intro a1 a2 h1 h2
        exact hcol a1 a2 (decide_eq_true_eq.mp h1) (decide_eq_true_eq.mp h2)
/-- Case `|V_3| = 1`. -/
theorem conjecture_of_countV3_one {n : Nat} (G : SGraph n) (h1 : G.countV3 = 1) :
    ∃ D : Fin n → Bool, G.IsTwoDom D ∧ 2 * countV n D + G.numDistinctTri ≤ 2 * n := by
  have hle_n : 1 ≤ n := by
    have := countV_le n (V3 G); change G.countV3 ≤ n at this; omega
  rcases Nat.lt_or_ge G.numDistinctTri 3 with hlt | hge
  · obtain ⟨D, hdom, hle⟩ := two_gamma2_le_two_n_sub_V3_odd G (by omega)
    exact ⟨D, hdom, by omega⟩
  · have hnot : ¬(∀ v : Fin n, G.triCount v ≤ 1) := by
      intro hall
      have hle2 := numDistinctTri_le_two_of_all_le_one G hall
      omega
    have hex : ∃ u : Fin n, 2 ≤ G.triCount u := by
      let p : Fin n → Bool := fun v => decide (2 ≤ G.triCount v)
      cases hfind : (List.finRange n).find? p with
      | some u => exact ⟨u, decide_eq_true_eq.mp (List.find?_some (p := p) hfind)⟩
      | none =>
        exfalso; apply hnot; intro v
        have hnone := List.find?_eq_none.mp hfind v (List.mem_finRange v)
        have hf : p v = false := by cases h : p v <;> simp_all
        dsimp [p] at hf
        have := decide_eq_false_iff_not.mp hf; omega
    obtain ⟨u, hu2⟩ := hex
    have hV3u : G.V3 u = true := by
      unfold V3; rw [decide_eq_true_eq]
      rcases Nat.lt_or_ge (G.deg u) 3 with hlt' | hge'
      · have := triCount_le_one_of_deg_le_two G u (by omega); omega
      · exact hge'
    have h0_in := triCountInV3_eq_zero_of_countV3_le_two G u hV3u (by omega)
    have hpick := triCount_le_triV2Choice_add_V3 G u
    let D : Fin n → Bool := fun x => !G.triV2Choice u x
    have hdom := isTwoDom_compl_triV2Choice G u hV3u
    have hcnt := countV_add_compl n (G.triV2Choice u)
    have hle_n' : countV n (G.triV2Choice u) ≤ n := countV_le n _
    have htri := numDistinctTri_le_two_add_V3 G
    change countV n (G.triV2Choice u) + countV n D = n at hcnt
    exact ⟨D, hdom, by omega⟩
/-- Case `|V_3| = 2`. -/
theorem conjecture_of_countV3_two {n : Nat} (G : SGraph n) (h2 : G.countV3 = 2) :
    ∃ D : Fin n → Bool, G.IsTwoDom D ∧ 2 * countV n D + G.numDistinctTri ≤ 2 * n := by
  have hle_n : 2 ≤ n := by
    have := countV_le n (V3 G); change G.countV3 ≤ n at this; omega
  rcases Nat.lt_or_ge G.numDistinctTri 3 with hlt | hge
  · obtain ⟨D, hdom, hle⟩ := two_gamma2_le_two_n_sub_V3 G
    exact ⟨D, hdom, by omega⟩
  · have hex : ∃ u : Fin n, 2 ≤ G.triCount u := by
      let p : Fin n → Bool := fun v => decide (2 ≤ G.triCount v)
      cases hfind : (List.finRange n).find? p with
      | some u => exact ⟨u, decide_eq_true_eq.mp (List.find?_some (p := p) hfind)⟩
      | none =>
        exfalso
        have hall : ∀ v : Fin n, G.triCount v ≤ 1 := by
          intro v
          have hnone := List.find?_eq_none.mp hfind v (List.mem_finRange v)
          have hf : p v = false := by cases h : p v <;> simp_all
          dsimp [p] at hf
          have := decide_eq_false_iff_not.mp hf; omega
        have hle2 := numDistinctTri_le_two_of_all_le_one G hall
        omega
    obtain ⟨u, hu2⟩ := hex
    have hV3u : G.V3 u = true := by
      unfold V3; rw [decide_eq_true_eq]
      rcases Nat.lt_or_ge (G.deg u) 3 with hlt' | hge'
      · have := triCount_le_one_of_deg_le_two G u (by omega); omega
      · exact hge'
    have h0_in := triCountInV3_eq_zero_of_countV3_le_two G u hV3u (by omega)
    have hpick := triCount_le_triV2Choice_add_V3 G u
    let D : Fin n → Bool := fun x => !G.triV2Choice u x
    have hdom := isTwoDom_compl_triV2Choice G u hV3u
    have hcnt := countV_add_compl n (G.triV2Choice u)
    have hle_n' : countV n (G.triV2Choice u) ≤ n := countV_le n _
    have htri := numDistinctTri_le_two_add_V3 G
    change countV n (G.triV2Choice u) + countV n D = n at hcnt
    exact ⟨D, hdom, by omega⟩
/-- Case `|V_3| = 3`. -/
theorem conjecture_of_countV3_three {n : Nat} (G : SGraph n) (h3 : G.countV3 = 3) :
    ∃ D : Fin n → Bool, G.IsTwoDom D ∧ 2 * countV n D + G.numDistinctTri ≤ 2 * n := by
  have hle_n : 3 ≤ n := by
    have := countV_le n (V3 G); change G.countV3 ≤ n at this; omega
  rcases Nat.lt_or_ge G.numDistinctTri 5 with hlt | hge
  · obtain ⟨D, hdom, hle⟩ := two_gamma2_le_two_n_sub_V3_odd G (by omega)
    exact ⟨D, hdom, by omega⟩
  · have hex : ∃ u : Fin n, 4 ≤ G.triCount u := by
      let p : Fin n → Bool := fun v => decide (4 ≤ G.triCount v)
      cases hfind : (List.finRange n).find? p with
      | some u => exact ⟨u, decide_eq_true_eq.mp (List.find?_some (p := p) hfind)⟩
      | none =>
        exfalso
        have hall : ∀ v : Fin n, G.triCount v ≤ 1 ∨ G.triCount v = 2 ∨ G.triCount v = 3 := by
          intro v
          have hnone := List.find?_eq_none.mp hfind v (List.mem_finRange v)
          have hf : p v = false := by cases h : p v <;> simp_all
          dsimp [p] at hf
          have := decide_eq_false_iff_not.mp hf; omega
        have hle4 := numDistinctTri_le_four_of_range G 2 3 hall
        omega
    obtain ⟨u, hu4⟩ := hex
    have hV3u : G.V3 u = true := by
      unfold V3; rw [decide_eq_true_eq]
      rcases Nat.lt_or_ge (G.deg u) 3 with hlt' | hge'
      · have := triCount_le_one_of_deg_le_two G u (by omega); omega
      · exact hge'
    have h1_in := triCountInV3_le_one_of_countV3_le_three G u hV3u (by omega)
    have hpick := triCount_le_triV2Choice_add_V3 G u
    let D : Fin n → Bool := fun x => !G.triV2Choice u x
    have hdom := isTwoDom_compl_triV2Choice G u hV3u
    have hcnt := countV_add_compl n (G.triV2Choice u)
    have hle_n' : countV n (G.triV2Choice u) ≤ n := countV_le n _
    have htri := numDistinctTri_le_two_add_V3 G
    change countV n (G.triV2Choice u) + countV n D = n at hcnt
    exact ⟨D, hdom, by omega⟩
/-- Helper: when `|V_3| = 4`, if some `x, y ∈ V_3` are distinct and non-adjacent,
    then every `u ∈ V_3` has `G.triCountInV3 u ≤ 2`. -/
private theorem triCountInV3_le_two_of_nonadj {n : Nat} (G : SGraph n)
    (h4 : G.countV3 = 4) (u x y : Fin n)
    (hu : G.V3 u = true) (hx : G.V3 x = true) (hy : G.V3 y = true)
    (hxy : x ≠ y) (hnon : G.adj x y = false) :
    G.triCountInV3 u ≤ 2 := by
  unfold triCountInV3
  let P : Fin n → Fin n → Bool := fun a b =>
    decide (a.val < b.val) && G.adj u a && G.adj u b && G.adj a b && G.V3 a && G.V3 b
  -- Every pair `(a, b)` with `P a b = true` is a subset of `V_3 \ {u}`, which has size 3.
  -- Since `x, y ∈ V_3` are non-adjacent, `{a, b} ≠ {x, y}` and `{a, b} ≠ {y, x}`.
  -- Also `sumV n (fun a => countV n (P a))` counts ordered pairs `a < b` in `V_3 \ {u}` that are adjacent to `u` and each other.
  -- Prove directly by bounding `sumV n (fun a => countV n (P a))` via `countV` over a 3-element set?
  -- Even simpler: every `(a, b)` with `P a b = true` has `a, b ∈ V_3 \ {u}`.
  -- There are at most 3 vertices in `V_3 \ {u}`: in fact, we can prove by contradiction that
  -- there cannot be 3 distinct pairs `(a1,b1), (a2,b2), (a3,b3)` satisfying `P`,
  -- OR even simpler: split `V_3 \ {u}` into `x, y, z`!
  -- Actually, if there is a 4th vertex `z ∈ V_3` distinct from `u, x, y` (or if `u = x` or `u = y`):
  by_cases hux : u = x
  · have hnon_uy : G.adj u y = false := by rw [hux]; exact hnon
    have hne_uy : u ≠ y := by rw [hux]; exact hxy
    -- leaving at most 2 vertices in `V_3 \ {u, y}` -> at most 1 pair!
    have hle1 : sumV n (fun a => countV n (P a)) ≤ 1 := by
      have huniq : ∀ a1 b1 a2 b2, P a1 b1 = true → P a2 b2 = true → a1 = a2 ∧ b1 = b2 := by
        intro a1 b1 a2 b2 h1 h2
        dsimp [P] at h1 h2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2
        rcases h1 with ⟨⟨⟨⟨⟨hab1, hua1⟩, hub1⟩, _⟩, hV3a1⟩, hV3b1⟩
        rcases h2 with ⟨⟨⟨⟨⟨hab2, hua2⟩, hub2⟩, _⟩, hV3a2⟩, hV3b2⟩
        have hne_ua1 : u ≠ a1 := fun h => by subst h; simp [G.loopless] at hua1
        have hne_ub1 : u ≠ b1 := fun h => by subst h; simp [G.loopless] at hub1
        have hne_ya1 : y ≠ a1 := fun h => by subst h; rw [hua1] at hnon_uy; cases hnon_uy
        have hne_yb1 : y ≠ b1 := fun h => by subst h; rw [hub1] at hnon_uy; cases hnon_uy
        have hne_ab1 : a1 ≠ b1 := fun h => by subst h; omega
        have hmem5 : ∀ w : Fin n, G.V3 w = true → w = u ∨ w = y ∨ w = a1 ∨ w = b1 := by
          intro w hw
          exact Decidable.byContradiction fun hnot => by
            have hwu : u ≠ w := fun h => hnot (Or.inl h.symm)
            have hwy : y ≠ w := fun h => hnot (Or.inr (Or.inl h.symm))
            have hwa : a1 ≠ w := fun h => hnot (Or.inr (Or.inr (Or.inl h.symm)))
            have hwb : b1 ≠ w := fun h => hnot (Or.inr (Or.inr (Or.inr h.symm)))
            have h5 : 5 ≤ G.countV3 := by
              have hsp1 := countV_split n (V3 G) (fun v => v == w)
              have hw1 : countV n (fun v => G.V3 v && (v == w)) = 1 := by
                have heq : (fun v => G.V3 v && (v == w)) = (fun v => v == w) := by
                  funext v; by_cases hv : v = w
                  · subst hv; simp [hw]
                  · simp [beq_false_of_ne hv]
                rw [heq]; exact countV_beq_self' w
              have hsp2 := countV_split n (fun v => G.V3 v && !(v == w)) (fun v => v == y)
              have hy1 : countV n (fun v => G.V3 v && !(v == w) && (v == y)) = 1 := by
                have heq : (fun v => G.V3 v && !(v == w) && (v == y)) = (fun v => v == y) := by
                  funext v; by_cases hv : v = y
                  · subst hv; simp [hy]; exact hwy
                  · simp [beq_false_of_ne hv]
                rw [heq]; exact countV_beq_self' y
              have h3' : 3 ≤ countV n (fun v => G.V3 v && !(v == w) && !(v == y)) :=
                countV_ge_three_of_three (fun v => G.V3 v && !(v == w) && !(v == y))
                  hne_ua1 hne_ub1 hne_ab1
                  (by simp [hu]; exact ⟨hwu, hne_uy⟩)
                  (by simp [hV3a1]; exact ⟨hwa, hne_ya1.symm⟩)
                  (by simp [hV3b1]; exact ⟨hwb, hne_yb1.symm⟩)
              change countV n (V3 G) = 4 at h4
              omega
            omega
        rcases hmem5 a2 hV3a2 with rfl | rfl | rfl | rfl
        · simp [G.loopless] at hua2
        · rw [hnon_uy] at hua2; cases hua2
        · rcases hmem5 b2 hV3b2 with rfl | rfl | rfl | rfl
          · simp [G.loopless] at hub2
          · rw [hnon_uy] at hub2; cases hub2
          · omega
          · exact ⟨rfl, rfl⟩
        · rcases hmem5 b2 hV3b2 with rfl | rfl | rfl | rfl
          · simp [G.loopless] at hub2
          · rw [hnon_uy] at hub2; cases hub2
          · omega
          · omega
      have hrow : ∀ a, countV n (P a) ≤ 1 := by
        intro a; apply countV_le_one_of_unique
        intro b1 b2 hb1 hb2; exact (huniq a b1 a b2 hb1 hb2).2
      have hcol : ∀ a1 a2, 0 < countV n (P a1) → 0 < countV n (P a2) → a1 = a2 := by
        intro a1 a2 h1 h2
        obtain ⟨b1, hb1⟩ := exists_of_countV_pos h1
        obtain ⟨b2, hb2⟩ := exists_of_countV_pos h2
        exact (huniq a1 b1 a2 b2 hb1 hb2).1
      calc sumV n (fun a => countV n (P a))
          ≤ sumV n (fun a => if decide (0 < countV n (P a)) then 1 else 0) := by
            apply sumV_le_sumV; intro a; have hr := hrow a
            cases hpos : decide (0 < countV n (P a))
            · have : ¬(0 < countV n (P a)) := fun hlt => by
                have := decide_eq_true hlt; rw [this] at hpos; cases hpos
              simp; omega
            · simp; omega
        _ = countV n (fun a => decide (0 < countV n (P a))) := sumV_bool_eq_countV n _
        _ ≤ 1 := by
            apply countV_le_one_of_unique; intro a1 a2 h1 h2
            exact hcol a1 a2 (decide_eq_true_eq.mp h1) (decide_eq_true_eq.mp h2)
    change sumV n (fun a => countV n (P a)) ≤ 2; omega
  · by_cases huy : u = y
    · have hnon_ux : G.adj u x = false := by rw [huy, G.symm]; exact hnon
      have hne_ux : u ≠ x := by rw [huy]; exact hxy.symm
      have hle1 : sumV n (fun a => countV n (P a)) ≤ 1 := by
        have huniq : ∀ a1 b1 a2 b2, P a1 b1 = true → P a2 b2 = true → a1 = a2 ∧ b1 = b2 := by
          intro a1 b1 a2 b2 h1 h2
          dsimp [P] at h1 h2
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2
          rcases h1 with ⟨⟨⟨⟨⟨hab1, hua1⟩, hub1⟩, _⟩, hV3a1⟩, hV3b1⟩
          rcases h2 with ⟨⟨⟨⟨⟨hab2, hua2⟩, hub2⟩, _⟩, hV3a2⟩, hV3b2⟩
          have hne_ua1 : u ≠ a1 := fun h => by subst h; simp [G.loopless] at hua1
          have hne_ub1 : u ≠ b1 := fun h => by subst h; simp [G.loopless] at hub1
          have hne_xa1 : x ≠ a1 := fun h => by subst h; rw [hua1] at hnon_ux; cases hnon_ux
          have hne_xb1 : x ≠ b1 := fun h => by subst h; rw [hub1] at hnon_ux; cases hnon_ux
          have hne_ab1 : a1 ≠ b1 := fun h => by subst h; omega
          have hmem5 : ∀ w : Fin n, G.V3 w = true → w = u ∨ w = x ∨ w = a1 ∨ w = b1 := by
            intro w hw
            exact Decidable.byContradiction fun hnot => by
              have hwu : u ≠ w := fun h => hnot (Or.inl h.symm)
              have hwx : x ≠ w := fun h => hnot (Or.inr (Or.inl h.symm))
              have hwa : a1 ≠ w := fun h => hnot (Or.inr (Or.inr (Or.inl h.symm)))
              have hwb : b1 ≠ w := fun h => hnot (Or.inr (Or.inr (Or.inr h.symm)))
              have h5 : 5 ≤ G.countV3 := by
                have hsp1 := countV_split n (V3 G) (fun v => v == w)
                have hw1 : countV n (fun v => G.V3 v && (v == w)) = 1 := by
                  have heq : (fun v => G.V3 v && (v == w)) = (fun v => v == w) := by
                    funext v; by_cases hv : v = w
                    · subst hv; simp [hw]
                    · simp [beq_false_of_ne hv]
                  rw [heq]; exact countV_beq_self' w
                have hsp2 := countV_split n (fun v => G.V3 v && !(v == w)) (fun v => v == x)
                have hx1 : countV n (fun v => G.V3 v && !(v == w) && (v == x)) = 1 := by
                  have heq : (fun v => G.V3 v && !(v == w) && (v == x)) = (fun v => v == x) := by
                    funext v; by_cases hv : v = x
                    · subst hv; simp [hx]; exact hwx
                    · simp [beq_false_of_ne hv]
                  rw [heq]; exact countV_beq_self' x
                have h3' : 3 ≤ countV n (fun v => G.V3 v && !(v == w) && !(v == x)) :=
                  countV_ge_three_of_three (fun v => G.V3 v && !(v == w) && !(v == x))
                    hne_ua1 hne_ub1 hne_ab1
                    (by simp [hu]; exact ⟨hwu, hne_ux⟩)
                    (by simp [hV3a1]; exact ⟨hwa, hne_xa1.symm⟩)
                    (by simp [hV3b1]; exact ⟨hwb, hne_xb1.symm⟩)
                change countV n (V3 G) = 4 at h4
                omega
              omega
          rcases hmem5 a2 hV3a2 with rfl | rfl | rfl | rfl
          · simp [G.loopless] at hua2
          · rw [hnon_ux] at hua2; cases hua2
          · rcases hmem5 b2 hV3b2 with rfl | rfl | rfl | rfl
            · simp [G.loopless] at hub2
            · rw [hnon_ux] at hub2; cases hub2
            · omega
            · exact ⟨rfl, rfl⟩
          · rcases hmem5 b2 hV3b2 with rfl | rfl | rfl | rfl
            · simp [G.loopless] at hub2
            · rw [hnon_ux] at hub2; cases hub2
            · omega
            · omega
        have hrow : ∀ a, countV n (P a) ≤ 1 := by
          intro a; apply countV_le_one_of_unique
          intro b1 b2 hb1 hb2; exact (huniq a b1 a b2 hb1 hb2).2
        have hcol : ∀ a1 a2, 0 < countV n (P a1) → 0 < countV n (P a2) → a1 = a2 := by
          intro a1 a2 h1 h2
          obtain ⟨b1, hb1⟩ := exists_of_countV_pos h1
          obtain ⟨b2, hb2⟩ := exists_of_countV_pos h2
          exact (huniq a1 b1 a2 b2 hb1 hb2).1
        calc sumV n (fun a => countV n (P a))
            ≤ sumV n (fun a => if decide (0 < countV n (P a)) then 1 else 0) := by
              apply sumV_le_sumV; intro a; have hr := hrow a
              cases hpos : decide (0 < countV n (P a))
              · have : ¬(0 < countV n (P a)) := fun hlt => by
                  have := decide_eq_true hlt; rw [this] at hpos; cases hpos
                simp; omega
              · simp; omega
          _ = countV n (fun a => decide (0 < countV n (P a))) := sumV_bool_eq_countV n _
          _ ≤ 1 := by
              apply countV_le_one_of_unique; intro a1 a2 h1 h2
              exact hcol a1 a2 (decide_eq_true_eq.mp h1) (decide_eq_true_eq.mp h2)
      change sumV n (fun a => countV n (P a)) ≤ 2; omega
    · -- `u ≠ x` and `u ≠ y`: every `(a, b)` with `P a b = true` has `a, b ∈ V_3 \ {u}`,
      -- and `{a, b} ≠ {x, y}` and `{a, b} ≠ {y, x}`.
      -- Split `sumV n (fun a => countV n (P a))` into `a = x`, `a = y`, and `a ≠ x ∧ a ≠ y`!
      -- Wait: even simpler! Every `w ∈ V_3 \ {u, x, y}` is unique (if it exists)!
      -- Wait: if there is at most one `z ∈ V_3 \ {u, x, y}`, then every `(a, b)` with `P a b = true`
      -- has `a, b ∈ {x, y, z}` and `{a, b} ≠ {x, y}` (so `a = z ∨ b = z`)!
      -- Hence every `(a, b)` with `P a b = true` has `z ∈ {a, b}`, and the other element is `x` or `y`!
      -- So we can map each `(a, b)` to `other = if a == x || a == y then a else b` ∈ `{x, y}`!
      -- Let's check: if `P a b = true`, can `a` and `b` BOTH be in `{x, y}`?
      -- No! Because `a < b` implies `a ≠ b`, so `{a, b} = {x, y}`, which implies `G.adj a b = G.adj x y = false`, contradicting `G.adj a b = true`!
      -- Therefore, for every `(a, b)` with `P a b = true`, at least one of `a, b` is NOT in `{x, y}` (so it must be the unique 4th vertex `z`), and the other is in `{x, y}` (since there are at most 3 vertices in `V_3 \ {u}`, namely `x, y` and at most one `z`)!
      -- So `sumV n (fun a => countV n (P a)) ≤ 2` by mapping `(a, b)` to the unique element of `{a, b} ∩ {x, y}` (which is injective because the other element is the unique 4th vertex `z`)!
      have huniq_xy : ∀ a1 b1 a2 b2, P a1 b1 = true → P a2 b2 = true →
          (a1 = x ∨ b1 = x) → (a2 = x ∨ b2 = x) → a1 = a2 ∧ b1 = b2 := by
        intro a1 b1 a2 b2 h1 h2 hx1 hx2
        dsimp [P] at h1 h2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2
        rcases h1 with ⟨⟨⟨⟨⟨hab1, hua1⟩, hub1⟩, hab_adj1⟩, hV3a1⟩, hV3b1⟩
        rcases h2 with ⟨⟨⟨⟨⟨hab2, hua2⟩, hub2⟩, hab_adj2⟩, hV3a2⟩, hV3b2⟩
        -- Neither `(a1, b1)` nor `(a2, b2)` can be `{x, y}`
        have hnoy1 : a1 ≠ y ∧ b1 ≠ y := by
          rcases hx1 with h1' | h1'
          · exact ⟨fun h => by rw [h1'] at h; exact hxy h, fun h => by rw [h1', h] at hab_adj1; rw [hnon] at hab_adj1; exact Bool.false_ne_true hab_adj1⟩
          · exact ⟨fun h => by rw [h, h1'] at hab_adj1; rw [G.symm, hnon] at hab_adj1; exact Bool.false_ne_true hab_adj1, fun h => hxy (h1'.symm.trans h)⟩
        have hnoy2 : a2 ≠ y ∧ b2 ≠ y := by
          rcases hx2 with h2' | h2'
          · exact ⟨fun h => by rw [h2'] at h; exact hxy h, fun h => by rw [h2', h] at hab_adj2; rw [hnon] at hab_adj2; exact Bool.false_ne_true hab_adj2⟩
          · exact ⟨fun h => by rw [h, h2'] at hab_adj2; rw [G.symm, hnon] at hab_adj2; exact Bool.false_ne_true hab_adj2, fun h => hxy (h2'.symm.trans h)⟩
        -- Let `z1` be the one of `{a1, b1}` that is `≠ x`, and `z2` be the one of `{a2, b2}` that is `≠ x`.
        -- Both `z1, z2` are in `V_3 \ {u, x, y}`, which has size `4 - 3 = 1`, so `z1 = z2`!
        let z1 := if a1 == x then b1 else a1
        let z2 := if a2 == x then b2 else a2
        have hz1_V3 : G.V3 z1 = true := by dsimp [z1]; cases a1 == x <;> simp [hV3a1, hV3b1]
        have hz2_V3 : G.V3 z2 = true := by dsimp [z2]; cases a2 == x <;> simp [hV3a2, hV3b2]
        have hz1_u : u ≠ z1 := by
          dsimp [z1]; cases hax : a1 == x
          · intro h; subst h; simp [G.loopless] at hua1
          · intro h; subst h; simp [G.loopless] at hub1
        have hz1_x : x ≠ z1 := by
          dsimp [z1]; cases hax : a1 == x
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact fun h => by rw [← h, beq_self_eq_true] at hax; cases hax
          · simp only [↓reduceIte]
            exact fun h => by have h' : a1 = x := beq_iff_eq.mp hax; rw [h', ← h] at hab1; exact Nat.lt_irrefl _ hab1
        have hz1_y : y ≠ z1 := by
          dsimp [z1]; cases a1 == x
          · exact hnoy1.1.symm
          · exact hnoy1.2.symm
        have hz2_u : u ≠ z2 := by
          dsimp [z2]; cases hax : a2 == x
          · intro h; subst h; simp [G.loopless] at hua2
          · intro h; subst h; simp [G.loopless] at hub2
        have hz2_x : x ≠ z2 := by
          dsimp [z2]; cases hax : a2 == x
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact fun h => by rw [← h, beq_self_eq_true] at hax; cases hax
          · simp only [↓reduceIte]
            exact fun h => by have h' : a2 = x := beq_iff_eq.mp hax; rw [h', ← h] at hab2; exact Nat.lt_irrefl _ hab2
        have hz2_y : y ≠ z2 := by
          dsimp [z2]; cases a2 == x
          · exact hnoy2.1.symm
          · exact hnoy2.2.symm
        have hz12 : z1 = z2 := Decidable.byContradiction fun hne => by
          have h5 : 5 ≤ G.countV3 := by
            have hsp1 := countV_split n (V3 G) (fun v => v == z1)
            have hz1_1 : countV n (fun v => G.V3 v && (v == z1)) = 1 := by
              have heq : (fun v => G.V3 v && (v == z1)) = (fun v => v == z1) := by
                funext v; by_cases hv : v = z1
                · subst hv; simp [hz1_V3]
                · simp [beq_false_of_ne hv]
              rw [heq]; exact countV_beq_self' z1
            have hsp2 := countV_split n (fun v => G.V3 v && !(v == z1)) (fun v => v == z2)
            have hz2_1 : countV n (fun v => G.V3 v && !(v == z1) && (v == z2)) = 1 := by
              have heq : (fun v => G.V3 v && !(v == z1) && (v == z2)) = (fun v => v == z2) := by
                funext v; by_cases hv : v = z2
                · subst hv; simp [hz2_V3, beq_false_of_ne (Ne.symm hne)]
                · simp [beq_false_of_ne hv]
              rw [heq]; exact countV_beq_self' z2
            have h3' : 3 ≤ countV n (fun v => G.V3 v && !(v == z1) && !(v == z2)) :=
              countV_ge_three_of_three (fun v => G.V3 v && !(v == z1) && !(v == z2))
                hux huy hxy
                (by simp [hu, beq_false_of_ne hz1_u, beq_false_of_ne hz2_u])
                (by simp [hx, beq_false_of_ne hz1_x, beq_false_of_ne hz2_x])
                (by simp [hy, beq_false_of_ne hz1_y, beq_false_of_ne hz2_y])
            change countV n (V3 G) = 4 at h4
            omega
          omega
        -- Now `{a1, b1} = {x, z1} = {x, z2} = {a2, b2}` and `a1 < b1`, `a2 < b2`
        dsimp [z1, z2] at hz12
        rcases hx1 with h1' | h1' <;> rcases hx2 with h2' | h2'
        · rw [h1', h2'] at hz12; simp at hz12; exact ⟨h1'.trans h2'.symm, hz12⟩
        · have hne_a2x : a2 ≠ x := fun h => by rw [h, ← h2'] at hab2; exact Nat.lt_irrefl _ hab2
          rw [h1', beq_false_of_ne hne_a2x] at hz12; simp at hz12
          rw [h1', ← h2', hz12] at hab1; exact absurd (Nat.lt_trans hab1 hab2) (Nat.lt_irrefl _)
        · have hne_a1x : a1 ≠ x := fun h => by rw [h, ← h1'] at hab1; exact Nat.lt_irrefl _ hab1
          rw [h2', beq_false_of_ne hne_a1x] at hz12; simp at hz12
          rw [h2', ← h1', ← hz12] at hab2; exact absurd (Nat.lt_trans hab1 hab2) (Nat.lt_irrefl _)
        · have hne_a1x : a1 ≠ x := fun h => by rw [h, ← h1'] at hab1; exact Nat.lt_irrefl _ hab1
          have hne_a2x : a2 ≠ x := fun h => by rw [h, ← h2'] at hab2; exact Nat.lt_irrefl _ hab2
          rw [beq_false_of_ne hne_a1x, beq_false_of_ne hne_a2x] at hz12; simp at hz12
          exact ⟨hz12, h1'.trans h2'.symm⟩
      -- Symmetrically, at most 1 pair contains `y`, and every pair contains `x` or `y`!
      have huniq_y : ∀ a1 b1 a2 b2, P a1 b1 = true → P a2 b2 = true →
          (a1 = y ∨ b1 = y) → (a2 = y ∨ b2 = y) → a1 = a2 ∧ b1 = b2 := by
        intro a1 b1 a2 b2 h1 h2 hy1 hy2
        dsimp [P] at h1 h2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2
        rcases h1 with ⟨⟨⟨⟨⟨hab1, hua1⟩, hub1⟩, hab_adj1⟩, hV3a1⟩, hV3b1⟩
        rcases h2 with ⟨⟨⟨⟨⟨hab2, hua2⟩, hub2⟩, hab_adj2⟩, hV3a2⟩, hV3b2⟩
        have hnox1 : a1 ≠ x ∧ b1 ≠ x := by
          rcases hy1 with h1' | h1'
          · exact ⟨fun h => hxy (h.symm.trans h1'), fun h => by rw [h1', h] at hab_adj1; rw [G.symm, hnon] at hab_adj1; exact Bool.false_ne_true hab_adj1⟩
          · exact ⟨fun h => by rw [h, h1'] at hab_adj1; rw [hnon] at hab_adj1; exact Bool.false_ne_true hab_adj1, fun h => hxy (h.symm.trans h1')⟩
        have hnox2 : a2 ≠ x ∧ b2 ≠ x := by
          rcases hy2 with h2' | h2'
          · exact ⟨fun h => hxy (h.symm.trans h2'), fun h => by rw [h2', h] at hab_adj2; rw [G.symm, hnon] at hab_adj2; exact Bool.false_ne_true hab_adj2⟩
          · exact ⟨fun h => by rw [h, h2'] at hab_adj2; rw [hnon] at hab_adj2; exact Bool.false_ne_true hab_adj2, fun h => hxy (h.symm.trans h2')⟩
        let z1 := if a1 == y then b1 else a1
        let z2 := if a2 == y then b2 else a2
        have hz1_V3 : G.V3 z1 = true := by dsimp [z1]; cases a1 == y <;> simp [hV3a1, hV3b1]
        have hz2_V3 : G.V3 z2 = true := by dsimp [z2]; cases a2 == y <;> simp [hV3a2, hV3b2]
        have hz1_u : u ≠ z1 := by
          dsimp [z1]; cases hay : a1 == y
          · intro h; subst h; simp [G.loopless] at hua1
          · intro h; subst h; simp [G.loopless] at hub1
        have hz1_x : x ≠ z1 := by
          dsimp [z1]; cases a1 == y
          · exact hnox1.1.symm
          · exact hnox1.2.symm
        have hz1_y : y ≠ z1 := by
          dsimp [z1]; cases hay : a1 == y
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact fun h => by rw [← h, beq_self_eq_true] at hay; cases hay
          · simp only [↓reduceIte]
            exact fun h => by have h' : a1 = y := beq_iff_eq.mp hay; rw [h', ← h] at hab1; exact Nat.lt_irrefl _ hab1
        have hz2_u : u ≠ z2 := by
          dsimp [z2]; cases hay : a2 == y
          · intro h; subst h; simp [G.loopless] at hua2
          · intro h; subst h; simp [G.loopless] at hub2
        have hz2_x : x ≠ z2 := by
          dsimp [z2]; cases a2 == y
          · exact hnox2.1.symm
          · exact hnox2.2.symm
        have hz2_y : y ≠ z2 := by
          dsimp [z2]; cases hay : a2 == y
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact fun h => by rw [← h, beq_self_eq_true] at hay; cases hay
          · simp only [↓reduceIte]
            exact fun h => by have h' : a2 = y := beq_iff_eq.mp hay; rw [h', ← h] at hab2; exact Nat.lt_irrefl _ hab2
        have hz12 : z1 = z2 := Decidable.byContradiction fun hne => by
          have h5 : 5 ≤ G.countV3 := by
            have hsp1 := countV_split n (V3 G) (fun v => v == z1)
            have hz1_1 : countV n (fun v => G.V3 v && (v == z1)) = 1 := by
              have heq : (fun v => G.V3 v && (v == z1)) = (fun v => v == z1) := by
                funext v; by_cases hv : v = z1
                · subst hv; simp [hz1_V3]
                · simp [beq_false_of_ne hv]
              rw [heq]; exact countV_beq_self' z1
            have hsp2 := countV_split n (fun v => G.V3 v && !(v == z1)) (fun v => v == z2)
            have hz2_1 : countV n (fun v => G.V3 v && !(v == z1) && (v == z2)) = 1 := by
              have heq : (fun v => G.V3 v && !(v == z1) && (v == z2)) = (fun v => v == z2) := by
                funext v; by_cases hv : v = z2
                · subst hv; simp [hz2_V3, beq_false_of_ne (Ne.symm hne)]
                · simp [beq_false_of_ne hv]
              rw [heq]; exact countV_beq_self' z2
            have h3' : 3 ≤ countV n (fun v => G.V3 v && !(v == z1) && !(v == z2)) :=
              countV_ge_three_of_three (fun v => G.V3 v && !(v == z1) && !(v == z2))
                hux huy hxy
                (by simp [hu, beq_false_of_ne hz1_u, beq_false_of_ne hz2_u])
                (by simp [hx, beq_false_of_ne hz1_x, beq_false_of_ne hz2_x])
                (by simp [hy, beq_false_of_ne hz1_y, beq_false_of_ne hz2_y])
            change countV n (V3 G) = 4 at h4
            omega
          omega
        dsimp [z1, z2] at hz12
        rcases hy1 with h1' | h1' <;> rcases hy2 with h2' | h2'
        · rw [h1', h2'] at hz12; simp at hz12; exact ⟨h1'.trans h2'.symm, hz12⟩
        · have hne_a2y : a2 ≠ y := fun h => by rw [h, ← h2'] at hab2; exact Nat.lt_irrefl _ hab2
          rw [h1', beq_false_of_ne hne_a2y] at hz12; simp at hz12
          rw [h1', ← h2', hz12] at hab1; exact absurd (Nat.lt_trans hab1 hab2) (Nat.lt_irrefl _)
        · have hne_a1y : a1 ≠ y := fun h => by rw [h, ← h1'] at hab1; exact Nat.lt_irrefl _ hab1
          rw [h2', beq_false_of_ne hne_a1y] at hz12; simp at hz12
          rw [h2', ← h1', ← hz12] at hab2; exact absurd (Nat.lt_trans hab1 hab2) (Nat.lt_irrefl _)
        · have hne_a1y : a1 ≠ y := fun h => by rw [h, ← h1'] at hab1; exact Nat.lt_irrefl _ hab1
          have hne_a2y : a2 ≠ y := fun h => by rw [h, ← h2'] at hab2; exact Nat.lt_irrefl _ hab2
          rw [beq_false_of_ne hne_a1y, beq_false_of_ne hne_a2y] at hz12; simp at hz12
          exact ⟨hz12, h1'.trans h2'.symm⟩
      have hcov : ∀ a b, P a b = true → (a = x ∨ b = x) ∨ (a = y ∨ b = y) := by
        intro a b hab
        dsimp [P] at hab
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hab
        rcases hab with ⟨⟨⟨⟨⟨hlt, hua⟩, hub⟩, _⟩, hV3a⟩, hV3b⟩
        have hne_ua : u ≠ a := fun h => by subst h; simp [G.loopless] at hua
        have hne_ub : u ≠ b := fun h => by subst h; simp [G.loopless] at hub
        have hne_ab : a ≠ b := fun h => by subst h; omega
        exact Decidable.byContradiction fun hnot => by
          have hax : x ≠ a := fun h => hnot (Or.inl (Or.inl h.symm))
          have hbx : x ≠ b := fun h => hnot (Or.inl (Or.inr h.symm))
          have hay : y ≠ a := fun h => hnot (Or.inr (Or.inl h.symm))
          have hby : y ≠ b := fun h => hnot (Or.inr (Or.inr h.symm))
          have h5 : 5 ≤ G.countV3 := by
            have hsp1 := countV_split n (V3 G) (fun v => v == a)
            have ha1 : countV n (fun v => G.V3 v && (v == a)) = 1 := by
              have heq : (fun v => G.V3 v && (v == a)) = (fun v => v == a) := by
                funext v; by_cases hv : v = a
                · subst hv; simp [hV3a]
                · simp [beq_false_of_ne hv]
              rw [heq]; exact countV_beq_self' a
            have hsp2 := countV_split n (fun v => G.V3 v && !(v == a)) (fun v => v == b)
            have hb1 : countV n (fun v => G.V3 v && !(v == a) && (v == b)) = 1 := by
              have heq : (fun v => G.V3 v && !(v == a) && (v == b)) = (fun v => v == b) := by
                funext v; by_cases hv : v = b
                · subst hv; simp [hV3b, beq_false_of_ne hne_ab.symm]
                · simp [beq_false_of_ne hv]
              rw [heq]; exact countV_beq_self' b
            have h3' : 3 ≤ countV n (fun v => G.V3 v && !(v == a) && !(v == b)) :=
              countV_ge_three_of_three (fun v => G.V3 v && !(v == a) && !(v == b))
                hux huy hxy
                (by simp [hu, beq_false_of_ne hne_ua, beq_false_of_ne hne_ub])
                (by simp [hx, beq_false_of_ne hax, beq_false_of_ne hbx])
                (by simp [hy, beq_false_of_ne hay, beq_false_of_ne hby])
            change countV n (V3 G) = 4 at h4
            omega
          omega
      let Px : Fin n → Fin n → Bool := fun a b => P a b && ((a == x) || (b == x))
      let Py : Fin n → Fin n → Bool := fun a b => P a b && ((a == y) || (b == y))
      have hsplit_xy : sumV n (fun a => countV n (P a)) ≤
          sumV n (fun a => countV n (Px a)) + sumV n (fun a => countV n (Py a)) := by
        rw [← sumV_add_split']
        apply sumV_le_sumV
        intro a
        rw [countV_split n (P a) (fun b => (a == x) || (b == x))]
        have h1 : countV n (fun b => P a b && ((a == x) || (b == x))) = countV n (Px a) := rfl
        have h2 : countV n (fun b => P a b && !((a == x) || (b == x))) ≤ countV n (Py a) := by
          apply countV_mono
          intro b hb
          simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hb
          rcases hcov a b hb.1 with (rfl | rfl) | (rfl | rfl)
          · exact absurd rfl hb.2.1
          · exact absurd rfl hb.2.2
          · simp [Py, hb.1]
          · simp [Py, hb.1]
        omega
      have hle_Px : sumV n (fun a => countV n (Px a)) ≤ 1 := by
        have hrow : ∀ a, countV n (Px a) ≤ 1 := by
          intro a; apply countV_le_one_of_unique
          intro b1 b2 hb1 hb2
          dsimp [Px] at hb1 hb2
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hb1 hb2
          exact (huniq_xy a b1 a b2 hb1.1 hb2.1 hb1.2 hb2.2).2
        have hcol : ∀ a1 a2, 0 < countV n (Px a1) → 0 < countV n (Px a2) → a1 = a2 := by
          intro a1 a2 h1 h2
          obtain ⟨b1, hb1⟩ := exists_of_countV_pos h1
          obtain ⟨b2, hb2⟩ := exists_of_countV_pos h2
          dsimp [Px] at hb1 hb2
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hb1 hb2
          exact (huniq_xy a1 b1 a2 b2 hb1.1 hb2.1 hb1.2 hb2.2).1
        calc sumV n (fun a => countV n (Px a))
            ≤ sumV n (fun a => if decide (0 < countV n (Px a)) then 1 else 0) := by
              apply sumV_le_sumV; intro a; have hr := hrow a
              cases hpos : decide (0 < countV n (Px a))
              · have : ¬(0 < countV n (Px a)) := fun hlt => by
                  have := decide_eq_true hlt; rw [this] at hpos; cases hpos
                simp; omega
              · simp; omega
          _ = countV n (fun a => decide (0 < countV n (Px a))) := sumV_bool_eq_countV n _
          _ ≤ 1 := by
              apply countV_le_one_of_unique; intro a1 a2 h1 h2
              exact hcol a1 a2 (decide_eq_true_eq.mp h1) (decide_eq_true_eq.mp h2)
      have hle_Py : sumV n (fun a => countV n (Py a)) ≤ 1 := by
        have hrow : ∀ a, countV n (Py a) ≤ 1 := by
          intro a; apply countV_le_one_of_unique
          intro b1 b2 hb1 hb2
          dsimp [Py] at hb1 hb2
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hb1 hb2
          exact (huniq_y a b1 a b2 hb1.1 hb2.1 hb1.2 hb2.2).2
        have hcol : ∀ a1 a2, 0 < countV n (Py a1) → 0 < countV n (Py a2) → a1 = a2 := by
          intro a1 a2 h1 h2
          obtain ⟨b1, hb1⟩ := exists_of_countV_pos h1
          obtain ⟨b2, hb2⟩ := exists_of_countV_pos h2
          dsimp [Py] at hb1 hb2
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hb1 hb2
          exact (huniq_y a1 b1 a2 b2 hb1.1 hb2.1 hb1.2 hb2.2).1
        calc sumV n (fun a => countV n (Py a))
            ≤ sumV n (fun a => if decide (0 < countV n (Py a)) then 1 else 0) := by
              apply sumV_le_sumV; intro a; have hr := hrow a
              cases hpos : decide (0 < countV n (Py a))
              · have : ¬(0 < countV n (Py a)) := fun hlt => by
                  have := decide_eq_true hlt; rw [this] at hpos; cases hpos
                simp; omega
              · simp; omega
          _ = countV n (fun a => decide (0 < countV n (Py a))) := sumV_bool_eq_countV n _
          _ ≤ 1 := by
              apply countV_le_one_of_unique; intro a1 a2 h1 h2
              exact hcol a1 a2 (decide_eq_true_eq.mp h1) (decide_eq_true_eq.mp h2)
      change sumV n (fun a => countV n (P a)) ≤ 2; omega
/-- Helper: when `|V_3| = 4` and `G[V_3]` is `K_4`, every `u ∈ V_3` has `3 ≤ G.triCount u ≤ 3 + countV n (G.triV2Choice u)`. -/
private theorem triCount_ge_three_of_k4 {n : Nat} (G : SGraph n)
    (h4 : G.countV3 = 4)
    (hk4 : ∀ x y : Fin n, G.V3 x = true → G.V3 y = true → x ≠ y → G.adj x y = true)
    (u : Fin n) (hu : G.V3 u = true) :
    3 ≤ G.triCount u ∧ G.triCountInV3 u ≤ 3 := by
  -- Find the 3 other vertices in V_3: actually we can get `countV n (fun v => G.V3 v && !(v == u)) = 3`.
  -- Using `List.filter (fun v => G.V3 v && !(v == u)) (List.finRange n)` has length 3,
  -- or simpler: pick `x, y, z` via `List.find?`!
  have hcnt3 : countV n (fun v => G.V3 v && !(v == u)) = 3 := by
    have hsp := countV_split n (V3 G) (fun v => v == u)
    have hu1 : countV n (fun v => G.V3 v && (v == u)) = 1 := by
      have heq : (fun v => G.V3 v && (v == u)) = (fun v => v == u) := by
        funext v; by_cases hv : v = u
        · subst hv; simp [hu]
        · simp [beq_false_of_ne hv]
      rw [heq]; exact countV_beq_self' u
    change countV n (V3 G) = 4 at h4
    omega
  -- Extract 3 distinct vertices `x, y, z` from `List.filter`
  let L := (List.finRange n).filter (fun v => G.V3 v && !(v == u))
  have hlen : L.length = 3 := by
    dsimp [L]; rw [list_length_filter_eq_countP]; exact hcnt3
  have hnd : L.Nodup := (List.nodup_finRange n).filter _
  rcases hL : L with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, ws⟩⟩⟩⟩
  · exfalso; simp [hL] at hlen
  · exfalso; simp [hL] at hlen
  · exfalso; simp [hL] at hlen
  ·
    have hmem_x : x ∈ L := by rw [hL]; simp
    have hmem_y : y ∈ L := by rw [hL]; simp
    have hmem_z : z ∈ L := by rw [hL]; simp
    have hpx : G.V3 x = true ∧ x ≠ u := by
      have := (List.mem_filter.mp hmem_x).2
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at this; exact this
    have hpy : G.V3 y = true ∧ y ≠ u := by
      have := (List.mem_filter.mp hmem_y).2
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at this; exact this
    have hpz : G.V3 z = true ∧ z ≠ u := by
      have := (List.mem_filter.mp hmem_z).2
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at this; exact this
    have hnd' : x ≠ y ∧ x ≠ z ∧ y ≠ z := by
      rw [hL] at hnd
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
        and_true] at hnd
      exact ⟨hnd.1.1, hnd.1.2, hnd.2.1⟩
    -- Now `x, y, z` are distinct vertices in `V_3 \ {u}`, and all 4 of `u, x, y, z` are pairwise adjacent!
    -- For `triCount u ≥ 3`: the 3 triangles `{u, x, y}`, `{u, x, z}`, `{u, y, z}` have `min, max` ordered pairs.
    -- Even simpler: show `3 ≤ G.triCountInV3 u` AND `G.triCountInV3 u ≤ 3`, and `G.triCountInV3 u ≤ G.triCount u`!
    have hle_tri : G.triCountInV3 u ≤ G.triCount u := by
      unfold triCountInV3 triCount
      apply sumV_le_sumV; intro a; apply countV_mono; intro b hb
      simp only [Bool.and_eq_true] at hb ⊢; exact hb.1.1
    -- For `3 ≤ G.triCountInV3 u` and `G.triCountInV3 u ≤ 3`:
    -- Notice every `(a, b)` with `a.val < b.val` and `a, b ∈ {x, y, z}` satisfies the predicate of `triCountInV3`!
    -- Wait: let `P a b` be the predicate of `triCountInV3`:
    let P : Fin n → Fin n → Bool := fun a b =>
      decide (a.val < b.val) && G.adj u a && G.adj u b && G.adj a b && G.V3 a && G.V3 b
    have hP_iff : ∀ a b : Fin n, P a b = true ↔
        (a.val < b.val ∧ (a = x ∨ a = y ∨ a = z) ∧ (b = x ∨ b = y ∨ b = z)) := by
      intro a b
      constructor
      · intro hP
        dsimp [P] at hP
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hP
        rcases hP with ⟨⟨⟨⟨⟨hab, hua⟩, hub⟩, _⟩, hV3a⟩, hV3b⟩
        have ha_mem : a ∈ L := List.mem_filter.mpr ⟨List.mem_finRange a, by
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne]
          exact ⟨hV3a, fun h => by subst h; simp [G.loopless] at hua⟩⟩
        have hb_mem : b ∈ L := List.mem_filter.mpr ⟨List.mem_finRange b, by
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne]
          exact ⟨hV3b, fun h => by subst h; simp [G.loopless] at hub⟩⟩
        rw [hL] at ha_mem hb_mem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha_mem hb_mem
        exact ⟨hab, ha_mem, hb_mem⟩
      · rintro ⟨hab, ha, hb⟩
        have hV3a : G.V3 a = true := by rcases ha with rfl | rfl | rfl <;> simp [hpx.1, hpy.1, hpz.1]
        have hV3b : G.V3 b = true := by rcases hb with rfl | rfl | rfl <;> simp [hpx.1, hpy.1, hpz.1]
        have hau : u ≠ a := by rcases ha with rfl | rfl | rfl <;> simp [hpx.2.symm, hpy.2.symm, hpz.2.symm]
        have hbu : u ≠ b := by rcases hb with rfl | rfl | rfl <;> simp [hpx.2.symm, hpy.2.symm, hpz.2.symm]
        have hne_ab : a ≠ b := fun h => by subst h; omega
        dsimp [P]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨⟨⟨⟨hab, hk4 u a hu hV3a hau⟩, hk4 u b hu hV3b hbu⟩, hk4 a b hV3a hV3b hne_ab⟩, hV3a⟩, hV3b⟩
    -- Now compute `sumV n (fun a => countV n (P a)) = 3`!
    -- We split `sumV n (fun a => countV n (P a))` over `a = x`, `a = y`, `a = z`, and others:
    have hsum_eq : G.triCountInV3 u = countV n (P x) + countV n (P y) + countV n (P z) := by
      unfold triCountInV3
      change sumV n (fun a => countV n (P a)) = _
      have hother : ∀ a, a ≠ x → a ≠ y → a ≠ z → countV n (P a) = 0 := by
        intro a h1 h2 h3
        unfold countV; rw [List.countP_eq_zero]; intro b _ hb
        have := (hP_iff a b).mp hb; rcases this.2.1 with rfl | rfl | rfl <;> contradiction
      -- Rewrite `sumV n f` as `f x + f y + f z` via `sumV_split` / `sumV_single'`
      have hf : (fun a => countV n (P a)) =
          (fun a => (if a = x then countV n (P x) else 0) +
                    ((if a = y then countV n (P y) else 0) +
                     (if a = z then countV n (P z) else 0))) := by
        funext a
        by_cases hax : a = x
        · subst hax; simp [hnd'.1, hnd'.2.1]
        · by_cases hay : a = y
          · subst hay; simp [hnd'.1.symm, hnd'.2.2]
          · by_cases haz : a = z
            · subst haz; simp [hnd'.2.1.symm, hnd'.2.2.symm]
            · simp [hax, hay, haz, hother a hax hay haz]
      rw [hf, sumV_add_split', sumV_add_split', sumV_single', sumV_single', sumV_single']
      omega
    -- And compute `countV n (P x) + countV n (P y) + countV n (P z) = 3`!
    have hcount_pair : ∀ (a b : Fin n),
        (if P a b then 1 else 0) + (if P b a then 1 else 0) =
        (if (a = x ∨ a = y ∨ a = z) ∧ (b = x ∨ b = y ∨ b = z) ∧ a ≠ b then 1 else 0) := by
      intro a b
      by_cases h1 : (a = x ∨ a = y ∨ a = z) ∧ (b = x ∨ b = y ∨ b = z) ∧ a ≠ b
      · have hlt_or : a.val < b.val ∨ b.val < a.val := by
          have : a.val ≠ b.val := fun hv => h1.2.2 (Fin.ext hv)
          omega
        rcases hlt_or with hlt | hlt
        · have hp1 : P a b = true := (hP_iff a b).mpr ⟨hlt, h1.1, h1.2.1⟩
          have hp2 : P b a = false := by
            cases h : P b a
            · rfl
            · have := (hP_iff b a).mp h; omega
          simp [hp1, hp2, h1]
        · have hp2 : P b a = true := (hP_iff b a).mpr ⟨hlt, h1.2.1, h1.1⟩
          have hp1 : P a b = false := by
            cases h : P a b
            · rfl
            · have := (hP_iff a b).mp h; omega
          simp [hp1, hp2, h1]
      · have hp1 : P a b = false := by
          cases h : P a b
          · rfl
          · have := (hP_iff a b).mp h
            exact absurd ⟨this.2.1, this.2.2, fun heq => by subst heq; omega⟩ h1
        have hp2 : P b a = false := by
          cases h : P b a
          · rfl
          · have := (hP_iff b a).mp h
            exact absurd ⟨this.2.2, this.2.1, fun heq => by subst heq; omega⟩ h1
        simp [hp1, hp2, h1]
    have hP_sum3 : countV n (P x) + countV n (P y) + countV n (P z) = 3 := by
      -- Express each `countV n (P a)` via `sumV n`, and note `P x y + P y x = 1`, `P x z + P z x = 1`, `P y z + P z y = 1`!
      have hcx : countV n (P x) = (if P x y then 1 else 0) + (if P x z then 1 else 0) := by
        rw [← sumV_bool_eq_countV]
        have hf : (fun b => if P x b = true then 1 else 0) =
            (fun b => (if b = y then (if P x y then 1 else 0) else 0) +
                      (if b = z then (if P x z then 1 else 0) else 0)) := by
          funext b
          by_cases hby : b = y
          · subst hby; simp [hnd'.2.2]
          · by_cases hbz : b = z
            · subst hbz; simp [hnd'.2.2.symm]
            · have hp : P x b = false := by
                cases h : P x b
                · rfl
                · have := (hP_iff x b).mp h
                  rcases this.2.2 with rfl | rfl | rfl
                  · omega
                  · contradiction
                  · contradiction
              simp [hby, hbz, hp]
        rw [hf, sumV_add_split', sumV_single', sumV_single']
      have hcy : countV n (P y) = (if P y x then 1 else 0) + (if P y z then 1 else 0) := by
        rw [← sumV_bool_eq_countV]
        have hf : (fun b => if P y b = true then 1 else 0) =
            (fun b => (if b = x then (if P y x then 1 else 0) else 0) +
                      (if b = z then (if P y z then 1 else 0) else 0)) := by
          funext b
          by_cases hbx : b = x
          · subst hbx; simp [hnd'.2.1]
          · by_cases hbz : b = z
            · subst hbz; simp [hnd'.2.1.symm]
            · have hp : P y b = false := by
                cases h : P y b
                · rfl
                · have := (hP_iff y b).mp h
                  rcases this.2.2 with rfl | rfl | rfl
                  · contradiction
                  · omega
                  · contradiction
              simp [hbx, hbz, hp]
        rw [hf, sumV_add_split', sumV_single', sumV_single']
      have hcz : countV n (P z) = (if P z x then 1 else 0) + (if P z y then 1 else 0) := by
        rw [← sumV_bool_eq_countV]
        have hf : (fun b => if P z b = true then 1 else 0) =
            (fun b => (if b = x then (if P z x then 1 else 0) else 0) +
                      (if b = y then (if P z y then 1 else 0) else 0)) := by
          funext b
          by_cases hbx : b = x
          · subst hbx; simp [hnd'.1]
          · by_cases hby : b = y
            · subst hby; simp [hnd'.1.symm]
            · have hp : P z b = false := by
                cases h : P z b
                · rfl
                · have := (hP_iff z b).mp h
                  rcases this.2.2 with rfl | rfl | rfl
                  · contradiction
                  · contradiction
                  · omega
              simp [hbx, hby, hp]
        rw [hf, sumV_add_split', sumV_single', sumV_single']
      have hxy_1 := hcount_pair x y
      have hxz_1 := hcount_pair x z
      have hyz_1 := hcount_pair y z
      simp [hnd'.1, hnd'.2.1, hnd'.2.2] at hxy_1 hxz_1 hyz_1
      omega
    omega
  · exfalso; simp [hL] at hlen
/-- Case `|V_3| = 4`. -/
theorem conjecture_of_countV3_four {n : Nat} (G : SGraph n) (h4 : G.countV3 = 4) :
    ∃ D : Fin n → Bool, G.IsTwoDom D ∧ 2 * countV n D + G.numDistinctTri ≤ 2 * n := by
  have hle_n : 4 ≤ n := by
    have := countV_le n (V3 G); change G.countV3 ≤ n at this; omega
  let pDeg2 : Fin n → Bool := fun u => G.V3 u && decide (2 ≤ countV n (G.deg2Neighbors u))
  cases hfind : (List.finRange n).find? pDeg2 with
  | some u =>
    have hu := List.find?_some (p := pDeg2) hfind
    dsimp [pDeg2] at hu
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hu
    exact conjecture_of_deg2Neighbors_ge_two_even G u hu.1 (by omega) hu.2
  | none =>
    have hV2_le1 : ∀ u : Fin n, G.V3 u = true → countV n (G.triV2Choice u) ≤ 1 := by
      intro u hu
      have hnone := List.find?_eq_none.mp hfind u (List.mem_finRange u)
      have hf : pDeg2 u = false := by cases h : pDeg2 u <;> simp_all
      dsimp [pDeg2] at hf
      rw [hu, Bool.true_and] at hf
      have hle1 : countV n (G.deg2Neighbors u) ≤ 1 := by
        have := decide_eq_false_iff_not.mp hf; omega
      have hmono := triV2Choice_le_deg2Neighbors G u
      omega
    let pNonAdj : Fin n → Bool := fun x =>
      G.V3 x && (List.finRange n).any (fun y => G.V3 y && !(x == y) && !G.adj x y)
    cases hfind2 : (List.finRange n).find? pNonAdj with
    | some x =>
      have hx := List.find?_some (p := pNonAdj) hfind2
      dsimp [pNonAdj] at hx
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, beq_eq_false_iff_ne] at hx
      rcases hx with ⟨hV3x, ⟨y, _, ⟨⟨hV3y, hxy⟩, hnon⟩⟩⟩
      have hall : ∀ v : Fin n, G.triCount v ≤ 1 ∨ G.triCount v = 2 ∨ G.triCount v = 3 := by
        intro v
        cases hV3v : G.V3 v
        · unfold V3 at hV3v
          have hdeg : G.deg v ≤ 2 := by
            have := decide_eq_false_iff_not.mp hV3v; omega
          exact Or.inl (triCount_le_one_of_deg_le_two G v hdeg)
        · have hpick := triCount_le_triV2Choice_add_V3 G v
          have hv2 := hV2_le1 v hV3v
          have hv3 := triCountInV3_le_two_of_nonadj G h4 v x y hV3v hV3x hV3y hxy hnon
          have hle3 : G.triCount v ≤ 3 := by omega
          omega
      have htri4 := numDistinctTri_le_four_of_range G 2 3 hall
      obtain ⟨D, hdom, hle⟩ := two_gamma2_le_two_n_sub_V3 G
      exact ⟨D, hdom, by omega⟩
    | none =>
      have hk4 : ∀ x y : Fin n, G.V3 x = true → G.V3 y = true → x ≠ y → G.adj x y = true := by
        intro x y hx hy hxy
        have hnone := List.find?_eq_none.mp hfind2 x (List.mem_finRange x)
        have hf : pNonAdj x = false := by cases h : pNonAdj x <;> simp_all
        dsimp [pNonAdj] at hf
        rw [hx, Bool.true_and] at hf
        cases hadj : G.adj x y
        · exfalso
          have hany : (List.finRange n).any (fun z => G.V3 z && !(x == z) && !G.adj x z) = true := by
            rw [List.any_eq_true]
            refine ⟨y, List.mem_finRange y, ?_⟩
            simp [hy, beq_false_of_ne hxy, hadj]
          rw [hany] at hf; cases hf
        · rfl
      have hall : ∀ v : Fin n, G.triCount v ≤ 1 ∨ G.triCount v = 3 ∨ G.triCount v = 4 := by
        intro v
        cases hV3v : G.V3 v
        · unfold V3 at hV3v
          have hdeg : G.deg v ≤ 2 := by
            have := decide_eq_false_iff_not.mp hV3v; omega
          exact Or.inl (triCount_le_one_of_deg_le_two G v hdeg)
        · have hpick := triCount_le_triV2Choice_add_V3 G v
          have hv2 := hV2_le1 v hV3v
          have hk4v := triCount_ge_three_of_k4 G h4 hk4 v hV3v
          have h34 : 3 ≤ G.triCount v ∧ G.triCount v ≤ 4 := by omega
          omega
      have htri4 := numDistinctTri_le_four_of_range G 3 4 hall
      obtain ⟨D, hdom, hle⟩ := two_gamma2_le_two_n_sub_V3 G
      exact ⟨D, hdom, by omega⟩
/-- Theorem 5: Unconditional closure of Conjecture 384b for all connected graphs
    on `n > 2` vertices with `|V_3| ≤ 4`. -/
theorem conjecture_of_countV3_le_four {n : Nat} (G : SGraph n) (hn : 2 < n)
    (hconn : G.Connected) (h4 : G.countV3 ≤ 4) :
    ∃ D : Fin n → Bool, G.IsTwoDom D ∧ 2 * countV n D + G.numDistinctTri ≤ 2 * n := by
  rcases Nat.lt_or_ge G.countV3 1 with h0 | h1
  · exact conjecture_of_countV3_zero G hn hconn (by omega)
  · rcases Nat.lt_or_ge G.countV3 2 with h1' | h2
    · exact conjecture_of_countV3_one G (by omega)
    · rcases Nat.lt_or_ge G.countV3 3 with h2' | h3
      · exact conjecture_of_countV3_two G (by omega)
      · rcases Nat.lt_or_ge G.countV3 4 with h3' | h4'
        · exact conjecture_of_countV3_three G (by omega)
        · exact conjecture_of_countV3_four G (by omega)
end SGraph
end Conjecture384b