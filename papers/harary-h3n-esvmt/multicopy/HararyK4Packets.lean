import Std.Tactic

namespace Wang2025
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

def ep : List Bool := (List.replicate 6 [false,true,true,false,false]).flatten
def vp : List Bool := (List.replicate 4 [true,true,false,false,false]).flatten

def cls (c : Fin 5) : Bool := c.val < 2

def es (c : Fin 5) (e : Fin 6) : Fin 30 := match c.val,e.val with
 | 0, 0 => 1
 | 0, 1 => 12
 | 0, 2 => 21
 | 0, 3 => 22
 | 0, 4 => 17
 | 0, 5 => 11
 | 1, 0 => 2
 | 1, 1 => 6
 | 1, 2 => 27
 | 1, 3 => 26
 | 1, 4 => 16
 | 1, 5 => 7
 | 2, 0 => 0
 | 2, 1 => 13
 | 2, 2 => 23
 | 2, 3 => 19
 | 2, 4 => 18
 | 2, 5 => 10
 | 3, 0 => 3
 | 3, 1 => 14
 | 3, 2 => 29
 | 3, 3 => 25
 | 3, 4 => 15
 | 3, 5 => 8
 | 4, 0 => 4
 | 4, 1 => 9
 | 4, 2 => 28
 | 4, 3 => 24
 | 4, 4 => 20
 | 4, 5 => 5
 | _, _ => 0
def vs (c : Fin 5) (v : Fin 4) : Fin 20 := match c.val,v.val with
 | 0, 0 => 0
 | 0, 1 => 6
 | 0, 2 => 11
 | 0, 3 => 15
 | 1, 0 => 1
 | 1, 1 => 10
 | 1, 2 => 5
 | 1, 3 => 16
 | 2, 0 => 2
 | 2, 1 => 3
 | 2, 2 => 8
 | 2, 3 => 17
 | 3, 0 => 12
 | 3, 1 => 9
 | 3, 2 => 13
 | 3, 3 => 18
 | 4, 0 => 7
 | 4, 1 => 14
 | 4, 2 => 4
 | 4, 3 => 19
 | _, _ => 0
def inc (v : Fin 4) (j : Fin 3) : Fin 6 := match v.val,j.val with
 | 0, 0 => 0
 | 0, 1 => 1
 | 0, 2 => 2
 | 1, 0 => 0
 | 1, 1 => 3
 | 1, 2 => 4
 | 2, 0 => 1
 | 2, 1 => 3
 | 2, 2 => 5
 | 3, 0 => 2
 | 3, 1 => 4
 | 3, 2 => 5
 | _, _ => 0

def rev (e : Fin 6) : Bool := e.val == 2 || e.val == 3

def pre : List Bool → Nat → Bool → Nat
 | [], _, _ => 0
 | _ :: _, 0, _ => 0
 | b :: bs, k+1, a => (if b == a then 1 else 0) + pre bs k a

def width (p q : Nat) (b : Bool) := if b then p else q
def next (w : List Bool) (k : Nat) : Bool := w[k]?.getD true
def base (p q : Nat) (w : List Bool) (k : Nat) := pre w k true * p + pre w k false * q

theorem slot_class_e : ∀ c e, next ep (es c e).val = cls c := by decide
theorem slot_class_v : ∀ c v, next vp (vs c v).val = cls c := by decide
theorem slot_surj_e : ∀ k : Fin 30, ∃ c e, es c e = k := by decide
theorem slot_surj_v : ∀ k : Fin 20, ∃ c v, vs c v = k := by decide
theorem slot_inj_e : ∀ c d e f, es c e = es d f → c = d ∧ e = f := by decide
theorem slot_inj_v : ∀ c d v u, vs c v = vs d u → c = d ∧ v = u := by decide

theorem reversed_pair : ∀ v : Fin 4,
    (!rev (inc v 0) && !rev (inc v 1) && rev (inc v 2)) ||
    (!rev (inc v 0) && rev (inc v 1) && !rev (inc v 2)) ||
    (rev (inc v 0) && !rev (inc v 1) && !rev (inc v 2)) := by decide

def edgeCoeff (c : Fin 5) (v : Fin 4) (a : Bool) :=
  pre ep (es c (inc v 0)).val a + pre ep (es c (inc v 1)).val a +
  pre ep (es c (inc v 2)).val a + (if cls c == a then 1 else 0)

theorem certificate_p : ∀ c v, edgeCoeff c v true = 14 + pre vp (vs c v).val true :=
  by decide
theorem certificate_q : ∀ c v, edgeCoeff c v false = 21 + pre vp (vs c v).val false :=
  by decide

def off (n h : Nat) (e : Fin 6) : Nat := if rev e then n-1-h else h

theorem off_lt {n h : Nat} (hh : h < n) (e : Fin 6) : off n h e < n := by
  unfold off
  split <;> omega

theorem off_injective {n h j : Nat} (hh : h < n) (hj : j < n) (e : Fin 6)
    (he : off n h e = off n j e) : h = j := by
  unfold off at he
  split at he <;> omega

theorem off_surj {n j : Nat} (hj : j < n) (e : Fin 6) :
    ∃ h < n, off n h e = j := by
  cases hrev : rev e with
  | false => exact ⟨j,hj,by simp [off,hrev]⟩
  | true => exact ⟨n-1-j,by omega,by simp [off,hrev]; omega⟩

theorem off_sum {n h : Nat} (hh : h < n) (v : Fin 4) :
  off n h (inc v 0) + off n h (inc v 1) + off n h (inc v 2) + 1 = n + h := by
  have hv := reversed_pair v
  cases e0 : rev (inc v 0) <;> cases e1 : rev (inc v 1) <;> cases e2 : rev (inc v 2) <;>
    simp_all [off] <;> omega

def total (p q : Nat) (w : List Bool) := pre w w.length true * p + pre w w.length false * q

@[simp] theorem total_nil (p q : Nat) : total p q [] = 0 := by simp [total,pre]
@[simp] theorem total_cons (p q : Nat) (b : Bool) (bs : List Bool) :
    total p q (b::bs) = width p q b + total p q bs := by
  cases b <;> simp [total,pre,width,Nat.add_mul,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

@[simp] theorem base_zero (p q : Nat) (b : Bool) (bs : List Bool) :
  base p q (b::bs) 0 = 0 := by simp [base,pre]
@[simp] theorem base_succ (p q : Nat) (b : Bool) (bs : List Bool) (k : Nat) :
    base p q (b::bs) (k+1) = width p q b + base p q bs k := by
  cases b <;> simp [base,pre,width,Nat.add_mul,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

@[simp] theorem next_zero (b : Bool) (bs : List Bool) : next (b::bs) 0 = b := rfl
@[simp] theorem next_succ (b : Bool) (bs : List Bool) (k : Nat) :
  next (b::bs) (k+1) = next bs k := rfl

theorem packet_lt (p q : Nat) (w : List Bool) {k h : Nat} (hk : k < w.length)
    (hh : h < width p q (next w k)) : base p q w k + h < total p q w := by
  induction w generalizing k with
  | nil => simp at hk
  | cons b bs ih =>
    cases k with
    | zero => simp at hh ⊢; omega
    | succ k =>
      have h' : k < bs.length := by simp at hk; omega
      have hh' : h < width p q (next bs k) := by simpa using hh
      have hi := ih h' hh'
      simp
      omega

theorem packet_surj (p q : Nat) (w : List Bool) {x : Nat} (hx : x < total p q w) :
    ∃ k < w.length, ∃ h < width p q (next w k), base p q w k + h = x := by
  induction w generalizing x with
  | nil => simp at hx
  | cons b bs ih =>
    by_cases hlt : x < width p q b
    · exact ⟨0,by simp,x,by simpa using hlt,by simp⟩
    · have hx' : x - width p q b < total p q bs := by simp at hx; omega
      obtain ⟨k,hk,h,hh,hx''⟩ := ih hx'
      refine ⟨k+1,by simp; omega,h,by simpa using hh,?_⟩
      simp
      omega

theorem packet_inj (p q : Nat) (w : List Bool) {k l h j : Nat}
    (hk : k < w.length) (hl : l < w.length) (hh : h < width p q (next w k))
    (hj : j < width p q (next w l)) (he : base p q w k + h = base p q w l + j) :
    k=l ∧ h=j := by
  induction w generalizing k l with
  | nil => simp at hk
  | cons b bs ih =>
    cases k <;> cases l
    · simp at he ⊢; omega
    · simp at hh he; omega
    · simp at hj he; omega
    · rename_i k l
      simp at hk hl hh hj he ⊢
      exact ih (by omega) (by omega) hh hj (by omega)

theorem ep_len : ep.length = 30 := by decide
theorem vp_len : vp.length = 20 := by decide
theorem ep_total (p q : Nat) : total p q ep = 6*(2*p+3*q) := by
  change 12*p+18*q = 6*(2*p+3*q)
  omega
theorem vp_total (p q : Nat) : total p q vp = 4*(2*p+3*q) := by
  change 8*p+12*q = 4*(2*p+3*q)
  omega

structure Place (p q : Nat) where
  c : Fin 5
  h : Nat
  ok : h < width p q (cls c)

def edgeZero (p q : Nat) (x : Place p q × Fin 6) :=
  base p q ep (es x.1.c x.2).val + off (width p q (cls x.1.c)) x.1.h x.2
def vertexZero (p q : Nat) (x : Place p q × Fin 4) :=
  base p q vp (vs x.1.c x.2).val + x.1.h

theorem edge_bound (p q : Nat) (x : Place p q × Fin 6) : edgeZero p q x < 6*(2*p+3*q) := by
  have h := packet_lt p q ep (k := (es x.1.c x.2).val) (by rw [ep_len]; exact (es x.1.c x.2).isLt)
    (by rw [slot_class_e]; exact off_lt x.1.ok x.2)
  rw [ep_total] at h
  exact h

theorem vertex_bound (p q : Nat) (x : Place p q × Fin 4) : vertexZero p q x < 4*(2*p+3*q) := by
  have h := packet_lt p q vp (k := (vs x.1.c x.2).val) (by rw [vp_len]; exact (vs x.1.c x.2).isLt)
    (by rw [slot_class_v]; exact x.1.ok)
  rw [vp_total] at h
  exact h

theorem edge_surjective (p q x : Nat) (hx : x < 6*(2*p+3*q)) :
    ∃ y, edgeZero p q y = x := by
  rw [←ep_total] at hx
  obtain ⟨k,hk,j,hj,he⟩ := packet_surj p q ep hx
  have hk' : k < 30 := by rwa [ep_len] at hk
  obtain ⟨c,e,hh⟩ := slot_surj_e ⟨k,hk'⟩
  have hh' : (es c e).val = k := congrArg Fin.val hh
  have hj' : j < width p q (cls c) := by rw [←slot_class_e c e,hh']; exact hj
  obtain ⟨h,hh0,hh1⟩ := off_surj hj' e
  refine ⟨(⟨c,h,hh0⟩,e),?_⟩
  simpa [edgeZero,hh',hh1] using he

theorem vertex_surjective (p q x : Nat) (hx : x < 4*(2*p+3*q)) :
    ∃ y, vertexZero p q y = x := by
  rw [←vp_total] at hx
  obtain ⟨k,hk,j,hj,he⟩ := packet_surj p q vp hx
  have hk' : k < 20 := by rwa [vp_len] at hk
  obtain ⟨c,v,hh⟩ := slot_surj_v ⟨k,hk'⟩
  have hh' : (vs c v).val = k := congrArg Fin.val hh
  have hj' : j < width p q (cls c) := by rw [←slot_class_v c v,hh']; exact hj
  exact ⟨(⟨c,j,hj'⟩,v),by simpa [vertexZero,hh'] using he⟩

theorem edge_injective (p q : Nat) (x y : Place p q × Fin 6)
    (he : edgeZero p q x = edgeZero p q y) : x = y := by
  obtain ⟨⟨a,i,hi⟩,e⟩ := x
  obtain ⟨⟨b,j,hj⟩,f⟩ := y
  have H := packet_inj p q ep
    (k := (es a e).val) (l := (es b f).val)
    (h := off (width p q (cls a)) i e) (j := off (width p q (cls b)) j f)
    (by rw [ep_len]; exact (es a e).isLt) (by rw [ep_len]; exact (es b f).isLt)
    (by rw [slot_class_e]; exact off_lt hi _) (by rw [slot_class_e]; exact off_lt hj _) he
  obtain ⟨rfl,rfl⟩ := slot_inj_e a b e f (Fin.eq_of_val_eq H.1)
  have hh := off_injective hi hj e H.2
  subst j
  rfl

theorem vertex_injective (p q : Nat) (x y : Place p q × Fin 4)
    (he : vertexZero p q x = vertexZero p q y) : x = y := by
  obtain ⟨⟨a,i,hi⟩,e⟩ := x
  obtain ⟨⟨b,j,hj⟩,f⟩ := y
  have H := packet_inj p q vp
    (k := (vs a e).val) (l := (vs b f).val) (h := i) (j := j)
    (by rw [vp_len]; exact (vs a e).isLt) (by rw [vp_len]; exact (vs b f).isLt)
    (by rw [slot_class_v]; exact hi) (by rw [slot_class_v]; exact hj) he
  obtain ⟨rfl,rfl⟩ := slot_inj_v a b e f (Fin.eq_of_val_eq H.1)
  obtain rfl := H.2
  rfl

def edgeLabel (p q : Nat) (x : Place p q × Fin 6) := edgeZero p q x + 1
def vertexLabel (p q : Nat) (x : Place p q × Fin 4) := 10*(2*p+3*q)-vertexZero p q x

theorem incidence (p q : Nat) (x : Place p q) (v : Fin 4) :
    edgeLabel p q (x,inc v 0) + edgeLabel p q (x,inc v 1) + edgeLabel p q (x,inc v 2)
       = 7*(2*p+3*q)+2 + vertexZero p q (x,v) := by
  have hn := off_sum x.ok v
  have hp := congrArg (fun n => n*p) (certificate_p x.c v)
  have hq := congrArg (fun n => n*q) (certificate_q x.c v)
  cases hb : cls x.c <;>
    simp [edgeCoeff,hb,Nat.add_mul,Nat.add_assoc,width] at hp hq hn <;>
    simp [edgeLabel,edgeZero,vertexZero,base,hb,width] <;> omega

theorem constant (p q : Nat) (x : Place p q) (v : Fin 4) :
    vertexLabel p q (x,v) + edgeLabel p q (x,inc v 0) + edgeLabel p q (x,inc v 1) +
    edgeLabel p q (x,inc v 2) = 17*(2*p+3*q)+2 := by
  have hi := incidence p q x v
  have hv := vertex_bound p q (x,v)
  unfold vertexLabel
  omega

theorem split_count (t : Nat) (ht : 2 ≤ t) : ∃ p q : Nat, t = 2*p+3*q := by
  by_cases h : t % 2 = 0
  · exact ⟨t/2,0,by omega⟩
  · exact ⟨(t-3)/2,1,by omega⟩

#print axioms slot_surj_e
#print axioms certificate_p
#print axioms edge_injective
#print axioms vertex_surjective
#print axioms constant
#print axioms split_count

def cp : List Bool := [true,true,false,false,false]
theorem cp_cls : ∀ c : Fin 5, next cp c.val = cls c := by decide
theorem cp_total (p q : Nat) : total p q cp = 2*p+3*q := by rfl
def compId (p q : Nat) (x : Place p q) := base p q cp x.c.val + x.h

theorem comp_bound (p q : Nat) (x : Place p q) : compId p q x < 2*p+3*q := by
  have h := packet_lt p q cp (k := x.c.val) (h := x.h) x.c.isLt
    (by rw [cp_cls]; exact x.ok)
  rw [cp_total] at h
  exact h
theorem comp_surj (p q i : Nat) (hi : i < 2*p+3*q) : ∃ x, compId p q x = i := by
  rw [←cp_total] at hi
  obtain ⟨k,hk,j,hj,hEq⟩ := packet_surj p q cp hi
  let c : Fin 5 := ⟨k,hk⟩
  have hj' : j < width p q (cls c) := by rw [←cp_cls]; exact hj
  exact ⟨⟨c,j,hj'⟩,hEq⟩
theorem comp_inj (p q : Nat) (x y : Place p q) (he : compId p q x = compId p q y) : x = y := by
  obtain ⟨a,i,hi⟩ := x
  obtain ⟨b,j,hj⟩ := y
  have h := packet_inj p q cp a.isLt b.isLt (by rw [cp_cls]; exact hi)
    (by rw [cp_cls]; exact hj) he
  have hab := Fin.eq_of_val_eq (n := 5) h.1
  subst b
  obtain rfl := h.2
  rfl

noncomputable def placeAt (p q : Nat) (i : Fin (2*p+3*q)) : Place p q :=
  Classical.choose (comp_surj p q i.val i.isLt)
theorem placeAt_id (p q : Nat) (i : Fin (2*p+3*q)) : compId p q (placeAt p q i) = i.val :=
  Classical.choose_spec (comp_surj p q i.val i.isLt)
theorem placeAt_inj (p q : Nat) (i j : Fin (2*p+3*q)) (h : placeAt p q i = placeAt p q j) :
    i = j := by
  apply Fin.eq_of_val_eq
  rw [←placeAt_id p q i, ←placeAt_id p q j,h]
theorem placeAt_surj (p q : Nat) (x : Place p q) : ∃ i, placeAt p q i = x := by
  refine ⟨⟨compId p q x,comp_bound p q x⟩,?_⟩
  apply comp_inj p q
  exact placeAt_id p q ⟨compId p q x,comp_bound p q x⟩

/-- K4 edges are 01,02,03,12,13,23; inc lists the three at each vertex.
    Edges and vertices are each indexed by one of the t disjoint components. -/
structure ESuperK4 (t : Nat) where
  edge : Fin t × Fin 6 → Nat
  vertex : Fin t × Fin 4 → Nat
  edge_inj : ∀ x y, edge x = edge y → x = y
  vertex_inj : ∀ x y, vertex x = vertex y → x = y
  edge_range : ∀ n, (∃ x, edge x = n) ↔ 1 ≤ n ∧ n ≤ 6*t
  vertex_range : ∀ n, (∃ x, vertex x = n) ↔ 6*t+1 ≤ n ∧ n ≤ 10*t
  magic : ∀ c v, vertex (c,v) + edge (c,inc v 0) + edge (c,inc v 1) + edge (c,inc v 2) = 17*t+2

noncomputable def packLabeling (p q : Nat) : ESuperK4 (2*p+3*q) where
  edge x := edgeLabel p q (placeAt p q x.1,x.2)
  vertex x := vertexLabel p q (placeAt p q x.1,x.2)
  edge_inj x y he := by
    have h := edge_injective p q (placeAt p q x.1,x.2) (placeAt p q y.1,y.2) (Nat.add_right_cancel he)
    exact Prod.ext (placeAt_inj p q x.1 y.1 (congrArg Prod.fst h)) (congrArg (fun z : Place p q × Fin 6 => z.2) h)
  vertex_inj x y he := by
    have hx := vertex_bound p q (placeAt p q x.1,x.2)
    have hy := vertex_bound p q (placeAt p q y.1,y.2)
    change 10*(2*p+3*q) - vertexZero p q (placeAt p q x.1,x.2) =
      10*(2*p+3*q) - vertexZero p q (placeAt p q y.1,y.2) at he
    have hh : vertexZero p q (placeAt p q x.1,x.2) = vertexZero p q (placeAt p q y.1,y.2) := by omega
    have HH := vertex_injective p q _ _ hh
    exact Prod.ext (placeAt_inj p q x.1 y.1 (congrArg Prod.fst HH)) (congrArg (fun z : Place p q × Fin 4 => z.2) HH)
  edge_range n := by
    constructor
    · rintro ⟨x,hx⟩
      have h := edge_bound p q (placeAt p q x.1,x.2)
      unfold edgeLabel at hx
      omega
    · intro hn
      obtain ⟨⟨x,e⟩,h⟩ := edge_surjective p q (n-1) (by omega)
      obtain ⟨i,hi⟩ := placeAt_surj p q x
      refine ⟨(i,e),?_⟩
      rw [hi]
      change edgeZero p q (x,e) + 1 = n
      omega
  vertex_range n := by
    constructor
    · rintro ⟨x,hx⟩
      have h := vertex_bound p q (placeAt p q x.1,x.2)
      unfold vertexLabel at hx
      omega
    · intro hn
      obtain ⟨⟨x,v⟩,h⟩ := vertex_surjective p q (10*(2*p+3*q)-n) (by omega)
      obtain ⟨i,hi⟩ := placeAt_surj p q x
      refine ⟨(i,v),?_⟩
      rw [hi]
      change 10*(2*p+3*q) - vertexZero p q (x,v) = n
      omega
  magic c v := constant p q (placeAt p q c) v

/-- Wang (2025), Conjecture 2: every t-fold disjoint union of K4, t≥2. -/
theorem wang_conjecture_2 (t : Nat) (ht : 2 ≤ t) : Nonempty (ESuperK4 t) := by
  obtain ⟨p,q,rfl⟩ := split_count t ht
  exact ⟨packLabeling p q⟩


def endpoints (e : Fin 6) : Fin 4 × Fin 4 :=
  match e.val with
  | 0 => (0,1) | 1 => (0,2) | 2 => (0,3)
  | 3 => (1,2) | 4 => (1,3) | _ => (2,3)

theorem incidence_exact : ∀ v e,
  (v = (endpoints e).1 ∨ v = (endpoints e).2) ↔ ∃ j, inc v j = e := by decide
theorem incidences_distinct : ∀ v j k, inc v j = inc v k → j = k := by decide
theorem endpoints_cover : ∀ a b : Fin 4, a < b ↔ ∃ e, endpoints e = (a,b) := by decide
theorem endpoints_injective : ∀ e f, endpoints e = endpoints f → e = f := by decide

#print axioms incidence_exact

#print axioms wang_conjecture_2

end Wang2025

