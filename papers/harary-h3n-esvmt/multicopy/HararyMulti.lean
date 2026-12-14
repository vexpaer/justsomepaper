import HararyESVM.Construction
import HararyK4Packets

namespace HararyESVM

structure MultiESuper (m t : Nat) (hm : 1 ≤ m) where
  edge : Fin t × Edge m → Nat
  vertex : Fin t × Fin (4*m) → Nat
  edge_inj : ∀ x y, edge x = edge y → x = y
  vertex_inj : ∀ x y, vertex x = vertex y → x = y
  edge_bounds : ∀ e, 1 ≤ edge e ∧ edge e ≤ 6*m*t
  vertex_bounds : ∀ v, 6*m*t+1 ≤ vertex v ∧ vertex v ≤ 10*m*t
  magic : ∀ c v, vertex (c,v) + edgeSum m hm (fun e => edge (c,e)) v = 17*m*t+2

def reversed {m : Nat} : Edge m → Bool
  | .rim i => i.val % 2 == 1
  | .rung _ => false

def seq {m t : Nat} (i : Fin t) (e : Edge m) : Nat :=
  if reversed e then t-1-i.val else i.val
theorem seq_lt {m t : Nat} (i : Fin t) (e : Edge m) : seq i e < t := by
  have h := i.isLt
  unfold seq
  split <;> omega
theorem seq_inj {m t : Nat} (i j : Fin t) (e : Edge m) (h : seq i e = seq j e) : i=j := by
  have hi := i.isLt
  have hj := j.isLt
  apply Fin.eq_of_val_eq
  unfold seq at h
  split at h <;> omega

def eLab (m t : Nat) (x : Fin t × Edge m) : Nat :=
  (fE_constr m x.2 - 1)*t + seq x.1 x.2 + 1

def vLab (m t : Nat) (x : Fin t × Fin (4*m)) : Nat :=
  10*m*t - ((S_closed m x.2.val - (7*m+2))*t + x.1.val)

def prevIndex (m : Nat) (hm : 1 ≤ m) (v : Fin (4*m)) : Fin (4*m) :=
  ⟨(v.val+4*m-1)%(4*m),Nat.mod_lt _ (by omega)⟩
def rungIndex (m : Nat) (hm : 1 ≤ m) (v : Fin (4*m)) : Fin (2*m) :=
  ⟨v.val%(2*m),Nat.mod_lt _ (by omega)⟩

theorem opposite_parity (m : Nat) (hm : 1 ≤ m) (v : Fin (4*m)) :
    (prevIndex m hm v).val % 2 + v.val % 2 = 1 := by
  change ((v.val+4*m-1)%(4*m))%2 + v.val%2 = 1
  rw [Nat.mod_mod_of_dvd _ (show 2 ∣ 4*m from ⟨2*m,by omega⟩)]
  omega

theorem seq_sum (m t : Nat) (hm : 1 ≤ m) (c : Fin t) (v : Fin (4*m)) :
    seq c (.rim (prevIndex m hm v)) + seq c (.rim v) + seq c (.rung (rungIndex m hm v)) + 1 =
      t + c.val := by
  have h := opposite_parity m hm v
  have ht := c.isLt
  by_cases hv : v.val % 2 = 1
  · have hprev : (prevIndex m hm v).val % 2 = 0 := by omega
    simp [seq,reversed,hv,hprev]
    omega
  · have hprev : (prevIndex m hm v).val % 2 = 1 := by omega
    simp [seq,reversed,hv,hprev]
    omega

theorem eLab_weight (m t : Nat) (hm : 2 ≤ m) (c : Fin t) (v : Fin (4*m)) :
    edgeSum m (by omega) (fun e => eLab m t (c,e)) v =
      7*m*t + 2 + ((S_closed m v.val - (7*m+2))*t + c.val) := by
  let e0 : Edge m := .rim (prevIndex m (by omega) v)
  let e1 : Edge m := .rim v
  let e2 : Edge m := .rung (rungIndex m (by omega) v)
  have h0 := fE_constr_bounds m hm e0
  have h1 := fE_constr_bounds m hm e1
  have h2 := fE_constr_bounds m hm e2
  have hs := S_closed_bounds m hm v.val v.isLt
  have hS := edgeSum_eq m hm v
  change fE_constr m e0 + fE_constr m e1 + fE_constr m e2 = S_closed m v.val at hS
  have hR : (fE_constr m e0-1)+(fE_constr m e1-1)+(fE_constr m e2-1)+1 =
      7*m+(S_closed m v.val-(7*m+2)) := by omega
  have hRt := congrArg (fun n : Nat => n*t) hR
  simp only [Nat.add_mul,Nat.one_mul] at hRt
  have hh := seq_sum m t (by omega) c v
  change seq c e0 + seq c e1 + seq c e2 + 1 = t+c.val at hh
  change (fE_constr m e0-1)*t+seq c e0+1+( (fE_constr m e1-1)*t+seq c e1+1)+
    ((fE_constr m e2-1)*t+seq c e2+1) = _
  omega

def positiveMulti (m t : Nat) (hm : 2 ≤ m) : MultiESuper m t (by omega) where
  edge := eLab m t
  vertex := vLab m t
  edge_inj x y h := by
    obtain ⟨i,e⟩ := x
    obtain ⟨j,f⟩ := y
    have ht : 0 < t := by have hi := i.isLt; omega
    have hv : t*(fE_constr m e-1)+seq i e = t*(fE_constr m f-1)+seq j f := by
      simpa [eLab,Nat.mul_comm] using h
    have hd := congrArg (fun n => n/t) hv
    rw [Nat.mul_add_div ht,Nat.mul_add_div ht,Nat.div_eq_of_lt (seq_lt i e),
      Nat.div_eq_of_lt (seq_lt j f)] at hd
    have he := fE_constr_bounds m hm e
    have hf := fE_constr_bounds m hm f
    have hef := fE_constr_inj m hm e f (by omega)
    subst f
    have hij := seq_inj i j e (by omega)
    obtain rfl := hij
    rfl
  vertex_inj x y h := by
    obtain ⟨i,v⟩ := x
    obtain ⟨j,w⟩ := y
    have hi := i.isLt
    have hj := j.isLt
    have hv := S_closed_bounds m hm v.val v.isLt
    have hw := S_closed_bounds m hm w.val w.isLt
    have hv' : (S_closed m v.val-(7*m+2))*t ≤ (4*m-1)*t := Nat.mul_le_mul_right _ (by omega)
    have hw' : (S_closed m w.val-(7*m+2))*t ≤ (4*m-1)*t := Nat.mul_le_mul_right _ (by omega)
    have ht4 : t ≤ 4*m*t := by simpa using Nat.mul_le_mul_right t (show 1≤4*m by omega)
    have h4 : (4*m-1)*t = 4*m*t-t := by rw [Nat.mul_sub_right_distrib,Nat.one_mul]
    have h10 : 10*m*t = 6*m*t+4*m*t := by
      rw [show 10*m=6*m+4*m by omega,Nat.add_mul]
    have hd : t*(S_closed m v.val-(7*m+2))+i.val =
        t*(S_closed m w.val-(7*m+2))+j.val := by
      change 10*m*t-((S_closed m v.val-(7*m+2))*t+i.val) =
        10*m*t-((S_closed m w.val-(7*m+2))*t+j.val) at h
      rw [Nat.mul_comm t (S_closed m v.val-(7*m+2)),
        Nat.mul_comm t (S_closed m w.val-(7*m+2))]
      omega
    have he := congrArg (fun n => n/t) hd
    rw [Nat.mul_add_div (by omega),Nat.mul_add_div (by omega),
        Nat.div_eq_of_lt hi,Nat.div_eq_of_lt hj] at he
    have hvw := S_closed_inj m hm v w (by omega)
    subst w
    have hij : i=j := Fin.eq_of_val_eq (by omega)
    subst j
    rfl
  edge_bounds x := by
    have he := fE_constr_bounds m hm x.2
    have h0 := seq_lt x.1 x.2
    have h1 : (fE_constr m x.2-1)*t ≤ (6*m-1)*t := Nat.mul_le_mul_right _ (by omega)
    have ht6 : t ≤ 6*m*t := by simpa using Nat.mul_le_mul_right t (show 1≤6*m by omega)
    have h2 : (6*m-1)*t = 6*m*t-t := by rw [Nat.mul_sub_right_distrib,Nat.one_mul]
    unfold eLab
    omega
  vertex_bounds x := by
    have h0 := x.1.isLt
    have hv := S_closed_bounds m hm x.2.val x.2.isLt
    have h1 : (S_closed m x.2.val-(7*m+2))*t ≤ (4*m-1)*t := Nat.mul_le_mul_right _ (by omega)
    have ht4 : t ≤ 4*m*t := by simpa using Nat.mul_le_mul_right t (show 1≤4*m by omega)
    have h2 : (4*m-1)*t = 4*m*t-t := by rw [Nat.mul_sub_right_distrib,Nat.one_mul]
    have h3 : 10*m*t=6*m*t+4*m*t := by rw [show 10*m=6*m+4*m by omega,Nat.add_mul]
    unfold vLab
    omega
  magic c v := by
    have hh := eLab_weight m t hm c v
    have h0 := c.isLt
    have hv := S_closed_bounds m hm v.val v.isLt
    have h1 : (S_closed m v.val-(7*m+2))*t ≤ (4*m-1)*t := Nat.mul_le_mul_right _ (by omega)
    have ht4 : t ≤ 4*m*t := by simpa using Nat.mul_le_mul_right t (show 1≤4*m by omega)
    have h2 : (4*m-1)*t = 4*m*t-t := by rw [Nat.mul_sub_right_distrib,Nat.one_mul]
    have h3 : 10*m*t=6*m*t+4*m*t := by rw [show 10*m=6*m+4*m by omega,Nat.add_mul]
    have h4 : 17*m*t=10*m*t+7*m*t := by rw [show 17*m=10*m+7*m by omega,Nat.add_mul]
    change vLab m t (c,v) + edgeSum m (by omega) (fun e => eLab m t (c,e)) v = _
    change 10*m*t-((S_closed m v.val-(7*m+2))*t+c.val) + edgeSum m (by omega) (fun e => eLab m t (c,e)) v = _
    omega

def map4 : Edge 1 → Fin 6
  | .rim i => match i.val with | 0 => 0 | 1 => 3 | 2 => 5 | _ => 2
  | .rung i => if i.val = 0 then 1 else 4

def unmap4 (e : Fin 6) : Edge 1 :=
  match e.val with
  | 0 => .rim 0 | 1 => .rung 0 | 2 => .rim 3
  | 3 => .rim 1 | 4 => .rung 1 | _ => .rim 2

theorem map4_left (e : Edge 1) : unmap4 (map4 e) = e := by
  cases e with
  | rim i =>
    obtain ⟨v,h⟩ := i
    have h' : v=0 ∨ v=1 ∨ v=2 ∨ v=3 := by omega
    rcases h' with rfl|rfl|rfl|rfl <;> rfl
  | rung i =>
    obtain ⟨v,h⟩ := i
    have h' : v=0 ∨ v=1 := by omega
    rcases h' with rfl|rfl <;> rfl

theorem bridge4 (f : Fin 6 → Nat) (v : Fin 4) :
    edgeSum 1 (by decide) (fun e => f (map4 e)) v =
    f (Wang2025.inc v 0)+f (Wang2025.inc v 1)+f (Wang2025.inc v 2) := by
  obtain ⟨i,hi⟩ := v
  have hh : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases hh with rfl|rfl|rfl|rfl <;>
    (first | rfl | (change _; simp [edgeSum,map4,Wang2025.inc,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm]))

def fourMulti (t : Nat) (L : Wang2025.ESuperK4 t) : MultiESuper 1 t (by decide) where
  edge x := L.edge (x.1,map4 x.2)
  vertex := L.vertex
  edge_inj x y h := by
    have H := L.edge_inj (x.1,map4 x.2) (y.1,map4 y.2) h
    obtain ⟨hc,he⟩ := Prod.mk.inj H
    exact Prod.ext hc (by simpa [map4_left] using congrArg unmap4 he)
  vertex_inj := L.vertex_inj
  edge_bounds x := by
    simpa using (L.edge_range _).mp ⟨(x.1,map4 x.2),rfl⟩
  vertex_bounds x := by simpa using (L.vertex_range _).mp ⟨x,rfl⟩
  magic c v := by
    change L.vertex (c,v) + edgeSum 1 (by decide) (fun e => L.edge (c,map4 e)) v = _
    rw [bridge4 (fun e => L.edge (c,e)) v]
    simpa [Nat.add_assoc] using L.magic c v

/-- All m≥1 and all t≥2. Specializes to Wang (2025), Conjecture 1
    at m=2k+1, i.e. n = 8k+4, including k=0. -/
theorem wang_harary_all (m t : Nat) (hm : 1 ≤ m) (ht : 2 ≤ t) :
    Nonempty (MultiESuper m t hm) := by
  by_cases h : m=1
  · subst m
    obtain ⟨L⟩ := Wang2025.wang_conjecture_2 t ht
    exact ⟨fourMulti t L⟩
  · exact ⟨positiveMulti m t (by omega)⟩

theorem wang_conjecture_1 (k t : Nat) (ht : 2 ≤ t) :
    Nonempty (MultiESuper (2*k+1) t (by omega)) :=
  wang_harary_all (2*k+1) t (by omega) ht

#print axioms bridge4
#print axioms wang_harary_all
#print axioms wang_conjecture_1
end HararyESVM

