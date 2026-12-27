/-
MO513798/GridJordan.lean
Discrete Jordan / Intersection-Number-Mod-2 Theorem on the integer grid:
any closed walk on 2Z x 2Z and any closed walk on (2Z+1) x (2Z+1) cross an even number of times.
Pure Lean 4.36.0 (zero Mathlib, autoImplicit = false).
-/

import MO513798.Basic

namespace MO513798

inductive GridDir : Type
  | east  : GridDir
  | west  : GridDir
  | north : GridDir
  | south : GridDir
  deriving DecidableEq, Repr, Inhabited

structure GridStep where
  x : Int
  y : Int
  dir : GridDir
  deriving DecidableEq, Repr, Inhabited

def GridStep.src (s : GridStep) : Int × Int := (s.x, s.y)

def GridStep.dst (s : GridStep) : Int × Int :=
  match s.dir with
  | .east  => (s.x + 2, s.y)
  | .west  => (s.x - 2, s.y)
  | .north => (s.x, s.y + 2)
  | .south => (s.x, s.y - 2)

def GridStep.mid (s : GridStep) : Int × Int :=
  match s.dir with
  | .east  => (s.x + 1, s.y)
  | .west  => (s.x - 1, s.y)
  | .north => (s.x, s.y + 1)
  | .south => (s.x, s.y - 1)

def GridStep.isHoriz (s : GridStep) : Bool :=
  match s.dir with
  | .east | .west => true
  | .north | .south => false

def GridStep.isVert (s : GridStep) : Bool := !s.isHoriz

def GridStep.crosses (s1 s2 : GridStep) : Bool :=
  (s1.isHoriz != s2.isHoriz) && decide (s1.mid = s2.mid)

def isWalkChain : List GridStep → Prop
  | [] => True
  | [_] => True
  | s1 :: s2 :: rest => s1.dst = s2.src ∧ isWalkChain (s2 :: rest)

def IsClosedWalk : List GridStep → Prop
  | [] => True
  | s :: rest => isWalkChain (s :: rest) ∧ (s :: rest).getLast!.dst = s.src

def parityCount (P : GridStep → Bool) (L : List GridStep) : Bool :=
  L.foldl (fun acc s => xor acc (P s)) false

theorem parityCount_cons (P : GridStep → Bool) (s : GridStep) (L : List GridStep) :
    parityCount P (s :: L) = xor (P s) (parityCount P L) := by
  dsimp [parityCount]
  suffices h : ∀ (b : Bool) (xs : List GridStep),
      xs.foldl (fun acc x => xor acc (P x)) b = xor b (xs.foldl (fun acc x => xor acc (P x)) false) by
    simpa using h (P s) L
  intro b xs
  induction xs generalizing b with
  | nil => simp
  | cons x xs ih =>
    dsimp [List.foldl]
    rw [ih (xor b (P x)), ih (xor false (P x)), Bool.false_xor, Bool.xor_assoc]

theorem parityCount_xor (P Q : GridStep → Bool) (L : List GridStep) :
    parityCount (fun s => xor (P s) (Q s)) L = xor (parityCount P L) (parityCount Q L) := by
  induction L with
  | nil => rfl
  | cons s L ih =>
    rw [parityCount_cons, parityCount_cons, parityCount_cons, ih]
    cases P s <;> cases Q s <;> cases parityCount P L <;> cases parityCount Q L <;> rfl

theorem parityCount_false (L : List GridStep) :
    parityCount (fun _ => false) L = false := by
  induction L with
  | nil => rfl
  | cons s L ih => rw [parityCount_cons, ih]; rfl

theorem parityCount_congr_mem (P Q : GridStep → Bool) (L : List GridStep)
    (h : ∀ s ∈ L, P s = Q s) :
    parityCount P L = parityCount Q L := by
  induction L with
  | nil => rfl
  | cons s L ih =>
    rw [parityCount_cons, parityCount_cons, h s List.mem_cons_self,
        ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem parityCount_walkChain_telescope (f : Int × Int → Bool) :
    ∀ (s : GridStep) (rest : List GridStep),
      isWalkChain (s :: rest) →
      parityCount (fun st => xor (f st.src) (f st.dst)) (s :: rest) =
        xor (f s.src) (f (s :: rest).getLast!.dst)
  | s, [], _ => by
    rw [parityCount_cons]; simp [parityCount]
  | s1, s2 :: rest, ⟨h12, hchain⟩ => by
    rw [parityCount_cons]
    have ih := parityCount_walkChain_telescope f s2 rest hchain
    rw [ih, h12]
    have hlast : (s1 :: s2 :: rest).getLast! = (s2 :: rest).getLast! := rfl
    rw [hlast]
    cases f s1.src <;> cases f s2.src <;> cases f (s2 :: rest).getLast!.dst <;> rfl

theorem parityCount_closedWalk_telescope (f : Int × Int → Bool) (L : List GridStep)
    (hc : IsClosedWalk L) :
    parityCount (fun st => xor (f st.src) (f st.dst)) L = false := by
  cases L with
  | nil => rfl
  | cons s rest =>
    rcases hc with ⟨hchain, hlast⟩
    rw [parityCount_walkChain_telescope f s rest hchain, hlast]
    cases f s.src <;> rfl

def OnEvenGrid (L : List GridStep) : Prop :=
  ∀ s ∈ L, s.x % 2 = 0 ∧ s.y % 2 = 0

def OnOddGrid (L : List GridStep) : Prop :=
  ∀ s ∈ L, s.x % 2 = 1 ∧ s.y % 2 = 1

def crossingsParity (L1 L2 : List GridStep) : Bool :=
  parityCount (fun s2 => parityCount (fun s1 => s1.crosses s2) L1) L2

def rayHit (x0 y0 : Int) (s : GridStep) : Bool :=
  s.isVert && decide (s.mid.1 > x0) && decide (s.mid.2 = y0)

def rayParity (L1 : List GridStep) (x0 y0 : Int) : Bool :=
  parityCount (rayHit x0 y0) L1

theorem rayParity_step_horiz (L1 : List GridStep) (_hc1 : IsClosedWalk L1) (he1 : OnEvenGrid L1)
    (x y : Int) (hx : x % 2 = 1) (_hy : y % 2 = 1) :
    xor (rayParity L1 x y) (rayParity L1 (x + 2) y) =
      parityCount (fun s1 => s1.isVert && decide (s1.mid = (x + 1, y))) L1 := by
  dsimp [rayParity]
  rw [← parityCount_xor]
  apply parityCount_congr_mem
  intro s1 hs1
  have ⟨hx1, hy1⟩ := he1 s1 hs1
  rcases s1 with ⟨sx, sy, sd⟩
  dsimp at hx1 hy1
  cases sd <;> dsimp [rayHit, GridStep.isVert, GridStep.isHoriz, GridStep.mid]
  · simp
  · simp
  · by_cases hm2 : sy + 1 = y
    · by_cases hgt : sx > x + 1
      · have h1 : sx > x := by omega
        have h2 : sx > x + 2 := by omega
        have h3 : sx ≠ x + 1 := by omega
        simp [hm2, h1, h2, h3]
      · by_cases heq : sx = x + 1
        · have h1 : sx > x := by omega
          have h2 : ¬(sx > x + 2) := by omega
          simp [hm2, heq, show x < x + 1 by omega]
        · have h1 : ¬(sx > x) := by omega
          have h2 : ¬(sx > x + 2) := by omega
          have h3 : sx ≠ x + 1 := by omega
          simp [hm2, h1, h2, h3]
    · simp [hm2]
  · by_cases hm2 : sy - 1 = y
    · by_cases hgt : sx > x + 1
      · have h1 : sx > x := by omega
        have h2 : sx > x + 2 := by omega
        have h3 : sx ≠ x + 1 := by omega
        simp [hm2, h1, h2, h3]
      · by_cases heq : sx = x + 1
        · have h1 : sx > x := by omega
          have h2 : ¬(sx > x + 2) := by omega
          simp [hm2, heq, show x < x + 1 by omega]
        · have h1 : ¬(sx > x) := by omega
          have h2 : ¬(sx > x + 2) := by omega
          have h3 : sx ≠ x + 1 := by omega
          simp [hm2, h1, h2, h3]
    · simp [hm2]

def inBox (x y : Int) (v : Int × Int) : Bool :=
  decide (v.1 > x) && decide (v.2 = y + 1)

theorem rayParity_step_vert (L1 : List GridStep) (hc1 : IsClosedWalk L1) (he1 : OnEvenGrid L1)
    (x y : Int) (hx : x % 2 = 1) (hy : y % 2 = 1) :
    xor (rayParity L1 x y) (rayParity L1 x (y + 2)) =
      parityCount (fun s1 => s1.isHoriz && decide (s1.mid = (x, y + 1))) L1 := by
  have htel := parityCount_closedWalk_telescope (inBox x y) L1 hc1
  have hxor : parityCount (fun s1 => xor (rayHit x y s1) (rayHit x (y + 2) s1)) L1 =
      parityCount (fun s1 => xor (xor (inBox x y s1.src) (inBox x y s1.dst))
        (s1.isHoriz && decide (s1.mid = (x, y + 1)))) L1 := by
    apply parityCount_congr_mem
    intro s1 hs1
    have ⟨hx1, hy1⟩ := he1 s1 hs1
    rcases s1 with ⟨sx, sy, sd⟩
    dsimp at hx1 hy1
    cases sd <;>
      dsimp [rayHit, inBox, GridStep.isVert, GridStep.isHoriz, GridStep.mid, GridStep.src, GridStep.dst]
    · by_cases h2 : sy = y + 1
      · by_cases h1 : sx > x <;> by_cases h3 : sx + 1 = x
        · simp [h1, h2, show sx + 2 > x by omega, show ¬(sx + 1 = x) by omega]
        · simp [h1, h2, show sx + 2 > x by omega, h3]
        · simp [h1, h2, show sx + 2 > x by omega, h3]
        · simp [h1, h2, show ¬(sx + 2 > x) by omega, h3]
      · simp [h2]
    · by_cases h2 : sy = y + 1
      · by_cases h1 : sx > x <;> by_cases h3 : sx - 1 = x
        · simp [h1, h2, show ¬(sx - 2 > x) by omega, h3]
        · simp [h1, h2, show sx - 2 > x by omega, h3]
        · simp [h1, h2, show ¬(sx - 2 > x) by omega, show ¬(sx - 1 = x) by omega]
        · simp [h1, h2, show ¬(sx - 2 > x) by omega, h3]
      · simp [h2]
    · by_cases h1 : sx > x
      · by_cases h4 : sy + 1 = y <;> by_cases h6 : sy + 1 = y + 2
        · omega
        · simp [h1, h4, show ¬(sy = y + 1) by omega, show sy + 2 = y + 1 by omega, show y ≠ y + 2 by omega]
        · simp [h1, show sy = y + 1 by omega, show y + 2 ≠ y by omega, show y + 1 + 2 ≠ y + 1 by omega, show y + 1 + 1 = y + 2 by omega]
        · simp [h1, h4, h6, show ¬(sy = y + 1) by omega, show ¬(sy + 2 = y + 1) by omega]
      · simp [h1]
    · by_cases h1 : sx > x
      · by_cases h5 : sy - 1 = y <;> by_cases h7 : sy - 1 = y + 2
        · omega
        · simp [h1, show sy = y + 1 by omega, show y + 1 - 2 ≠ y + 1 by omega, show y ≠ y + 2 by omega]
        · simp [h1, h7, show ¬(sy = y + 1) by omega, show sy - 2 = y + 1 by omega, show y + 2 ≠ y by omega]
        · simp [h1, h5, h7, show ¬(sy = y + 1) by omega, show ¬(sy - 2 = y + 1) by omega]
      · simp [h1]
  dsimp [rayParity]
  rw [← parityCount_xor, hxor, parityCount_xor, htel, Bool.false_xor]

theorem rayParity_step_any (L1 : List GridStep) (hc1 : IsClosedWalk L1) (he1 : OnEvenGrid L1)
    (s2 : GridStep) (ho2 : s2.x % 2 = 1 ∧ s2.y % 2 = 1) :
    xor (rayParity L1 s2.src.1 s2.src.2) (rayParity L1 s2.dst.1 s2.dst.2) =
      parityCount (fun s1 => s1.crosses s2) L1 := by
  rcases ho2 with ⟨hx2, hy2⟩
  dsimp [GridStep.src, GridStep.dst]
  cases hd : s2.dir
  · rw [rayParity_step_horiz L1 hc1 he1 s2.x s2.y hx2 hy2]
    apply parityCount_congr_mem; intro s1 _
    cases hs1 : s1.dir <;> simp [GridStep.crosses, hd, hs1, GridStep.isHoriz, GridStep.isVert, GridStep.mid]
  · have hx' : (s2.x - 2) % 2 = 1 := by omega
    have h := rayParity_step_horiz L1 hc1 he1 (s2.x - 2) s2.y hx' hy2
    have hadd : s2.x - 2 + 2 = s2.x := by omega
    have hadd1 : s2.x - 2 + 1 = s2.x - 1 := by omega
    rw [hadd, hadd1, Bool.xor_comm] at h; rw [h]
    apply parityCount_congr_mem; intro s1 _
    cases hs1 : s1.dir <;> simp [GridStep.crosses, hd, hs1, GridStep.isHoriz, GridStep.isVert, GridStep.mid]
  · rw [rayParity_step_vert L1 hc1 he1 s2.x s2.y hx2 hy2]
    apply parityCount_congr_mem; intro s1 _
    cases hs1 : s1.dir <;> simp [GridStep.crosses, hd, hs1, GridStep.isHoriz, GridStep.mid]
  · have hy' : (s2.y - 2) % 2 = 1 := by omega
    have h := rayParity_step_vert L1 hc1 he1 s2.x (s2.y - 2) hx2 hy'
    have hadd : s2.y - 2 + 2 = s2.y := by omega
    have hadd1 : s2.y - 2 + 1 = s2.y - 1 := by omega
    rw [hadd, hadd1, Bool.xor_comm] at h; rw [h]
    apply parityCount_congr_mem; intro s1 _
    cases hs1 : s1.dir <;> simp [GridStep.crosses, hd, hs1, GridStep.isHoriz, GridStep.mid]

theorem crossingsParity_closedWalk (L1 L2 : List GridStep)
    (hc1 : IsClosedWalk L1) (he1 : OnEvenGrid L1)
    (hc2 : IsClosedWalk L2) (ho2 : OnOddGrid L2) :
    crossingsParity L1 L2 = false := by
  dsimp [crossingsParity]
  have hcongr : parityCount (fun s2 => parityCount (fun s1 => s1.crosses s2) L1) L2 =
      parityCount (fun s2 => xor (rayParity L1 s2.src.1 s2.src.2) (rayParity L1 s2.dst.1 s2.dst.2)) L2 := by
    apply parityCount_congr_mem
    intro s2 hs2
    exact (rayParity_step_any L1 hc1 he1 s2 (ho2 s2 hs2)).symm
  rw [hcongr]
  exact parityCount_closedWalk_telescope (fun v => rayParity L1 v.1 v.2) L2 hc2

end MO513798
