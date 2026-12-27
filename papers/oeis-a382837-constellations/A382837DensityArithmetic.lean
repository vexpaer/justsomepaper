import Std
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A382837Density
def cap15 : List (Nat × Nat) := [(2,3),(3,2),(5,1),(7,1),(11,1),(13,1)]
def cap23 : List (Nat × Nat) := [(2,4),(3,2),(5,1),(7,1),(11,1),(13,1),(17,1),(19,1),(23,1)]
def cap31 : List (Nat × Nat) := [(2,4),(3,3),(5,2),(7,1),(11,1),(13,1),(17,1),(19,1),(23,1),(29,1),(31,1)]
def modulus (ps : List (Nat × Nat)) : Nat := ps.foldl (fun n (p,c) => n*p^c) 1
def states (ps : List (Nat × Nat)) : List (Nat × Nat × Nat × Nat) :=
  ps.foldl (fun sts (p,c) =>
    sts.flatMap fun (g,num,den,w) =>
      (List.range (c+1)).map fun e =>
        (g*p^e, num*(if e==0 then 1 else p-1), den*(if e==0 then 1 else p),
         w*(if e == c then 1 else (p-1)*p^(c-e-1)))) [(1,1,1,1)]
def coeff (B D g : Nat) : Int :=
  let (a,sign) := (List.range (B-1)).foldl (fun (a,s) i =>
    let d := i+2
    if g % d == 0 then (a+s*(Int.ofNat (D/d)), -s) else (a,s)) (0,1)
  if sign == -1 then a - Int.ofNat (D/(B+1)) else a
def weight (B D : Nat) (st : Nat × Nat × Nat × Nat) : Nat :=
  let (g,num,den,w) := st
  if coeff B D g * Int.ofNat den > Int.ofNat (D*num) then w else 0
def numerator (B D : Nat) (ps : List (Nat × Nat)) : Nat :=
  (states ps).foldl (fun a s => a+weight B D s) 0
theorem certificate15 : numerator 15 720720 cap15 = 12828 := by decide +kernel
theorem certificate23 : numerator 23 5354228880 cap23 = 250206168 := by decide +kernel
theorem strict23 : 100 * numerator 23 5354228880 cap23 > 4 * modulus cap23 := by rw [certificate23]; decide
#print axioms certificate15
#print axioms certificate23
#print axioms strict23


end A382837Density
