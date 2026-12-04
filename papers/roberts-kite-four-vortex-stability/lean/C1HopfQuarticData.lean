module

public import C1HopfEnergyChecks00
public import C1HopfEnergyChecks01
public import C1HopfEnergyChecks02
public import C1HopfEnergyChecks03
public import C1HopfEnergyChecks04
public import C1HopfEnergyChecks05
public import C1HopfEnergyChecks06
public import C1HopfEnergyChecks07
public import C1HopfEnergyChecks08
public import C1HopfEnergyChecks09
public import C1HopfEnergyChecks10

@[expose] public section

namespace KiteDynamics
open C1Intervals

theorem c1_hopf_energy_data_checked (i : Fin 55) : c1HopfEnergyDataPass i = true := by
  fin_cases i
  · exact c1_hopf_energy_check_00
  · exact c1_hopf_energy_check_01
  · exact c1_hopf_energy_check_02
  · exact c1_hopf_energy_check_03
  · exact c1_hopf_energy_check_04
  · exact c1_hopf_energy_check_05
  · exact c1_hopf_energy_check_06
  · exact c1_hopf_energy_check_07
  · exact c1_hopf_energy_check_08
  · exact c1_hopf_energy_check_09
  · exact c1_hopf_energy_check_10
  · exact c1_hopf_energy_check_11
  · exact c1_hopf_energy_check_12
  · exact c1_hopf_energy_check_13
  · exact c1_hopf_energy_check_14
  · exact c1_hopf_energy_check_15
  · exact c1_hopf_energy_check_16
  · exact c1_hopf_energy_check_17
  · exact c1_hopf_energy_check_18
  · exact c1_hopf_energy_check_19
  · exact c1_hopf_energy_check_20
  · exact c1_hopf_energy_check_21
  · exact c1_hopf_energy_check_22
  · exact c1_hopf_energy_check_23
  · exact c1_hopf_energy_check_24
  · exact c1_hopf_energy_check_25
  · exact c1_hopf_energy_check_26
  · exact c1_hopf_energy_check_27
  · exact c1_hopf_energy_check_28
  · exact c1_hopf_energy_check_29
  · exact c1_hopf_energy_check_30
  · exact c1_hopf_energy_check_31
  · exact c1_hopf_energy_check_32
  · exact c1_hopf_energy_check_33
  · exact c1_hopf_energy_check_34
  · exact c1_hopf_energy_check_35
  · exact c1_hopf_energy_check_36
  · exact c1_hopf_energy_check_37
  · exact c1_hopf_energy_check_38
  · exact c1_hopf_energy_check_39
  · exact c1_hopf_energy_check_40
  · exact c1_hopf_energy_check_41
  · exact c1_hopf_energy_check_42
  · exact c1_hopf_energy_check_43
  · exact c1_hopf_energy_check_44
  · exact c1_hopf_energy_check_45
  · exact c1_hopf_energy_check_46
  · exact c1_hopf_energy_check_47
  · exact c1_hopf_energy_check_48
  · exact c1_hopf_energy_check_49
  · exact c1_hopf_energy_check_50
  · exact c1_hopf_energy_check_51
  · exact c1_hopf_energy_check_52
  · exact c1_hopf_energy_check_53
  · exact c1_hopf_energy_check_54

def c1HopfSampleDataPass (j i : Fin 4) : Bool :=
  c1BoxWidenPass ((c1HopfSampleExpr j i).encloseRounded hopfWindowK hopfWindowL)
    (c1HopfSampleData j i)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem c1_hopf_sample_data_checked (j i : Fin 4) : c1HopfSampleDataPass j i = true := by
  fin_cases j <;> fin_cases i <;> decide +kernel

def c1HopfInvMassExpr : Expr := Expr.inv (c1CirculationExpr .k .l)

def c1HopfFreqExpr : Expr := c1TraceExpr / 2

set_option maxRecDepth 20000 in
theorem c1_hopf_mass_data_checked :
    c1BoxWidenPass (c1HopfInvMassExpr.encloseRounded hopfWindowK hopfWindowL) c1HopfMassData = true := by
  decide +kernel

set_option maxRecDepth 20000 in
theorem c1_hopf_freq_data_checked :
    c1BoxWidenPass (c1HopfFreqExpr.encloseRounded hopfWindowK hopfWindowL) c1HopfFreqData = true := by
  decide +kernel

private theorem c1_hopf_energy_power_words :
    List.ofFn c1HopfEnergyPower = c1HomogeneousWords 3 ++ c1HomogeneousWords 4 := by decide

def c1HopfEnergyIndex (e : C1Powers) : Option (Fin 55) :=
  (List.finRange 55).find? (fun i => decide (c1HopfEnergyPower i = e))

def c1HopfEnergyBox (e : C1Powers) : Option Box := (c1HopfEnergyIndex e).map c1HopfEnergyData

theorem c1_hopf_energy_box_sound {x : ℝ} {e : C1Powers}
    (he : e ∈ c1HomogeneousWords 3 ∨ e ∈ c1HomogeneousWords 4)
    (h : C1BoxSound (c1EnergyTerm.intervalCoeff hopfWindowK hopfWindowL e) x) :
    C1BoxSound (c1HopfEnergyBox e) x := by
  have hem : e ∈ List.ofFn c1HopfEnergyPower := by
    rw [c1_hopf_energy_power_words,List.mem_append]
    exact he
  unfold c1HopfEnergyBox
  cases H : c1HopfEnergyIndex e with
  | none =>
    unfold c1HopfEnergyIndex at H
    obtain ⟨j,hj⟩ := List.mem_ofFn.mp hem
    have hfalse := List.find?_eq_none.mp H j (by simp)
    simp [hj] at hfalse
  | some i =>
    unfold c1HopfEnergyIndex at H
    have hi := List.find?_some (p := fun j : Fin 55 => decide (c1HopfEnergyPower j = e)) H
    have heq : c1HopfEnergyPower i = e := of_decide_eq_true hi
    have hh := c1_hopf_energy_data_checked i
    unfold c1HopfEnergyDataPass at hh
    rw [heq] at hh
    exact c1_box_widen_pass_sound h hh

end KiteDynamics
