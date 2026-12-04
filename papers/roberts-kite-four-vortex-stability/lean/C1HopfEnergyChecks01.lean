module

public import C1HopfQuarticBoxInputs

@[expose] public section

namespace KiteDynamics

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem c1_hopf_energy_check_05 : c1HopfEnergyDataPass (5 : Fin 55) = true := by
  decide +kernel

theorem c1_hopf_energy_check_06 : c1HopfEnergyDataPass (6 : Fin 55) = true := by
  decide +kernel

theorem c1_hopf_energy_check_07 : c1HopfEnergyDataPass (7 : Fin 55) = true := by
  decide +kernel

theorem c1_hopf_energy_check_08 : c1HopfEnergyDataPass (8 : Fin 55) = true := by
  decide +kernel

theorem c1_hopf_energy_check_09 : c1HopfEnergyDataPass (9 : Fin 55) = true := by
  decide +kernel

end KiteDynamics
