module

public import C1HopfQuarticBoxInputs

@[expose] public section

namespace KiteDynamics

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem c1_hopf_energy_check_10 : c1HopfEnergyDataPass (10 : Fin 55) = true := by
  decide +kernel

theorem c1_hopf_energy_check_11 : c1HopfEnergyDataPass (11 : Fin 55) = true := by
  decide +kernel

theorem c1_hopf_energy_check_12 : c1HopfEnergyDataPass (12 : Fin 55) = true := by
  decide +kernel

theorem c1_hopf_energy_check_13 : c1HopfEnergyDataPass (13 : Fin 55) = true := by
  decide +kernel

theorem c1_hopf_energy_check_14 : c1HopfEnergyDataPass (14 : Fin 55) = true := by
  decide +kernel

end KiteDynamics
