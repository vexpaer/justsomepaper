module

public import C1HopfQuarticBoxInputs

@[expose] public section

namespace KiteDynamics

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem c1_hopf_energy_check_20 : c1HopfEnergyDataPass (20 : Fin 55) = true := by
  decide +kernel

theorem c1_hopf_energy_check_21 : c1HopfEnergyDataPass (21 : Fin 55) = true := by
  decide +kernel

theorem c1_hopf_energy_check_22 : c1HopfEnergyDataPass (22 : Fin 55) = true := by
  decide +kernel

theorem c1_hopf_energy_check_23 : c1HopfEnergyDataPass (23 : Fin 55) = true := by
  decide +kernel

theorem c1_hopf_energy_check_24 : c1HopfEnergyDataPass (24 : Fin 55) = true := by
  decide +kernel

end KiteDynamics
