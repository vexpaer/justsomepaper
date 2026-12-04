module

public import C1HopfQuarticBoxInputs

@[expose] public section

namespace KiteDynamics

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem c1_hopf_energy_check_00 : c1HopfEnergyDataPass (0 : Fin 55) = true := by
  decide +kernel

theorem c1_hopf_energy_check_01 : c1HopfEnergyDataPass (1 : Fin 55) = true := by
  decide +kernel

theorem c1_hopf_energy_check_02 : c1HopfEnergyDataPass (2 : Fin 55) = true := by
  decide +kernel

theorem c1_hopf_energy_check_03 : c1HopfEnergyDataPass (3 : Fin 55) = true := by
  decide +kernel

theorem c1_hopf_energy_check_04 : c1HopfEnergyDataPass (4 : Fin 55) = true := by
  decide +kernel

end KiteDynamics
