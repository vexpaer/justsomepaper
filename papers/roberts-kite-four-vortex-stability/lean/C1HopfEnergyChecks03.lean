module

public import C1HopfQuarticBoxInputs

@[expose] public section

namespace KiteDynamics

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem c1_hopf_energy_check_15 : c1HopfEnergyDataPass (15 : Fin 55) = true := by
  decide +kernel

theorem c1_hopf_energy_check_16 : c1HopfEnergyDataPass (16 : Fin 55) = true := by
  decide +kernel

theorem c1_hopf_energy_check_17 : c1HopfEnergyDataPass (17 : Fin 55) = true := by
  decide +kernel

theorem c1_hopf_energy_check_18 : c1HopfEnergyDataPass (18 : Fin 55) = true := by
  decide +kernel

theorem c1_hopf_energy_check_19 : c1HopfEnergyDataPass (19 : Fin 55) = true := by
  decide +kernel

end KiteDynamics
