module

public import C1HopfQuarticBoxInputs

@[expose] public section

namespace KiteDynamics

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem c1_hopf_energy_check_45 : c1HopfEnergyDataPass (45 : Fin 55) = true := by
  decide +kernel

theorem c1_hopf_energy_check_46 : c1HopfEnergyDataPass (46 : Fin 55) = true := by
  decide +kernel

theorem c1_hopf_energy_check_47 : c1HopfEnergyDataPass (47 : Fin 55) = true := by
  decide +kernel

theorem c1_hopf_energy_check_48 : c1HopfEnergyDataPass (48 : Fin 55) = true := by
  decide +kernel

theorem c1_hopf_energy_check_49 : c1HopfEnergyDataPass (49 : Fin 55) = true := by
  decide +kernel

end KiteDynamics
