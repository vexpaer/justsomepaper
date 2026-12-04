module

public import C1HopfQuarticBoxInputs

@[expose] public section

namespace KiteDynamics

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem c1_hopf_energy_check_50 : c1HopfEnergyDataPass (50 : Fin 55) = true := by
  decide +kernel

theorem c1_hopf_energy_check_51 : c1HopfEnergyDataPass (51 : Fin 55) = true := by
  decide +kernel

theorem c1_hopf_energy_check_52 : c1HopfEnergyDataPass (52 : Fin 55) = true := by
  decide +kernel

theorem c1_hopf_energy_check_53 : c1HopfEnergyDataPass (53 : Fin 55) = true := by
  decide +kernel

theorem c1_hopf_energy_check_54 : c1HopfEnergyDataPass (54 : Fin 55) = true := by
  decide +kernel

end KiteDynamics
