module

public import C1HopfQuarticBoxInputs

@[expose] public section

namespace KiteDynamics

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem c1_hopf_energy_check_30 : c1HopfEnergyDataPass (30 : Fin 55) = true := by
  decide +kernel

theorem c1_hopf_energy_check_31 : c1HopfEnergyDataPass (31 : Fin 55) = true := by
  decide +kernel

theorem c1_hopf_energy_check_32 : c1HopfEnergyDataPass (32 : Fin 55) = true := by
  decide +kernel

theorem c1_hopf_energy_check_33 : c1HopfEnergyDataPass (33 : Fin 55) = true := by
  decide +kernel

theorem c1_hopf_energy_check_34 : c1HopfEnergyDataPass (34 : Fin 55) = true := by
  decide +kernel

end KiteDynamics
