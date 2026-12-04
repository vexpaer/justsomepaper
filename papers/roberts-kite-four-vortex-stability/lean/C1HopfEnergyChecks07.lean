module

public import C1HopfQuarticBoxInputs

@[expose] public section

namespace KiteDynamics

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem c1_hopf_energy_check_35 : c1HopfEnergyDataPass (35 : Fin 55) = true := by
  decide +kernel

theorem c1_hopf_energy_check_36 : c1HopfEnergyDataPass (36 : Fin 55) = true := by
  decide +kernel

theorem c1_hopf_energy_check_37 : c1HopfEnergyDataPass (37 : Fin 55) = true := by
  decide +kernel

theorem c1_hopf_energy_check_38 : c1HopfEnergyDataPass (38 : Fin 55) = true := by
  decide +kernel

theorem c1_hopf_energy_check_39 : c1HopfEnergyDataPass (39 : Fin 55) = true := by
  decide +kernel

end KiteDynamics
