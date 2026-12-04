module

public import C1HopfQuarticBoxInputs

@[expose] public section

namespace KiteDynamics

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem c1_hopf_energy_check_25 : c1HopfEnergyDataPass (25 : Fin 55) = true := by
  decide +kernel

theorem c1_hopf_energy_check_26 : c1HopfEnergyDataPass (26 : Fin 55) = true := by
  decide +kernel

theorem c1_hopf_energy_check_27 : c1HopfEnergyDataPass (27 : Fin 55) = true := by
  decide +kernel

theorem c1_hopf_energy_check_28 : c1HopfEnergyDataPass (28 : Fin 55) = true := by
  decide +kernel

theorem c1_hopf_energy_check_29 : c1HopfEnergyDataPass (29 : Fin 55) = true := by
  decide +kernel

end KiteDynamics
