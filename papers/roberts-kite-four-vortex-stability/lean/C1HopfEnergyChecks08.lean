module

public import C1HopfQuarticBoxInputs

@[expose] public section

namespace KiteDynamics

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem c1_hopf_energy_check_40 : c1HopfEnergyDataPass (40 : Fin 55) = true := by
  decide +kernel

theorem c1_hopf_energy_check_41 : c1HopfEnergyDataPass (41 : Fin 55) = true := by
  decide +kernel

theorem c1_hopf_energy_check_42 : c1HopfEnergyDataPass (42 : Fin 55) = true := by
  decide +kernel

theorem c1_hopf_energy_check_43 : c1HopfEnergyDataPass (43 : Fin 55) = true := by
  decide +kernel

theorem c1_hopf_energy_check_44 : c1HopfEnergyDataPass (44 : Fin 55) = true := by
  decide +kernel

end KiteDynamics
