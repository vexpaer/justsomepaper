import Lake
open Lake DSL

package «MoistThermalSW» where
  moreLeanArgs := #["-DwarningAsError=true"]

@[default_target]
lean_lib «MoistThermalSW» where
  roots := #[`MoistThermalSW]
