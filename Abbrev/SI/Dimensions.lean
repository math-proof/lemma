module
public import Instance.UnitsSystem
@[expose] public section


namespace SI

open UnitsSystem in
abbrev length_unit :Dimensions := ⟨1, 0, 0, 0, 0, 0, 0⟩

open UnitsSystem in
abbrev mass_unit :Dimensions := ⟨0, 1, 0, 0, 0, 0, 0⟩

open UnitsSystem in
abbrev time_unit :Dimensions := ⟨0, 0, 1, 0, 0, 0, 0⟩

open UnitsSystem in
abbrev current_unit :Dimensions := ⟨0, 0, 0, 1, 0, 0, 0⟩

open UnitsSystem in
abbrev temperature_unit :Dimensions := ⟨0, 0, 0, 0, 1, 0, 0⟩

open UnitsSystem in
abbrev amount_unit :Dimensions := ⟨0, 0, 0, 0, 0, 1, 0⟩

open UnitsSystem in
abbrev intensity_unit :Dimensions := ⟨0, 0, 0, 0, 0, 0, 1⟩

abbrev speed_unit := length_unit - time_unit

abbrev acceleration_unit := length_unit - (2 • time_unit)

abbrev momentum_unit := mass_unit + speed_unit

abbrev energy_unit := mass_unit + (2 • speed_unit)

abbrev force_unit := mass_unit + acceleration_unit

abbrev frequency_unit := -time_unit

abbrev pressure_unit := force_unit - (2 • length_unit)

abbrev power_unit := energy_unit - time_unit

abbrev charge_unit := current_unit + time_unit

abbrev voltage_unit := energy_unit - charge_unit

abbrev capacitance_unit := charge_unit - voltage_unit

abbrev resistance_unit := voltage_unit - current_unit

abbrev inductance_unit := voltage_unit - (2 • current_unit)

abbrev magnetic_flux_unit := voltage_unit + time_unit

abbrev magnetic_flux_density_unit := magnetic_flux_unit - length_unit

end SI
