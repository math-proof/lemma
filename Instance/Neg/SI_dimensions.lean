module
public import Structure.Analysis.Misc.SI
@[expose] public section


instance SI_dimensions.instNeg : Neg SI_dimensions where
  neg d := ⟨-d.units_length, -d.units_mass, -d.units_time, -d.units_current,
            -d.units_temperature, -d.units_amount, -d.units_intensity⟩
