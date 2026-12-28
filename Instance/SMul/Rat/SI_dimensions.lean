module
public import Structure.Analysis.Misc.SI
@[expose] public section


instance SI_dimensions.instSMul : SMul ℚ SI_dimensions where
  smul q d := ⟨q * d.units_length, q * d.units_mass, q * d.units_time, q * d.units_current,
                q * d.units_temperature, q * d.units_amount, q * d.units_intensity⟩
