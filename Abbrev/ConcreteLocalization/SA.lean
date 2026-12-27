module
public import Abbrev.MathlibExtTest.NumberTheory.NumberField.ExtensionDiscriminantLocalization
@[expose] public section


namespace ConcreteLocalization

noncomputable abbrev q : SA :=
  IsLocalization.mk' (M := S) SA (1 : ℤ) (⟨2, Submonoid.mem_powers 2⟩ : S)

end ConcreteLocalization
