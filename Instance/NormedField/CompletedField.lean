module
public import Abbrev.NumberTheory.Rat.Place
@[expose] public section


namespace Rat.Place

noncomputable instance (v : Place) : NormedField (CompletedField v) :=
  (bundle v).normedField

end Rat.Place
