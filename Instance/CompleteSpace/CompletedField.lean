module
public import Instance.NormedField.CompletedField
@[expose] public section


namespace Rat.Place

instance (v : Place) : CompleteSpace (CompletedField v) :=
  (bundle v).completeSpace

end Rat.Place
