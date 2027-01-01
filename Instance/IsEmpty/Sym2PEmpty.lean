module
public import Mathlib


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FK/SignOrthantTiling.lean -/
namespace StatMech

namespace FK

instance sot_instIsEmptySym2PEmpty : IsEmpty (Sym2 PEmpty) := by
  constructor; intro e; exact e.recOnSubsingleton (fun x => x.elim)

end FK
end StatMech
