module
public import Mathlib
public import Theorem.Analysis.Section_5_4.Part4
public import Theorem.Analysis.Section_5_5.Part4
@[expose] public section

namespace Chapter5

/- Use the notion of supremum in this section to define a Mathlib `sSup` operation -/
noncomputable instance Real.inst_SupSet : SupSet Real where
  sSup E := ((ExtendedReal.sup E):Real)

end Chapter5
