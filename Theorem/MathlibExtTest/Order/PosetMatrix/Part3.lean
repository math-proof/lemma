module
public import Def.Order.PosetMatrix
public import Lemma.Set.PosetMatrix
public import Mathlib.Tactic.FinCases
public import Def.MathlibExtTest.Order.PosetMatrix.Part3
open Set
public section


/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExtTest/Order/PosetMatrix.lean -/
namespace MetaMathlibExt

example : twoMat 1 0 = false :=
  Set.PosetMatrix twoMat_ok 1 0 (by decide)

example : twoMat 1 1 = true :=
  Set.PosetMatrix.diagonal twoMat_ok 1

example : twoMat 0 1 = true :=
  Set.PosetMatrix.transitive twoMat_ok 0 0 1 rfl rfl

example : IsPosetMatrix.Rel twoMat 0 0 :=
  Set.PosetMatrix.rel_refl (i := 0) twoMat_ok

example : IsPosetMatrix.Rel twoMat 0 0 :=
  Set.PosetMatrix.rel_trans (i := 0) (j := 0) (k := 0) twoMat_ok
    (Set.PosetMatrix.rel_refl (i := 0) twoMat_ok)
    (Set.PosetMatrix.rel_refl (i := 0) twoMat_ok)

end MetaMathlibExt
