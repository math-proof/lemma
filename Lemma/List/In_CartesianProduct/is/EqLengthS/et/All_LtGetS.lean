module
public import Lemma.List.Any_Eq_GetCartesianProduct.All_LtGetS.EqLengthS
public import Lemma.List.Length.of.In_CartesianProduct
public import Lemma.Set.All_LtGetS.of.In_CartesianProduct
open Set List


/--
attribute generated:
- [path](?lemma=List.In_CartesianProduct.is.EqLengthS.et.All_LtGetS)
- [comm](?lemma=List.EqLengthS.et.All_LtGetS.is.In_CartesianProduct)
- [mp](?lemma=List.EqLengthS.et.All_LtGetS.of.In_CartesianProduct)
- [mpr](?lemma=List.In_CartesianProduct.of.EqLengthS.et.All_LtGetS)
-/
@[path, comm, mp, mpr]
private lemma main
-- given
  (x s : List ℕ) :
-- imply
  x ∈ s.cartesianProduct ↔ x.length = s.length ∧ ∀ i (h_x : i < x.length) (h_s : i < s.length), x[i] < s[i] := by
-- proof
  constructor
  ·
    intro h
    constructor
    ·
      apply Length.of.In_CartesianProduct h
    ·
      apply All_LtGetS.of.In_CartesianProduct h
  ·
    intro ⟨h_eq, h_all⟩
    apply In.of.Any_Eq_Get
    apply Any_Eq_GetCartesianProduct.All_LtGetS.EqLengthS h_eq h_all


-- created on 2025-06-14
-- updated on 2026-12-30
