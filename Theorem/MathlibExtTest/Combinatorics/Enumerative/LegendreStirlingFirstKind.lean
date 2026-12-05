/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExtTest/Combinatorics/Enumerative/LegendreStirlingFirstKind.lean -/
module

public import Def.Combinatorics.Enumerative.LegendreStirlingFirstKind
public import Lemma.Finset.Enumerative.LegendreStirlingFirstKind
public import Mathlib.Tactic.NormNum

public section

namespace MetaMathlibExt

private theorem h20 : legendreStirlingFirst 2 0 = 0 := by
  norm_num [legendreStirlingFirst, jacobiStirlingFirst, jacobiStirlingFirstPoly,
    Finset.prod_range_succ, Polynomial.coeff_mul]

private theorem h10 : legendreStirlingFirst 1 0 = 0 := by
  norm_num [legendreStirlingFirst, jacobiStirlingFirst, jacobiStirlingFirstPoly,
    Finset.prod_range_succ, Polynomial.coeff_mul]

private theorem h21 : legendreStirlingFirst 2 1 = -2 := by
  rw [Finset.Enumerative.LegendreStirlingFirstKind.succ_aux (n := 1) (k := 0)]
  rw [h10, Finset.Enumerative.LegendreStirlingFirstKind.diag_aux 1]
  norm_num

example : legendreStirlingFirst 0 0 = 1 := by
  norm_num [Finset.Enumerative.LegendreStirlingFirstKind]

example : legendreStirlingFirst 3 4 = 0 :=
  Finset.Enumerative.LegendreStirlingFirstKind.eq_zero_of_lt_aux
    (n := 3) (k := 4) (by decide)

example : legendreStirlingFirst 4 4 = 1 :=
  Finset.Enumerative.LegendreStirlingFirstKind.diag_aux 4

example : legendreStirlingFirst 3 1 = 12 := by
  rw [Finset.Enumerative.LegendreStirlingFirstKind.succ_aux (n := 2) (k := 0), h20, h21]
  norm_num

example : legendreStirlingFirst 3 2 = -8 := by
  rw [Finset.Enumerative.LegendreStirlingFirstKind.succ_aux (n := 2) (k := 1), h21,
    Finset.Enumerative.LegendreStirlingFirstKind.diag_aux 2]
  norm_num

end MetaMathlibExt
