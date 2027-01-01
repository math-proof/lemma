module
public import Mathlib
public import Def.OeisA108081.SetListBool.Nat
@[expose] public section


namespace OeisA108081

noncomputable def suffixSeries : PowerSeries ℕ :=
  PowerSeries.mk (fun n => (2 * n - 1).choose n)

noncomputable def badSeries : PowerSeries ℕ :=
  PowerSeries.X ^ 3 *
    (suffixSeries * PowerSeries.catalanSeries ^ 4)

noncomputable def prefixSeries : PowerSeries ℕ :=
  PowerSeries.mk (fun n => (PrefixBits n).ncard)

noncomputable def catalanTreeSeries : PowerSeries ℕ :=
  PowerSeries.X * PowerSeries.catalanSeries

noncomputable def treeCountSeries : PowerSeries ℕ :=
  prefixSeries * suffixSeries

noncomputable def treeStepSeries : PowerSeries ℕ :=
  catalanTreeSeries + catalanTreeSeries ^ 2

end OeisA108081
