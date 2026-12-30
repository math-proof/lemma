module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.NumberTheory.GenocchiNumber
open MetaMathlibExt
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[genocchiPowerSeries_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/GenocchiNumber.lean)
-/
@[path]
private lemma main
  :
-- imply
  genocchiPowerSeries = 2 * PowerSeries.X * (PowerSeries.exp ℚ + 1)⁻¹ :=
-- proof
  rfl


/--
[genocchiPowerSeries_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/GenocchiNumber.lean)
-/
public abbrev MetaMathlibExt.genocchiPowerSeries_eq := @_root_.main


/--
[genocchiNumber_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/GenocchiNumber.lean)
-/
@[path]
private lemma genocchiNumber_eq_path
  {n : ℕ} :
-- imply
  genocchiNumber n = (n.factorial : ℚ) * (PowerSeries.coeff n) genocchiPowerSeries :=
-- proof
  rfl


-- created on 2026-10-20
-- updated on 2026-12-30